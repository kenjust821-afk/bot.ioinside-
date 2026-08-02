/**
 * WhatsApp Ludo Bot — Single-file version
 *
 * Save this as `ludo-bot-single-file.js` and run with `node ludo-bot-single-file.js`.
 *
 * Features (single-file):
 * - Baileys WhatsApp integration (scan QR on first run)
 * - SQLite persistence with better-sqlite3
 * - Ludo game engine (2-4 players, standard rules)
 * - Canvas renderer that generates board PNG after every move
 * - Commands: !create, !join, !start, !roll, !move <n>, !board, !status, !help, !leave, !end
 * - Group-admin check for !end (only group admins can force-end in groups)
 * - Multiple games per different chats (identified by chat JID)
 * - Persistent storage: ./data/ludo.db and ./data/baileys_auth_info.json
 *
 * Requirements:
 * - Node.js 18+
 * - npm install the dependencies:
 *     npm install @adiwajshing/baileys better-sqlite3 canvas pino dotenv uuid
 * - On Debian/Ubuntu, install system libs for canvas:
 *     sudo apt-get install -y libcairo2-dev libpango1.0-dev libjpeg-dev libgif-dev librsvg2-dev
 *
 * Run:
 *   node ludo-bot-single-file.js
 *
 * First run: the terminal/journal will show a QR you must scan from WhatsApp. After scanning the auth file is saved in ./data/baileys_auth_info.json.
 *
 * NOTES:
 * - This single-file is intended for easy testing and quick deployments. For production, split into modules and use Docker/systemd as previously discussed.
 * - Keep ./data directory private; it contains your WhatsApp auth token.
 *
 * Author: Copilot-style single-file consolidation
 */

/* =========================
   Configuration & Imports
   ========================= */
require('dotenv').config();
const path = require('path');
const fs = require('fs');
const pino = require('pino');
const { v4: uuidv4 } = require('uuid');
const Database = require('better-sqlite3');
const { createCanvas } = require('canvas');
const {
  default: makeWASocket,
  useSingleFileAuthState,
  fetchLatestBaileysVersion,
  makeInMemoryStore,
  DisconnectReason
} = require('@adiwajshing/baileys');

const logger = pino({ level: process.env.LOG_LEVEL || 'info' });

const CONFIG = {
  DATA_DIR: process.env.DATA_DIR || path.resolve(process.cwd(), 'data'),
  DB_PATH: process.env.DB_PATH || path.resolve(process.cwd(), 'data', 'ludo.db'),
  AUTH_FILE: process.env.AUTH_FILE || path.resolve(process.cwd(), 'data', 'baileys_auth_info.json'),
  TURN_TIMEOUT_MS: parseInt(process.env.TURN_TIMEOUT_MS || '120000', 10),
  MIN_PLAYERS: parseInt(process.env.MIN_PLAYERS || '2', 10),
  MAX_PLAYERS: parseInt(process.env.MAX_PLAYERS || '4', 10),
  PORT: process.env.PORT || 3000
};

/* ensure data dir exists */
if (!fs.existsSync(CONFIG.DATA_DIR)) fs.mkdirSync(CONFIG.DATA_DIR, { recursive: true });

/* =========================
   Database (SQLite)
   ========================= */
const db = new Database(CONFIG.DB_PATH);
db.pragma('journal_mode = WAL');

db.prepare(`
  CREATE TABLE IF NOT EXISTS games (
    chat_id TEXT PRIMARY KEY,
    updated_at INTEGER,
    state_json TEXT
  )
`).run();

function saveGame(chatId, state) {
  const stmt = db.prepare(`
    INSERT INTO games(chat_id, updated_at, state_json)
    VALUES (@chat_id, @updated_at, @state_json)
    ON CONFLICT(chat_id) DO UPDATE SET updated_at=@updated_at, state_json=@state_json
  `);
  stmt.run({ chat_id: chatId, updated_at: Date.now(), state_json: JSON.stringify(state) });
}

function loadGame(chatId) {
  const row = db.prepare('SELECT state_json FROM games WHERE chat_id = ?').get(chatId);
  return row ? JSON.parse(row.state_json) : null;
}

function deleteGame(chatId) {
  db.prepare('DELETE FROM games WHERE chat_id = ?').run(chatId);
}

function listSavedGames() {
  return db.prepare('SELECT chat_id, updated_at FROM games').all();
}

/* =========================
   Utilities & Mutex
   ========================= */
const locks = new Map();
async function withLock(key, fn) {
  while (locks.get(key)) {
    await new Promise(r => setTimeout(r, 25));
  }
  locks.set(key, true);
  try {
    return await fn();
  } finally {
    locks.delete(key);
  }
}

function now() { return Date.now(); }
function makeId() { return uuidv4(); }

/* =========================
   Ludo Game Engine
   =========================
   Light implementation of standard Ludo rules.
   Main ring: 52 squares (0..51)
   Entry indices per color: red 0, green 13, yellow 26, blue 39
   Home path length: 6 (0..5), finishing at step 5 (then token finished)
*/
const COLORS = ['red', 'green', 'yellow', 'blue'];
const ENTRY_INDEX = { red: 0, green: 13, yellow: 26, blue: 39 };
const SAFE_INDICES = new Set([0, 8, 13, 21, 26, 34, 39, 47]); // typical Ludo safe squares
const MAX_PLAYERS = CONFIG.MAX_PLAYERS;

function normalize(i) { return ((i % 52) + 52) % 52; }

function makeToken(color, n) {
  return { id: `${color[0]}${n}`, color, state: 'yard', pos: null }; // states: yard, main, homePath, finished
}

function createGameState(chatId, creator) {
  const creatorId = creator.sender || creator.pushName || `player_${makeId().slice(0,6)}`;
  const color = COLORS[0];
  const player = {
    id: creatorId,
    name: creator.pushName || 'Player',
    color,
    tokens: [0,1,2,3].map(i => makeToken(color, i)),
    joinedAt: now()
  };
  return {
    id: makeId(),
    chatId,
    players: [player],
    status: 'waiting', // waiting, running, finished
    currentTurnIndex: 0,
    lastDice: null,
    turnStartedAt: null,
    createdAt: now(),
    options: { turnTimeoutMs: CONFIG.TURN_TIMEOUT_MS }
  };
}

/* helpers to find occupants on main ring */
function occupantsOnMain(game, index) {
  const out = [];
  for (const p of game.players) {
    for (const t of p.tokens) {
      if (t.state === 'main' && normalize(t.pos) === normalize(index)) out.push({ player: p, token: t });
    }
  }
  return out;
}

function isSafeIndex(i) { return SAFE_INDICES.has(normalize(i)); }

/* compute steps from a main pos to the point where entering home path becomes possible */
function distanceToEntryBefore(pos, color) {
  const entry = ENTRY_INDEX[color];
  const before = normalize(entry - 1);
  const a = normalize(pos);
  const b = before;
  if (b >= a) return b - a;
  return 52 - (a - b);
}

/* compute legal moves for a player given dice roll */
function computeLegalMovesForPlayer(game, player, dice) {
  const moves = [];
  for (let ti = 0; ti < player.tokens.length; ti++) {
    const t = player.tokens[ti];
    if (t.state === 'finished') continue;
    if (t.state === 'yard') {
      if (dice === 6) {
        const entry = ENTRY_INDEX[player.color];
        const capture = captureIfAny(game, entry, player.color);
        moves.push({ tokenIndex: ti, from: 'yard', to: { state: 'main', pos: entry }, moveType: 'enter', capture });
      }
      continue;
    }
    if (t.state === 'main') {
      const stepsToBeforeEntry = distanceToEntryBefore(t.pos, player.color);
      if (dice <= stepsToBeforeEntry) {
        const dest = normalize(t.pos + dice);
        const capture = captureIfAny(game, dest, player.color);
        moves.push({ tokenIndex:ti, from:'main', to:{state:'main', pos:dest}, moveType:'move', capture });
      } else {
        // moving into home path
        const stepsIntoHome = dice - (stepsToBeforeEntry + 1); // 0 means first home step
        if (stepsIntoHome > 5) {
          // overshoot -> illegal
        } else if (stepsIntoHome === 5) {
          moves.push({ tokenIndex:ti, from:'main', to:{state:'finished'}, moveType:'finish' });
        } else {
          moves.push({ tokenIndex:ti, from:'main', to:{state:'homePath', pos: stepsIntoHome}, moveType:'enterHomePath' });
        }
      }
      continue;
    }
    if (t.state === 'homePath') {
      const target = t.pos + dice;
      if (target > 5) continue; // overshoot
      if (target === 5) moves.push({ tokenIndex:ti, from:'homePath', to:{state:'finished'}, moveType:'finish' });
      else moves.push({ tokenIndex:ti, from:'homePath', to:{state:'homePath', pos:target}, moveType:'homeMove' });
      continue;
    }
  }
  return moves;
}

function captureIfAny(game, index, movingColor) {
  const occ = occupantsOnMain(game, index).filter(o => o.player.color !== movingColor);
  if (occ.length === 0) return null;
  if (isSafeIndex(index)) return null;
  return occ;
}

/* Apply a move (assumes move legal). Returns events and updated game and a rendered image buffer */
async function applyMoveAndRender(chatId, playerId, tokenIndex, dice) {
  return withLock(chatId, async () => {
    const game = loadInMemoryGame(chatId);
    if (!game) throw new Error('Game not found');
    if (game.status !== 'running') throw new Error('Game not running');
    const pIndex = game.players.findIndex(p => p.id === playerId);
    if (pIndex === -1) throw new Error('Player not in game');
    if (pIndex !== game.currentTurnIndex) throw new Error('Not your turn');

    const player = game.players[pIndex];
    const moves = computeLegalMovesForPlayer(game, player, dice);
    if (!moves.length) {
      // no move -> update lastDice and advance turn (even if dice==6 per standard rules in some variants; here we advance)
      game.lastDice = dice;
      game.turnStartedAt = now();
      game.currentTurnIndex = (game.currentTurnIndex + 1) % game.players.length;
      saveGame(chatId, game);
      persistInMemoryGame(chatId, game);
      const buf = await renderBoard(game);
      return { moved:false, reason:'no legal moves', boardBuffer: buf, game };
    }

    const move = moves.find(m => m.tokenIndex === tokenIndex);
    if (!move) throw new Error('Selected token cannot move with this dice result');

    const token = player.tokens[tokenIndex];
    const events = [];

    // captures
    if (move.capture && Array.isArray(move.capture) && move.capture.length) {
      for (const e of move.capture) {
        e.token.state = 'yard';
        e.token.pos = null;
        events.push({ type:'capture', capturedPlayer: e.player.name, tokenId: e.token.id });
      }
    }

    // perform move
    if (move.to.state === 'main') {
      token.state = 'main';
      token.pos = normalize(move.to.pos);
    } else if (move.to.state === 'homePath') {
      token.state = 'homePath';
      token.pos = move.to.pos;
    } else if (move.to.state === 'finished') {
      token.state = 'finished';
      token.pos = null;
      events.push({ type:'tokenFinished', player: player.name, tokenId: token.id });
    } else if (move.moveType === 'enter') {
      token.state = 'main';
      token.pos = move.to.pos;
    }

    game.lastDice = dice;
    game.turnStartedAt = now();

    // win check
    const finishedCount = player.tokens.filter(t => t.state === 'finished').length;
    if (finishedCount === 4) {
      game.status = 'finished';
      events.push({ type: 'won', player: player.name, color: player.color });
    } else {
      if (dice === 6) {
        // extra turn: keep currentTurnIndex
      } else {
        game.currentTurnIndex = (game.currentTurnIndex + 1) % game.players.length;
      }
    }

    saveGame(chatId, game);
    persistInMemoryGame(chatId, game);
    const buf = await renderBoard(game);
    return { moved:true, events, boardBuffer: buf, game };
  });
}

/* =========================
   In-memory game cache (reloaded from DB on startup)
   ========================= */
const GAMES = new Map();

function persistInMemoryGame(chatId, gameState) {
  GAMES.set(chatId, gameState);
}

function loadInMemoryGame(chatId) {
  if (GAMES.has(chatId)) return GAMES.get(chatId);
  const g = loadGame(chatId);
  if (g) GAMES.set(chatId, g);
  return g;
}

function loadAllSavedGamesToMemory() {
  const rows = listSavedGames();
  for (const r of rows) {
    const g = loadGame(r.chat_id);
    if (g) GAMES.set(r.chat_id, g);
  }
}

/* =========================
   Renderer (Canvas)
   ========================= */
const SIZE = 1200;
function createPositions() {
  // Build 52 positions around a perimeter, similar to modular earlier approach
  const coords = [];
  const perSide = 13;
  const margin = SIZE / 12;
  const x0 = margin, x1 = SIZE - margin, y0 = margin, y1 = SIZE - margin;
  // top
  for (let i = 0; i < perSide; i++) coords.push({ x: x0 + i * ((x1 - x0) / (perSide - 1)), y: y0 });
  // right
  for (let i = 1; i < perSide; i++) coords.push({ x: x1, y: y0 + i * ((y1 - y0) / (perSide - 1)) });
  // bottom
  for (let i = 1; i < perSide; i++) coords.push({ x: x1 - i * ((x1 - x0) / (perSide - 1)), y: y1 });
  // left
  for (let i = 1; i < perSide; i++) coords.push({ x: x0, y: y1 - i * ((y1 - y0) / (perSide - 1)) });
  return coords.slice(0, 52);
}
const POS = createPositions();
const PLAYER_COLORS = { red: '#e53935', green: '#43a047', yellow: '#fdd835', blue: '#1e88e5' };

function roundRectPath(ctx, x, y, w, h, r) {
  ctx.beginPath();
  ctx.moveTo(x + r, y);
  ctx.arcTo(x + w, y, x + w, y + h, r);
  ctx.arcTo(x + w, y + h, x, y + h, r);
  ctx.arcTo(x, y + h, x, y, r);
  ctx.arcTo(x, y, x + w, y, r);
  ctx.closePath();
}

function occupantsOnPosition(game, pos) {
  const out = [];
  for (const p of game.players) for (const t of p.tokens) {
    if (t.state === 'main' && normalize(t.pos) === normalize(pos)) out.push({ player: p, token: t });
  }
  return out;
}

function yardPositionFor(color, tokenIndex) {
  const pad = 40, area = SIZE / 3.5;
  switch(color) {
    case 'red': return { x: 40 + tokenIndex * 50, y: 40 };
    case 'green': return { x: SIZE - 40 - tokenIndex * 50, y: 40 };
    case 'yellow': return { x: SIZE - 40 - tokenIndex * 50, y: SIZE - 40 };
    case 'blue': return { x: 40 + tokenIndex * 50, y: SIZE - 40 };
    default: return { x: 60, y: 60 };
  }
}

function homePathPosition(color, step) {
  const center = { x: SIZE / 2, y: SIZE / 2 }, offset = 80;
  const factor = (step + 1) / 6;
  switch(color) {
    case 'red': return { x: center.x - offset + factor * offset, y: center.y - offset };
    case 'green': return { x: center.x + offset, y: center.y - offset + factor * offset };
    case 'yellow': return { x: center.x + offset - factor * offset, y: center.y + offset };
    case 'blue': return { x: center.x - offset, y: center.y + offset - factor * offset };
    default: return center;
  }
}

function finishedPosition(color, index) {
  const center = { x: SIZE / 2, y: SIZE / 2 }, offset = 20;
  switch(color) {
    case 'red': return { x: center.x - 20 + index * offset, y: center.y - 40 };
    case 'green': return { x: center.x + 20 - index * offset, y: center.y - 40 };
    case 'yellow': return { x: center.x + 20 - index * offset, y: center.y + 40 };
    case 'blue': return { x: center.x - 20 + index * offset, y: center.y + 40 };
    default: return center;
  }
}

async function renderBoard(game) {
  const canvas = createCanvas(SIZE, SIZE);
  const ctx = canvas.getContext('2d');

  // background
  ctx.fillStyle = '#fff8e1';
  ctx.fillRect(0, 0, SIZE, SIZE);
  ctx.strokeStyle = '#333';
  ctx.lineWidth = 4;
  ctx.strokeRect(10, 10, SIZE - 20, SIZE - 20);

  // main squares
  const sz = 44;
  for (let i = 0; i < 52; i++) {
    const c = POS[i];
    ctx.fillStyle = '#eee';
    ctx.strokeStyle = '#999';
    ctx.lineWidth = 2;
    roundRectPath(ctx, c.x - sz/2, c.y - sz/2, sz, sz, 8);
    ctx.fill();
    ctx.stroke();
  }

  // color entry highlights
  Object.entries(ENTRY_INDEX).forEach(([color, idx]) => {
    const c = POS[idx];
    ctx.fillStyle = PLAYER_COLORS[color];
    ctx.globalAlpha = 0.12;
    roundRectPath(ctx, c.x - 46/2, c.y - 46/2, 46, 46, 8);
    ctx.fill();
    ctx.globalAlpha = 1;
  });

  // home corners
  const size = SIZE / 3.5; const pad = 20; const areaSz = size - pad;
  const corners = [
    { x: 20 + pad/2, y: 20 + pad/2, color: 'red' },
    { x: SIZE - size + pad/2, y: 20 + pad/2, color: 'green' },
    { x: SIZE - size + pad/2, y: SIZE - size + pad/2, color: 'yellow' },
    { x: 20 + pad/2, y: SIZE - size + pad/2, color: 'blue' }
  ];
  corners.forEach(cn => {
    ctx.fillStyle = PLAYER_COLORS[cn.color];
    ctx.globalAlpha = 0.12;
    ctx.fillRect(cn.x, cn.y, areaSz, areaSz);
    ctx.globalAlpha = 1;
    ctx.strokeStyle = '#666';
    ctx.strokeRect(cn.x, cn.y, areaSz, areaSz);
  });

  // tokens
  const tokenRadius = 18;
  for (const p of game.players) {
    for (let i = 0; i < p.tokens.length; i++) {
      const t = p.tokens[i];
      let x, y;
      if (t.state === 'yard') {
        const pos = yardPositionFor(p.color, i);
        x = pos.x; y = pos.y;
      } else if (t.state === 'main') {
        const c = POS[normalize(t.pos)];
        const occ = occupantsOnPosition(game, t.pos);
        let idx = occ.findIndex(o => o.token.id === t.id);
        if (idx < 0) idx = 0;
        const offset = -10 + idx * 10;
        x = c.x + offset; y = c.y + offset;
      } else if (t.state === 'homePath') {
        const pos = homePathPosition(p.color, t.pos);
        x = pos.x; y = pos.y;
      } else { // finished
        const pos = finishedPosition(p.color, i);
        x = pos.x; y = pos.y;
      }

      // shadow
      ctx.beginPath();
      ctx.fillStyle = 'rgba(0,0,0,0.18)';
      ctx.arc(x+3, y+3, tokenRadius, 0, Math.PI*2);
      ctx.fill();

      ctx.beginPath();
      ctx.fillStyle = PLAYER_COLORS[p.color];
      ctx.strokeStyle = '#222';
      ctx.lineWidth = 2;
      ctx.arc(x, y, tokenRadius, 0, Math.PI*2);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = '#fff';
      ctx.font = 'bold 12px Sans';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText(String(i+1), x, y);
    }
  }

  // HUD
  const hudX = 20; let hudY = SIZE - 140;
  ctx.fillStyle = '#000';
  ctx.font = 'bold 16px Sans';
  ctx.fillText('Players:', hudX, hudY);
  hudY += 26;
  for (let i = 0; i < game.players.length; i++) {
    const p = game.players[i];
    ctx.fillStyle = PLAYER_COLORS[p.color];
    ctx.fillRect(hudX, hudY - 14, 12, 12);
    ctx.fillStyle = '#000';
    ctx.font = (game.currentTurnIndex === i ? 'bold 16px Sans' : '14px Sans');
    ctx.fillText(`${p.name} (${p.color}) - remaining: ${p.tokens.filter(t => t.state !== 'finished').length}`, hudX + 24, hudY);
    if (game.currentTurnIndex === i) {
      ctx.fillStyle = '#000';
      ctx.font = 'italic 12px Sans';
      ctx.fillText(' << current turn', hudX + 360, hudY);
    }
    hudY += 24;
  }

  // last dice
  hudY += 8;
  ctx.fillStyle = '#000';
  ctx.font = 'bold 14px Sans';
  ctx.fillText(`Last Dice: ${game.lastDice || '-'}`, hudX, hudY);

  return canvas.toBuffer('image/png');
}

/* =========================
   WhatsApp (Baileys) Integration
   ========================= */
let sock = null;
let sendMessage = null;
let sendImage = null;
let savedAuthState = null;

async function initWhatsApp(onMessage) {
  const { state, saveState } = useSingleFileAuthState(CONFIG.AUTH_FILE);
  savedAuthState = state;

  const { version } = await fetchLatestBaileysVersion();
  logger.info('Baileys version: %o', version);

  const store = makeInMemoryStore({ logger });
  const storePath = path.join(CONFIG.DATA_DIR, 'baileys_store.json');
  if (fs.existsSync(storePath)) {
    try { store.readFromFile(storePath); } catch(e) { logger.warn('Could not read store file', e.message); }
  }
  setInterval(() => store.writeToFile(storePath), 10000);

  sock = makeWASocket({ version, printQRInTerminal: true, auth: state, logger });
  sock.ev.on('creds.update', saveState);
  store.bind(sock.ev);

  sock.ev.on('messages.upsert', async m => {
    if (!m || !m.messages) return;
    for (const message of m.messages) {
      if (!message.message || (message.key && message.key.remoteJid === 'status@broadcast')) continue;
      // determine sender: participant for groups, otherwise remoteJid
      const sender = (message.key && (message.key.participant || message.key.remoteJid)) || null;
      const chatId = message.key && message.key.remoteJid;
      const msgObj = {
        message,
        key: message.key,
        sender,
        from: chatId,
        pushName: message.pushName || '',
        timestamp: Date.now()
      };
      try {
        await onMessage(msgObj);
      } catch (e) {
        logger.error('onMessage handler failed: %s', e && e.stack || e);
      }
    }
  });

  sock.ev.on('connection.update', (update) => {
    logger.info({ update }, 'connection.update');
    const { connection, lastDisconnect } = update;
    if (connection === 'close') {
      const shouldReconnect = (lastDisconnect && lastDisconnect.error && lastDisconnect.error.output && lastDisconnect.error.output.statusCode !== DisconnectReason.loggedOut);
      logger.info({ shouldReconnect }, 'connection closed');
      if (shouldReconnect) {
        setTimeout(() => initWhatsApp(onMessage), 3000);
      } else {
        logger.info('Logged out; remove auth file to re-auth if needed');
      }
    } else if (connection === 'open') {
      logger.info('Connection opened');
    }
  });

  sendMessage = async (jid, content) => {
    if (!sock) throw new Error('WhatsApp not initialized');
    return sock.sendMessage(jid, content);
  };
  sendImage = async (jid, buffer, caption='') => {
    if (!sock) throw new Error('WhatsApp not initialized');
    return sock.sendMessage(jid, { image: buffer, caption });
  };

  logger.info('WhatsApp initialized. If this is the first run, scan the QR in the terminal output.');
}

/* check group admin */
async function isGroupAdmin(chatId, userId) {
  if (!sock) throw new Error('WhatsApp not initialized');
  if (!chatId || !chatId.endsWith('@g.us')) return false;
  try {
    const meta = await sock.groupMetadata(chatId);
    const p = (meta && meta.participants || []).find(x => x.id === userId);
    return p && (p.admin === 'admin' || p.admin === 'superadmin');
  } catch (e) {
    logger.warn('isGroupAdmin error: %s', e && e.message);
    return false;
  }
}

/* =========================
   Commands handling
   ========================= */
function extractText(message) {
  if (!message) return null;
  if (message.conversation) return message.conversation;
  if (message.extendedTextMessage && message.extendedTextMessage.text) return message.extendedTextMessage.text;
  if (message.imageMessage && message.imageMessage.caption) return message.imageMessage.caption;
  return null;
}

async function handleIncomingMessage(msg) {
  const text = extractText(msg.message);
  if (!text) return;
  if (!text.trim().startsWith('!')) return;
  const chatId = msg.key.remoteJid || msg.from;
  const parts = text.trim().split(/\s+/);
  const cmd = parts[0].toLowerCase();

  try {
    switch (cmd) {
      case '!create':
        await withLock(chatId, async () => {
          if (loadInMemoryGame(chatId)) throw new Error('A game already exists in this chat.');
          const game = createGameState(chatId, msg);
          persistInMemoryGame(chatId, game);
          saveGame(chatId, game);
          await sendMessage(chatId, { text: `Game created. ${msg.pushName || 'Player'} joined as ${game.players[0].color}. Use !join to add players, then !start.` });
        });
        break;

      case '!join':
        await withLock(chatId, async () => {
          const game = loadInMemoryGame(chatId);
          if (!game) throw new Error('No game here. Use !create to start one.');
          if (game.status !== 'waiting') throw new Error('Game already started.');
          if (game.players.length >= CONFIG.MAX_PLAYERS) throw new Error(`Game full (max ${CONFIG.MAX_PLAYERS}).`);
          if (game.players.find(p => p.id === msg.sender)) throw new Error('You already joined.');
          const used = new Set(game.players.map(p => p.color));
          const color = COLORS.find(c => !used.has(c));
          const player = { id: msg.sender || msg.pushName || makeId(), name: msg.pushName || 'Player', color, tokens: [0,1,2,3].map(i=>makeToken(color,i)), joinedAt: now() };
          game.players.push(player);
          saveGame(chatId, game);
          persistInMemoryGame(chatId, game);
          await sendMessage(chatId, { text: `${player.name} joined as ${player.color}. (${game.players.length} players)` });
        });
        break;

      case '!leave':
        await withLock(chatId, async () => {
          const game = loadInMemoryGame(chatId);
          if (!game) throw new Error('No game here.');
          const idx = game.players.findIndex(p => p.id === msg.sender);
          if (idx === -1) throw new Error('You are not in the game.');
          const removed = game.players.splice(idx,1)[0];
          if (game.status === 'running' && game.players.length < CONFIG.MIN_PLAYERS) {
            deleteGame(chatId); GAMES.delete(chatId);
            await sendMessage(chatId, { text: `${removed.name} left; not enough players remain — game ended.` });
            return;
          }
          saveGame(chatId, game);
          persistInMemoryGame(chatId, game);
          await sendMessage(chatId, { text: `${removed.name} left the game.` });
        });
        break;

      case '!start':
        await withLock(chatId, async () => {
          const game = loadInMemoryGame(chatId);
          if (!game) throw new Error('No game here.');
          if (game.players.length < CONFIG.MIN_PLAYERS) throw new Error(`Need at least ${CONFIG.MIN_PLAYERS} players to start.`);
          game.status = 'running';
          game.currentTurnIndex = 0;
          game.turnStartedAt = now();
          saveGame(chatId, game);
          persistInMemoryGame(chatId, game);
          const img = await renderBoard(game);
          await sendImage(chatId, img, `Game started. Current turn: ${game.players[game.currentTurnIndex].name} (${game.players[game.currentTurnIndex].color}). Use !roll to roll the dice.`);
        });
        break;

      case '!roll':
        await withLock(chatId, async () => {
          const game = loadInMemoryGame(chatId);
          if (!game) throw new Error('No game here.');
          if (game.status !== 'running') throw new Error('Game not running.');
          const player = game.players[game.currentTurnIndex];
          if (player.id !== msg.sender) {
            await sendMessage(chatId, { text: `It's not your turn. Current: ${player.name}` });
            return;
          }
          const die = Math.floor(Math.random()*6)+1;
          const moves = computeLegalMovesForPlayer(game, player, die);
          game.lastDice = die;
          game.turnStartedAt = now();
          saveGame(chatId, game);
          persistInMemoryGame(chatId, game);
          const img = await renderBoard(game);
          let caption = `You rolled a ${die}.\n`;
          if (!moves.length) caption += 'No legal moves. Turn will be skipped.';
          else if (moves.length === 1) caption += `One move: token ${moves[0].tokenIndex+1} -> ${describeMove(moves[0])}. Use !move ${moves[0].tokenIndex+1}.`;
          else {
            caption += 'Multiple moves available:\n';
            moves.forEach(m => caption += `- token ${m.tokenIndex+1}: ${describeMove(m)}\n`);
            caption += 'Choose with: !move <tokenNumber>';
          }
          await sendImage(chatId, img, caption);
        });
        break;

      case '!move':
        await withLock(chatId, async () => {
          if (parts.length < 2) throw new Error('Usage: !move <tokenNumber>');
          const idx = parseInt(parts[1], 10);
          if (isNaN(idx) || idx < 1 || idx > 4) throw new Error('Token number must be 1..4');
          const game = loadInMemoryGame(chatId);
          if (!game) throw new Error('No game here.');
          if (game.status !== 'running') throw new Error('Game not running.');
          const player = game.players[game.currentTurnIndex];
          if (player.id !== msg.sender) throw new Error('Not your turn.');
          const die = game.lastDice;
          if (!die) throw new Error('You need to roll first (use !roll).');
          const result = await applyMoveAndRender(chatId, msg.sender, idx-1, die);
          if (!result.moved) {
            await sendImage(chatId, result.boardBuffer, `No move possible for token ${idx}. Reason: ${result.reason}`);
            return;
          }
          let caption = `${player.name} moved token ${idx}. Dice: ${die}.\n`;
          if (result.events && result.events.length) {
            for (const ev of result.events) {
              if (ev.type === 'capture') caption += `Captured tokens of ${ev.capturedPlayer}!\n`;
              if (ev.type === 'won') caption += `🏆 ${ev.player} has won the game!\n`;
            }
          }
          if (result.game.status === 'finished') caption += '\nGame finished. Use !create to start a new game.';
          else {
            const next = result.game.players[result.game.currentTurnIndex];
            caption += `\nNext: ${next.name} (${next.color}).`;
          }
          await sendImage(chatId, result.boardBuffer, caption);
        });
        break;

      case '!board':
        await withLock(chatId, async () => {
          const game = loadInMemoryGame(chatId);
          if (!game) { await sendMessage(chatId, { text: 'No game in this chat.' }); return; }
          const img = await renderBoard(game);
          await sendImage(chatId, img, 'Current board:');
        });
        break;

      case '!status':
        await withLock(chatId, async () => {
          const game = loadInMemoryGame(chatId);
          if (!game) { await sendMessage(chatId, { text: 'No game here.' }); return; }
          let text = `Game status: ${game.status}\nPlayers:\n`;
          game.players.forEach((p,i) => {
            text += `${i+1}. ${p.name} (${p.color}) - finished tokens: ${p.tokens.filter(t=>t.state==='finished').length}\n`;
          });
          text += `Current turn: ${game.players[game.currentTurnIndex].name}\n`;
          await sendMessage(chatId, { text });
        });
        break;

      case '!help':
        await sendMessage(chatId, { text:
`Ludo Bot Commands:
!create - create and join
!join - join a waiting game
!leave - leave game
!start - start (requires ${CONFIG.MIN_PLAYERS} players)
!roll - roll dice when it's your turn
!move <tokenNumber> - move token (1..4)
!board - show board
!status - textual status
!end - force-end game (group admins only in groups)
!help - show this message`
        });
        break;

      case '!end':
        await withLock(chatId, async () => {
          const isGroup = chatId && chatId.endsWith('@g.us');
          if (isGroup) {
            const allowed = await isGroupAdmin(chatId, msg.sender);
            if (!allowed) {
              await sendMessage(chatId, { text: 'Only group admins can end the game.' });
              return;
            }
          }
          const game = loadInMemoryGame(chatId);
          if (!game) { await sendMessage(chatId, { text: 'No game to end.' }); return; }
          deleteGame(chatId);
          GAMES.delete(chatId);
          await sendMessage(chatId, { text: 'Game ended by admin.' });
        });
        break;

      default:
        await sendMessage(chatId, { text: `Unknown command ${cmd}. Use !help` });
    }
  } catch (e) {
    logger.warn('Command error: %s', e && e.message);
    try { await sendMessage(chatId, { text: `Error: ${e.message}` }); } catch (_) {}
  }
}

/* small helper to describe a move for captions */
function describeMove(m) {
  if (m.moveType === 'enter') return `enter board at ${m.to.pos + 1}`;
  if (m.moveType === 'enterHomePath') return `enter home path step ${m.to.pos + 1}`;
  if (m.moveType === 'finish') return `reach home!`;
  if (m.to && m.to.state === 'main') return `to main square ${m.to.pos + 1}`;
  if (m.to && m.to.state === 'homePath') return `to home path ${m.to.pos + 1}`;
  return 'move';
}

/* =========================
   Startup sequence
   ========================= */
async function main() {
  logger.info('Starting single-file WhatsApp Ludo Bot');
  // load saved games to memory
  loadAllSavedGamesToMemory();

  // init WhatsApp
  await initWhatsApp(handleIncomingMessage);

  // bind sendMessage/sendImage references
  // (already created in initWhatsApp)

  // print some helpful info
  logger.info('Bot ready. Commands: !create, !join, !start, !roll, !move, !board, !status, !help, !leave, !end');
  logger.info('Data dir: %s', CONFIG.DATA_DIR);
  logger.info('DB path: %s', CONFIG.DB_PATH);
}

process.on('unhandledRejection', (r) => {
  logger.error('UnhandledRejection: %o', r);
});
process.on('uncaughtException', (err) => {
  logger.error('UncaughtException: %s', err && err.stack);
  // in production you'd decide whether to exit; for now keep running
});

main().catch(err => {
  logger.error('Failed starting bot: %s', err && err.stack || err);
});

/* End of single-file bot */
