#!/usr/bin/env node
/**
 * task-keeper: every task leaves a written method behind, and a work file is
 * deleted only while a copy with the same bytes exists.
 *
 *   start <name> "<what was asked>"  make a work folder with a METHOD.md to fill in
 *   finish <name>                    check METHOD.md, copy the folder, read every copy back
 *   backup [<name> ...]              copy what has no copy yet
 *   find [<words>]                   search the methods of earlier tasks
 *   status                           what has a copy, what has none, and why
 *   restore <name> [--to <folder>]   put copies back; never writes over a file
 *   allow-delete on|off              off until a person wants it on
 *   prune <name> ...                 delete a finished task's files that have a copy
 *
 * TASK_KEEPER_HOME    records and methods, default ~/.task-keeper
 * TASK_KEEPER_ROOT    the work folder, default ~/.task-keeper/work
 * TASK_KEEPER_COPIES  where copies go, default ~/.task-keeper/copies
 *
 * There is no lock. Records are only ever added, one line per copied file, and
 * prune trusts no record: it compares the file and its copy again, then deletes.
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import { spawnSync } from 'node:child_process';

const HOME = path.resolve(process.env.TASK_KEEPER_HOME || path.join(os.homedir(), '.task-keeper'));
let ROOT = path.resolve(process.env.TASK_KEEPER_ROOT || path.join(HOME, 'work'));
let COPIES = path.resolve(process.env.TASK_KEEPER_COPIES || path.join(HOME, 'copies'));
const LEDGER = path.join(HOME, 'ledger.jsonl');
const METHODS = path.join(HOME, 'methods');
const SWITCH = path.join(HOME, 'delete-enabled');
const MOVING = '.task-keeper-deleting';
const TODO = 'FILL THIS IN';
const CHUNK = 1 << 20;
const LOOK_INSIDE_MAX = 200 * CHUNK;

const HEADINGS = {
  'What came out': 'the finished files and where they went',
  'Why this way': 'the choices that mattered and what was rejected',
  'Where everything came from': 'inputs, links and versions; never keys or passwords',
  'How to do it again': 'the exact steps and commands, in order',
  'How it was checked': 'what was tested and what the result was',
  'What did not work': 'dead ends and what is still open',
};

const REBUILT = /^(node_modules|__pycache__|\.?venv|\.(pytest|ruff|mypy)_cache|\.turbo|\.npm|\.pnpm-store|\.cache|\.git|\.hg|\.svn)$/;
const KEY_NAME = new RegExp('^(' + [
  String.raw`\.env(?!\.(example|sample|template)$)(\..*)?`, String.raw`.+\.env`, String.raw`.*env\.sh`,
  String.raw`\.(ssh|aws|azure|gnupg|kube|docker|gcloud|netrc|pgpass|npmrc|pypirc|git-credentials|htpasswd|boto|s3cfg|my\.cnf)`, '_netrc', String.raw`\.envrc`, '.*kubeconfig.*', String.raw`logins\.json`, String.raw`key[34]\.db`,
  String.raw`id_(rsa|dsa|ecdsa|ed25519)[^.]*`, String.raw`wallet\.dat`, 'login data.*',
  String.raw`.*\.(pem|der|p12|pkcs12|pfx|p8|pkcs8|key|ppk|jks|keystore|kdbx?|ovpn|gpg|pgp|age|keychain(-db)?)`,
  String.raw`(.*[._ -])?(credentials?|secrets?|passwords?|passwd|api[._ -]?keys?|service[._ -]?account)([._ -].*)?`,
  String.raw`(.*[._ -])?(tokens?|cookies?|auth)([._ -][^.]*)?(\.(json|txt|csv|ya?ml|toml|ini|sqlite|db)(-\w+)?)?`,
].join('|') + ')$', 'i');
const KEY_TEXT = new RegExp([
  '-----BEGIN [A-Z ]*PRIVATE KEY', 'PuTTY-User-Key-File', 'AGE-SECRET-KEY-1',
  String.raw`\bgh[pousr]_[A-Za-z0-9]{30}`, String.raw`github[_]pat_[A-Za-z0-9_]{40}`, 'glpat-[A-Za-z0-9_-]{20}',
  String.raw`\bsk-[A-Za-z0-9_-]{32}`, String.raw`\b[sr]k_(live|test)_[A-Za-z0-9]{16}`, String.raw`\bA(KIA|SIA)[0-9A-Z]{16}`,
  'xox[a-z]-[A-Za-z0-9-]{10}', 'xapp-[A-Za-z0-9-]{20}', 'hooks\\.slack\\.com/services/\\w', 'AIza[0-9A-Za-z_-]{35}', 'ya29\\.[A-Za-z0-9_-]{20}',
  'npm_[A-Za-z0-9]{36}', 'hf_[A-Za-z0-9]{30}', 'tskey-[a-z]+-[A-Za-z0-9-]{10}', String.raw`SG\.[A-Za-z0-9_-]{16,}\.[A-Za-z0-9_-]{16}`,
  String.raw`eyJ[A-Za-z0-9_-]{15,}\.eyJ[A-Za-z0-9_-]{15,}\.`, String.raw`\b\d{8,10}:[A-Za-z0-9_-]{35}\b`,
  String.raw`[a-z]:\/\/(?:(?![\/:@"'])[!-~]){0,80}:(?:(?![\/@"'])[!-~]){3,200}@`, String.raw`\b[Bb][Ee][Aa][Rr][Ee][Rr] [A-Za-z0-9._~+\/-]{20}`,
  String.raw`[Aa]uthorization\\?["']?\s*[:=]\s*\\?["']?(?:[Bb]asic|BASIC|[Tt]oken) [!-~]{8}`, String.raw`\s(?:-u|--user)[ =]["']?[\w.@-]{1,60}:(?!\d+\b)(?!\$)[!-~]{4}`,
  'client-key-data', 'LS0tLS1CRUdJTi',
].join('|'));
// A table with a column for passwords or keys.
const KEY_COLUMN = /(?:^(?:[^\n,;\t]{0,80}[,;\t]){0,40}|\|[ \t]+)["']?(?:user[_ -]?|login[_ -]?)?(?:password|passwd|passphrase|pwd|secret|(?:api|access|secret|private)[_ -]?(?:key|token|secret))["']?(?:[,;\t]|[ \t]+\||\r?$)/im;
const KEY_WORD = String.raw`pass(?:word|wd|phrase|code)?(?![a-z])|password|pwd|secret(?!ar)|token(?!i[zs])|credential`;
const KEY_VALUE = new RegExp(String.raw`(${KEY_WORD}|(?:api|access|auth|account|private|encryption|signing|license|app|master|client|service|ssh|session|webhook)[_ -]?key|[_-]key)([\w.-]{0,40}[\\"'\x60\]]{0,3})(\s*(?::=|=>|[:=])\s*|\s+is\s+|\s+|,)(?:\\{0,3}(["'\x60])((?:(?!\4)[ -~]){6,200})\4|((?:(?!["'\x60<>{},;])[!-~]){6,200}))`, 'gi');
const NOT_A_VALUE = /^((process|os|env|self|this|config|string|required|optional|undefined|boolean|number|false|return)\b|\$\{|\$\(|\$[A-Z_][A-Z0-9_]*$|\$[a-z_]+$|%[A-Z_]+%$|your[ _-]|\*+$|\.+$|x+$|<.*>$)/;
/** Whether a match of KEY_VALUE is a value, and not a variable, a call, a number or a word in a sentence. */
function isKeyValue([, word, rest, between, quote, quoted, bare]) {
  const v = quoted ?? bare;
  if (NOT_A_VALUE.test(v)) return false;
  const mixed = /\d/.test(v) && /[A-Za-z]/.test(v);
  if (/^[_-]key$/i.test(word)) return /[:=]/.test(between) && mixed && v.length >= 12 && !v.includes(' ');
  if (!/[:=]/.test(between)) return mixed && !/^pass$/i.test(word);
  if (/^(pass|pwd)/i.test(word) && quote) return true;
  if (/^[A-Z_-]+$/.test(word) && between === '=') return !/^[\d._]+$/.test(v);
  if (quote) return !v.includes(' ') && !/^[\d._]+$/.test(v);
  if (/^[A-Za-z_$][\w$.]*[([]/.test(v)) return false;
  const name = v.replace(/[)\].]+$/, '');
  if (/^[A-Za-z_$][A-Za-z_$]*(\.[A-Za-z_$]+)+$/.test(name)) return false;
  if (/^[A-Za-z_$]+$/.test(name)) return !/^s\b/i.test(rest) && !new RegExp(KEY_WORD + '|key', 'i').test(name) && !/^\s+=/.test(between);
  return !/^[\d._]+$/.test(name) || /^(pass|pwd)/i.test(word);
}

const now = () => new Date().toISOString();
const rand = () => crypto.randomBytes(6).toString('hex');
const keyInText = (s) => KEY_TEXT.test(s) || KEY_COLUMN.test(s) || [...s.matchAll(KEY_VALUE)].some(isKeyValue);
const keyInBytes = (b) => {
  const s = b.toString('latin1');
  return keyInText(s) || (s.includes('</') && keyInText(s.replace(/<[^<>]{0,500}>/g, '\n'))) || (s.includes('\0') && keyInText(s.replaceAll('\0', '')));
};
const lstat = (p) => { try { return fs.lstatSync(p, { bigint: true }); } catch (e) { if (e.code === 'ENOENT' || e.code === 'ENOTDIR') return null; throw e; } };
const isFolder = (p) => !!lstat(p)?.isDirectory();
const stamp = (st) => [st.ino, st.size, st.mtimeNs, st.ctimeNs].join('-');
const taskName = (s) => /^[\p{L}\p{N}_][^/\\\p{C}]{0,79}$/u.test(s || '');

/* ---------- files ---------- */
function open(p) {
  const fd = fs.openSync(p, fs.constants.O_RDONLY | (fs.constants.O_NOFOLLOW || 0) | (fs.constants.O_NONBLOCK || 0));
  const st = fs.fstatSync(fd, { bigint: true });
  if (st.isFile()) return { fd, st };
  fs.closeSync(fd);
  throw new Error('not a regular file');
}
function fill(fd, buf) {
  let n = 0;
  for (let r; n < buf.length && (r = fs.readSync(fd, buf, n, buf.length - n, null)) > 0;) n += r;
  return n;
}
/** Copy to a new file, flush it to disk and return its sha256. Never writes over anything. */
function copy(from, to) {
  const a = open(from);
  let b;
  try {
    fs.mkdirSync(path.dirname(to), { recursive: true, mode: 0o700 });
    b = fs.openSync(to, 'wx', 0o600 | Number(a.st.mode & 0o100n));
    const buf = Buffer.alloc(CHUNK);
    const hash = crypto.createHash('sha256');
    for (let n; (n = fill(a.fd, buf)) > 0;) {
      hash.update(buf.subarray(0, n));
      for (let w = 0; w < n;) w += fs.writeSync(b, buf, w, n - w);
    }
    fs.fsyncSync(b);
    return hash.digest('hex');
  } catch (e) {
    if (b !== undefined) fs.rmSync(to, { force: true });
    throw e;
  } finally {
    fs.closeSync(a.fd);
    if (b !== undefined) fs.closeSync(b);
  }
}
/** True only for two different files with the same bytes. */
function same(p, q) {
  const a = open(p);
  let b;
  try {
    b = open(q);
    if (a.st.size !== b.st.size || (a.st.ino === b.st.ino && a.st.dev === b.st.dev)) return false;
    const [x, y] = [Buffer.alloc(CHUNK), Buffer.alloc(CHUNK)];
    for (;;) {
      const n = fill(a.fd, x);
      if (n !== fill(b.fd, y) || !x.subarray(0, n).equals(y.subarray(0, n))) return false;
      if (n < CHUNK) return true;
    }
  } finally {
    fs.closeSync(a.fd);
    if (b) fs.closeSync(b.fd);
  }
}
/** Move a file to a free name. False, and nothing moved, when the name is taken. */
function moveTo(from, to) {
  fs.mkdirSync(path.dirname(to), { recursive: true });
  try { fs.linkSync(from, to); } catch (e) {
    const there = lstat(to);
    if (there && there.ino !== lstat(from)?.ino) return false;
    if (!there) { fs.renameSync(from, to); return true; }
  }
  fs.rmSync(from, { force: true });
  return true;
}
function dropEmptyFolders(dir) {
  if (!isFolder(dir)) return;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) if (e.isDirectory()) dropEmptyFolders(path.join(dir, e.name));
  try { fs.rmdirSync(dir); } catch { /* not empty */ }
}
function inUse(p) {
  if (process.platform === 'win32') return false; // Windows refuses to delete an open file
  if (process.platform !== 'linux') {
    const r = spawnSync('lsof', ['-t', '--', p], { encoding: 'utf8' });
    if (r.error || (r.status !== 0 && r.stderr.trim())) throw new Error('cannot tell whether a program still has it open');
    return !!r.stdout.trim();
  }
  const me = fs.statSync(p, { bigint: true });
  for (const pid of fs.readdirSync('/proc')) {
    if (!/^\d+$/.test(pid) || Number(pid) === process.pid) continue;
    let fds = [];
    try { fds = fs.readdirSync('/proc/' + pid + '/fd'); } catch { continue; }
    for (const fd of fds) {
      try { const st = fs.statSync('/proc/' + pid + '/fd/' + fd, { bigint: true }); if (st.ino === me.ino && st.dev === me.dev) return true; } catch { /* closed */ }
    }
  }
  return false;
}

/* ---------- keys ---------- */
/** Why a file must not be copied, or '' when it may be. */
function keyReason(p, name) {
  if (KEY_NAME.test(name)) return 'its name looks like a key or login';
  const { fd, st } = open(p);
  try {
    const buf = Buffer.alloc(CHUNK);
    let tail = Buffer.alloc(0);
    for (let n, first = true; (n = fill(fd, buf)) > 0; first = false) {
      const head = buf.subarray(0, 6).toString('latin1');
      if (first && /^PK\x03\x04/.test(head)) return st.size > LOOK_INSIDE_MAX ? 'it is packed and too large to look inside' : zipReason(fs.readFileSync(p), 0);
      if (first && /^(\x1f\x8b|BZh|7z\xbc\xaf|Rar!|\xfd7zXZ|\x28\xb5\x2f\xfd|\x04\x22\x4d\x18)/.test(head)) return 'it is packed, so a key inside would not be seen';
      const part = Buffer.concat([tail, buf.subarray(0, n)]);
      if (keyInBytes(part)) return 'its text looks like it holds a key or password';
      tail = Buffer.from(part.subarray(-8192));
    }
    return '';
  } finally { fs.closeSync(fd); }
}
/** Office files are zips too, so zips are opened in memory and every entry is read. */
function zipReason(z, depth) {
  const unseen = 'it is packed in a way that cannot be looked into';
  try {
    const end = z.lastIndexOf('PK\x05\x06', undefined, 'latin1');
    if (end < 0 || depth > 3) return unseen;
    let at = z.readUInt32LE(end + 16);
    let total = 0;
    for (let i = z.readUInt16LE(end + 10); i > 0; i -= 1) {
      if (z.readUInt32LE(at) !== 0x02014b50) return unseen;
      const [flags, method, size, nameLen] = [z.readUInt16LE(at + 8), z.readUInt16LE(at + 10), z.readUInt32LE(at + 20), z.readUInt16LE(at + 28)];
      const name = z.toString('utf8', at + 46, at + 46 + nameLen);
      const local = z.readUInt32LE(at + 42);
      const start = local + 30 + z.readUInt16LE(local + 26) + z.readUInt16LE(local + 28);
      at += 46 + nameLen + z.readUInt16LE(at + 30) + z.readUInt16LE(at + 32);
      if (name.endsWith('/')) continue;
      if (name.split('/').some((n) => KEY_NAME.test(n))) return 'it is packed and holds a file named like a key or login';
      if (flags & 1 || (method !== 0 && method !== 8) || start + size > z.length) return unseen;
      const raw = z.subarray(start, start + size);
      const body = method ? zlib.inflateRawSync(raw, { maxOutputLength: LOOK_INSIDE_MAX }) : raw;
      if ((total += body.length) > LOOK_INSIDE_MAX) return unseen;
      if (body.toString('latin1', 0, 4) === 'PK\x03\x04') { const r = zipReason(body, depth + 1); if (r) return r; }
      else if (/^(\x1f\x8b|BZh|7z\xbc\xaf|Rar!|\xfd7z|\x28\xb5\x2f\xfd)/.test(body.toString('latin1', 0, 4))) return unseen;
      else if (keyInBytes(body)) return 'it is packed and its text looks like it holds a key or password';
    }
    return '';
  } catch { return unseen; }
}

/* ---------- records ---------- */
function record(line) {
  // The newline in front keeps a line cut off by a crash from spoiling this one.
  const fd = fs.openSync(LEDGER, 'a', 0o600);
  try { fs.writeSync(fd, '\n' + JSON.stringify({ ...line, at: now() }) + '\n'); fs.fsyncSync(fd); } finally { fs.closeSync(fd); }
}
function load() {
  const files = new Map();
  const tasks = new Map();
  let text = '';
  try { text = fs.readFileSync(LEDGER, 'utf8'); } catch (e) { if (e.code !== 'ENOENT') throw e; }
  let damaged = 0;
  for (const line of text.split('\n')) {
    if (!line) continue;
    let r;
    try { r = JSON.parse(line); } catch { damaged += 1; continue; }
    if (r?.file) files.set(r.file, r);
    else if (r?.task) tasks.set(r.task, { ...tasks.get(r.task), finished: null, ...r });
  }
  return { files, tasks, damaged };
}
// A copy in a folder that is no longer the copies folder does not count.
const hasCopy = (r) => { const st = r?.copy.startsWith(COPIES + path.sep) && lstat(r.copy); return !!st && st.isFile() && String(st.size) === r.size; };
const oneDisk = () => fs.statSync(ROOT).dev === fs.statSync(COPIES).dev;
const deletionOn = () => { try { return fs.readFileSync(SWITCH, 'utf8') === ROOT; } catch { return false; } };

/* ---------- the work folder ---------- */
/** Whether folder `outer` is `p` or holds it, by identity, so links and mounts do not hide it. */
function holds(outer, p) {
  const o = fs.statSync(outer, { bigint: true });
  for (let d = fs.realpathSync.native(p); ; d = path.dirname(d)) {
    const st = fs.statSync(d, { bigint: true });
    if (st.ino === o.ino && st.dev === o.dev) return true;
    if (d === path.dirname(d)) return false;
  }
}
function prepare() {
  for (const d of [HOME, METHODS, COPIES, ROOT]) fs.mkdirSync(d, { recursive: true, mode: 0o700 });
  ROOT = fs.realpathSync.native(ROOT);
  COPIES = fs.realpathSync.native(COPIES);
  if (holds(ROOT, HOME) || holds(ROOT, COPIES) || holds(COPIES, ROOT)) {
    throw new Error('The work folder and the copies must not be inside each other. Work: ' + ROOT + '. Copies: ' + COPIES + '. Records: ' + HOME);
  }
  putBack();
}
/** A prune that was killed leaves its file in the MOVING folder. Put it back under its own name. */
function putBack() {
  const dir = path.join(ROOT, MOVING);
  if (!isFolder(dir)) return;
  const each = (d, rel) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const from = path.join(d, e.name);
      if (e.isDirectory()) each(from, path.join(rel, e.name));
      else if (!moveTo(from, path.join(ROOT, rel, e.name))) console.log('An interrupted prune left this file, and its old name is taken: ' + from);
    }
  };
  for (const id of fs.readdirSync(dir)) {
    try { each(path.join(dir, id), ''); } catch (e) { if (e.code !== 'ENOENT') throw e; }
  }
  dropEmptyFolders(dir);
}
const taskFolders = () => fs.readdirSync(ROOT).filter((n) => taskName(n) && isFolder(path.join(ROOT, n))).sort();
function folderOf(name) {
  if (!taskName(name)) throw new Error('Not a task name: ' + JSON.stringify(name ?? ''));
  const dir = path.join(ROOT, name);
  if (!isFolder(dir)) throw new Error('No work folder ' + dir);
  return dir;
}
/** Every file of a task as { rel }, or { rel, why } when it is left out. */
function* walk(rel) {
  let list;
  try { list = fs.readdirSync(path.join(ROOT, rel), { withFileTypes: true }); } catch (e) { yield { rel, why: e.message, failed: true }; return; }
  for (const e of list) {
    const r = rel + '/' + e.name;
    if (e.name.includes('\ufffd')) yield { rel: r, why: 'its name cannot be read', failed: true };
    else if (e.isSymbolicLink()) yield { rel: r, why: 'it is a link' };
    else if (e.isDirectory() && REBUILT.test(e.name)) yield { rel: r, why: 'packages, caches and Git folders are left out' };
    else if (KEY_NAME.test(e.name) && !(e.isDirectory() && /^(auth|tokens?|cookies?)$/i.test(e.name))) yield { rel: r, why: 'its name looks like a key or login' };
    else if (e.isDirectory()) yield* walk(r);
    else if (e.isFile()) yield { rel: r };
    else yield { rel: r, why: 'it is not a regular file' };
  }
}

/* ---------- copying ---------- */
function copyOne(rel, old, everyByte) {
  const abs = path.join(ROOT, rel);
  const before = lstat(abs);
  if (!before) return null;
  const unchanged = hasCopy(old) && old.stamp === stamp(before);
  if (unchanged && !everyByte) return null;
  if (hasCopy(old) && same(abs, old.copy)) {
    if (!unchanged) record({ file: rel, copy: old.copy, sha256: old.sha256, size: old.size, stamp: stamp(before) });
    return null;
  }
  const why = keyReason(abs, path.basename(rel));
  if (why) return { why };
  const to = path.join(COPIES, rel.split('/')[0], RUN, ...rel.split('/').slice(1));
  const sha256 = copy(abs, to);
  try {
    // The copy is what gets kept, so it is the copy that is read again, for its bytes and for keys.
    const late = keyReason(to, path.basename(rel));
    if (late) { fs.rmSync(to); return { why: late }; }
    const after = lstat(abs);
    if (!same(abs, to) || !after || stamp(after) !== stamp(before)) throw new Error('it changed while it was being copied; run this again');
  } catch (e) { fs.rmSync(to, { force: true }); throw e; }
  record({ file: rel, copy: to, sha256, size: String(before.size), stamp: stamp(before) });
  return { copied: true };
}
const RUN = now().replace(/[-:]/g, '').slice(0, 15) + '-' + rand();

function saveMethod(name) {
  const p = path.join(ROOT, name, 'METHOD.md');
  if (!lstat(p)?.isFile()) return;
  const text = fs.readFileSync(p);
  if (keyInBytes(text)) return;
  const tmp = path.join(METHODS, '.' + rand());
  fs.writeFileSync(tmp, text, { mode: 0o600 });
  fs.renameSync(tmp, path.join(METHODS, name + '.md'));
}
function backup(names, everyByte = false) {
  const { files } = load();
  const mark = path.join(COPIES, '.task-keeper-copies');
  if (!lstat(mark)) {
    if ([...files.values()].some((r) => r.copy.startsWith(COPIES + path.sep))) {
      throw new Error('Earlier copies are missing from ' + COPIES + '. Is its disk connected? Nothing was copied. To start again without them, create the empty file ' + mark);
    }
    fs.writeFileSync(mark, '');
  }
  let copied = 0;
  let problems = 0;
  let left = 0;
  for (const name of names.length ? names : taskFolders()) {
    folderOf(name);
    saveMethod(name);
    for (const f of walk(name)) {
      let r = f.why ? f : null;
      if (!r) { try { r = copyOne(f.rel, files.get(f.rel), everyByte); } catch (e) { r = { why: e.message, failed: true }; } }
      if (r?.copied) copied += 1;
      if (!r?.why) continue;
      if (r.failed) problems += 1; else left += 1;
      console.log((r.failed ? 'PROBLEM, no copy: ' : 'Left out, no copy: ') + JSON.stringify(f.rel) + ': ' + r.why);
    }
  }
  console.log('Copied and checked ' + copied + ' new file(s) to ' + COPIES + '. Left out: ' + left + '. Problems: ' + problems + '.');
  return problems;
}

/* ---------- commands ---------- */
function start(name, asked) {
  if (!taskName(name) || !asked) throw new Error('Use: start <name> "<what was asked>"');
  if (keyInText(asked)) throw new Error('That request looks like it holds a key or password. Say it without.');
  const dir = path.join(ROOT, name);
  const old = load().tasks.get(name);
  if (old?.finished || (lstat(path.join(METHODS, name + '.md')) && !lstat(dir))) {
    throw new Error('There is already a task ' + name + '. Read ' + path.join(METHODS, name + '.md') + ', then choose another name.');
  }
  fs.mkdirSync(dir, { recursive: true });
  folderOf(name);
  const text = ['# ' + name, '', 'Asked: ' + asked, 'Started: ' + now(), '', ...Object.entries(HEADINGS).flatMap(([h, hint]) => ['## ' + h, TODO + ': ' + hint, ''])].join('\n');
  try { fs.writeFileSync(path.join(dir, 'METHOD.md'), text, { flag: 'wx' }); } catch (e) { if (e.code !== 'EEXIST') throw e; }
  if (!old) record({ task: name, asked, started: now() });
  console.log(dir);
}

function finish(name) {
  const p = path.join(folderOf(name), 'METHOD.md');
  if (!lstat(p)?.isFile()) throw new Error('No METHOD.md in ' + path.dirname(p));
  const bytes = fs.readFileSync(p);
  const text = bytes.toString('utf8');
  if (keyInBytes(bytes)) throw new Error('METHOD.md looks like it holds a key or password. Take it out: ' + p);
  const parts = new Map(text.split(/^## /m).slice(1).map((s) => [s.split('\n')[0].trim(), s.split('\n').slice(1).join('\n').trim()]));
  const open = Object.keys(HEADINGS).filter((h) => !parts.get(h) || parts.get(h).includes(TODO));
  if (open.length) throw new Error('METHOD.md is not finished. Still to write: ' + open.join('; ') + '. ' + p);
  if (backup([name], true)) throw new Error('Not finished: some files have no copy, see above.');
  record({ task: name, finished: now() });
  console.log('Finished: ' + name + '. Its method is kept in ' + path.join(METHODS, name + '.md'));
}

function find(words) {
  const { tasks } = load();
  const names = new Set([...tasks.keys(), ...fs.readdirSync(METHODS).filter((f) => f.endsWith('.md') && !f.startsWith('.')).map((f) => f.slice(0, -3))]);
  const want = words.flatMap((w) => w.toLowerCase().split(/\s+/)).filter(Boolean);
  const found = [];
  for (const name of names) {
    const file = [path.join(METHODS, name + '.md'), path.join(ROOT, name, 'METHOD.md')].find((p) => lstat(p)?.isFile());
    const text = (name + ' ' + (tasks.get(name)?.asked || '') + ' ' + (file ? fs.readFileSync(file, 'utf8') : '')).toLowerCase();
    const hits = want.filter((w) => text.includes(w)).length;
    if (hits * 2 >= want.length) found.push({ hits, line: [name, tasks.get(name)?.asked || '', file || 'no method written'].join(' | ') });
  }
  found.sort((a, b) => b.hits - a.hits);
  console.log(found.length ? found.slice(0, 20).map((f) => f.line).join('\n') : 'No earlier task found.');
}

function status() {
  const { files, tasks, damaged } = load();
  const out = {
    work: ROOT,
    copies: COPIES,
    copies_on_same_disk: oneDisk(),
    deletion: deletionOn() ? 'on' : 'off',
    ...(damaged && { damaged_records: damaged }),
    tasks: taskFolders().map((name) => {
      const t = { name, finished: tasks.get(name)?.finished || null, files_with_copy: 0, bytes: 0, last_change: '', no_copy: [] };
      let last = 0n;
      for (const f of walk(name)) {
        const st = f.why ? null : lstat(path.join(ROOT, f.rel));
        const r = files.get(f.rel);
        if (st) { t.bytes += Number(st.size); if (st.mtimeMs > last) last = st.mtimeMs; }
        if (st && hasCopy(r) && r.stamp === stamp(st)) { t.files_with_copy += 1; continue; }
        let why = f.why;
        try { why ||= keyReason(path.join(ROOT, f.rel), path.basename(f.rel)) || 'not copied yet, or changed since'; } catch (e) { why = e.message; }
        t.no_copy.push(f.rel + ': ' + why);
      }
      t.last_change = last ? new Date(Number(last)).toISOString() : null;
      return t;
    }),
    outside_a_task: fs.readdirSync(ROOT).filter((n) => !(taskName(n) && isFolder(path.join(ROOT, n)))),
  };
  console.log(JSON.stringify(out, null, 1));
}

function restore(name, flag, to) {
  if (!taskName(name) || (flag !== undefined && (flag !== '--to' || !to))) throw new Error('Use: restore <name> [--to <folder>]');
  const rows = [...load().files.values()].filter((r) => r.file.startsWith(name + '/'));
  if (!rows.length) throw new Error('No copy of ' + name + ' is recorded. Look in ' + path.join(COPIES, name));
  const base = to ? path.resolve(to) : ROOT;
  let done = 0;
  let problems = 0;
  for (const r of rows) {
    const out = path.join(base, r.file);
    const tmp = path.join(path.dirname(out), '.task-keeper-' + rand());
    try {
      if (path.normalize(r.file) !== r.file.split('/').join(path.sep)) throw new Error('its recorded name is not safe');
      const there = lstat(out);
      if (there?.isFile() && same(out, r.copy)) { done += 1; continue; }
      if (there) throw new Error('a different file is already there and was left alone; the copy is ' + r.copy);
      if (copy(r.copy, tmp) !== r.sha256) throw new Error('its copy is damaged: ' + r.copy);
      if (!moveTo(tmp, out)) throw new Error('a file appeared there and was left alone; the copy is ' + r.copy);
      done += 1;
    } catch (e) {
      problems += 1;
      console.log('NOT restored: ' + JSON.stringify(r.file) + ': ' + e.message);
    } finally { fs.rmSync(tmp, { force: true }); }
  }
  console.log('Restored ' + done + ' of ' + rows.length + ' file(s) to ' + path.join(base, name));
  return problems;
}

function allowDelete(word) {
  if (word === 'on') {
    fs.writeFileSync(SWITCH, ROOT, { mode: 0o600 });
    console.log('Deletion is on for ' + ROOT + '. prune deletes files of finished tasks that have a checked copy in ' + COPIES + '.'
      + (oneDisk() ? ' Both are on one disk: that helps against a wrong delete, not against losing the disk.' : ''));
  } else if (word === 'off') {
    fs.rmSync(SWITCH, { force: true });
    console.log('Deletion is off.');
  } else throw new Error('Use: allow-delete on|off');
}

/** Delete one file, or return why it stays. */
function remove(rel, r) {
  if (!hasCopy(r)) return 'no copy';
  if (holds(ROOT, r.copy)) return 'its copy is inside the work folder';
  const abs = path.join(ROOT, rel);
  const open = 'a program still has it open';
  const differs = 'it is not the same as its copy; run finish again';
  if (inUse(abs)) return open;
  if (!same(abs, r.copy)) return differs;
  // Now out of the way first: whatever another program saves under this name from now on is a different file.
  const moved = path.join(ROOT, MOVING, rand(), rel);
  fs.mkdirSync(path.dirname(moved), { recursive: true, mode: 0o700 });
  fs.renameSync(abs, moved);
  let why;
  try {
    const before = lstat(moved);
    if (!before?.isFile()) why = 'it is not a regular file';
    else if (inUse(moved)) why = open;
    else if (!same(moved, r.copy)) why = differs;
    else if (stamp(lstat(moved)) !== stamp(before)) why = 'it changed just now';
    else if (!deletionOn()) why = 'deletion was switched off';
    else { fs.unlinkSync(moved); return ''; }
  } catch (e) { why = e.message; }
  try {
    if (lstat(moved) && !moveTo(moved, abs)) why += '; a new file took its name, so it is now ' + moved;
  } catch (e) { why += '; it could not be moved back (' + e.message + '), so it is now ' + moved; }
  return why;
}
function prune(names) {
  if (!names.length) throw new Error('Use: prune <name> ...');
  if (!deletionOn()) throw new Error('Deletion is off for ' + ROOT + '. Nothing was deleted. Only the person decides to turn it on: allow-delete on');
  const { files, tasks } = load();
  for (const name of names) {
    const dir = folderOf(name);
    if (!tasks.get(name)?.finished) { console.log('Kept ' + name + ': the task is not finished.'); continue; }
    let gone = 0;
    let kept = 0;
    const list = [...walk(name)];
    const method = list.findIndex((f) => f.rel === name + '/METHOD.md');
    if (method >= 0) list.push(...list.splice(method, 1));
    for (const f of list) {
      let why = f.why;
      if (kept && f.rel === name + '/METHOD.md') why = 'it goes last, with the rest';
      if (!why) { try { why = remove(f.rel, files.get(f.rel)); } catch (e) { why = e.message; } }
      if (!why) { gone += 1; continue; }
      kept += 1;
      console.log('Kept ' + JSON.stringify(f.rel) + ': ' + why);
    }
    dropEmptyFolders(dir);
    console.log(name + ': deleted ' + gone + ', kept ' + kept + '. Copies are in ' + path.join(COPIES, name));
  }
  dropEmptyFolders(path.join(ROOT, MOVING));
}

const [cmd, ...a] = process.argv.slice(2);
const commands = {
  start: () => start(a[0], a.slice(1).join(' ')),
  finish: () => finish(a[0]),
  backup: () => backup(a),
  find: () => find(a),
  status,
  restore: () => restore(...a),
  'allow-delete': () => allowDelete(a[0]),
  prune: () => prune(a),
};
try {
  if (!Object.hasOwn(commands, cmd ?? '')) throw new Error('Use: ' + Object.keys(commands).join(' | '));
  prepare();
  if (commands[cmd]()) process.exitCode = 1;
} catch (e) {
  console.error(String(e.message || e));
  process.exitCode = 1;
}
