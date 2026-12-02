// extract_b.js CYCLIC_CATALOG CYCLIC_ROOT EDGE_CATALOG OUT_CYCLIC OUT_EDGES
// Second extraction, written separately from extract_a.py (JavaScript). It walks every value of every document, collects each integer table it
// meets together with its path inside the document, and only then selects the tables that the catalogs name. Same output format.
'use strict';
const fs = require('fs'), path = require('path'), crypto = require('crypto');
const [cc, root, ce, oc, oe] = process.argv.slice(2);
const sha = b => crypto.createHash('sha256').update(b).digest('hex');
const die = m => { console.error(m); process.exit(1); };
function read(p, want) { const raw = fs.readFileSync(p); if (sha(raw) !== want) die('hash differs: ' + p); return JSON.parse(raw.toString('utf8')); }
function tables(v, at, out) {                     // every nonempty array of equally long integer rows of length 2 or 3, with its path
  if (Array.isArray(v)) {
    if (v.length && Array.isArray(v[0]) && (v[0].length === 2 || v[0].length === 3) &&
        v.every(r => Array.isArray(r) && r.length === v[0].length && r.every(Number.isSafeInteger))) { out.push({ at: at.slice(), w: v[0].length, rows: v }); return out; }
    v.forEach((x, i) => { if (x && typeof x === 'object') tables(x, at.concat(i), out); });
  } else if (v && typeof v === 'object') for (const q of Object.keys(v)) if (v[q] && typeof v[q] === 'object') tables(v[q], at.concat(q), out);
  return out;
}
function le32(list) { const b = Buffer.alloc(4 * list.length); list.forEach((x, i) => b.writeInt32LE(x, 4 * i)); return b; }
const head = (n, flag) => Buffer.concat([le32([n]), Buffer.from([flag])]);
const cmpRow = (a, b) => { for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] - b[i]; return 0; };

const C = JSON.parse(fs.readFileSync(cc, 'utf8')), cyc = new Map(); let places = 0;
for (const s of C.sources) {
  const doc = read(path.join(root, s.path), s.sha256), base = path.basename(s.path); let cnt = 0;
  for (const t of tables(doc, [], [])) {
    if (t.w !== 2) continue;
    const a = t.at, last = String(a[a.length - 1]); let n = null;
    if (a.length === 1 && /^[0-9]+$/.test(last)) n = parseInt(last, 10);
    else if (a.length === 2 && a[0] === 'normal_forms') n = doc.n;
    else if (a.length === 2 && /^[0-9]+$/.test(last) && (base === 'certs.json' || base === 'solutions.json')) n = parseInt(last, 10);
    if (n === null) continue;
    cnt++; places++;
    const rows = t.rows.map(r => r.slice()).sort(cmpRow);
    const key = sha(Buffer.concat([head(n, 1), le32([].concat(...rows))]));
    const line = key + ' ' + n + ' ' + rows.map(r => r.join(' ')).join(' ');
    if (cyc.has(key) && cyc.get(key) !== line) die('clash'); cyc.set(key, line);
  }
  if (cnt !== s.orbit_locations) die(s.path + ': ' + cnt + ' tables, catalog ' + s.orbit_locations);
}
fs.writeFileSync(oc, [...cyc.keys()].sort().map(q => cyc.get(q)).join('\n') + '\n');
console.log(`cyclic: files ${C.sources.length}, places ${places}, distinct ${cyc.size}`);

const E = JSON.parse(fs.readFileSync(ce, 'utf8')), ed = new Map(); let entries = 0;
for (const s of E.sources) {
  const doc = read(s.path, s.sha256); const named = new Map();
  for (const t of tables(doc, [], [])) if (t.w === 3) named.set(t.at.join('/'), t.rows);
  for (const [label, want] of Object.entries(s.entries)) {
    entries++; let rows, n;
    if (label === 'sol') {                        // list of (a-1) p + x : the edge x -- p + (a x + beta(a) mod p), colour a-1
      const p = doc.p; n = 2 * p;
      const pw = (b, e) => { let r = 1n, x = BigInt(b) % BigInt(p); for (let i = 0; i < e; i++) r = r * x % BigInt(p); return Number(r); };
      const beta = { a2: a => pw(a, 2), a3: a => pw(a, 3), inv: a => pw(a, p - 2), zero: a => 0 };
      rows = doc.sol.map(v => { const x = v % p, c = (v - x) / p, a = c + 1, f = Array.isArray(doc.beta) ? doc.beta[c] : beta[doc.beta](a); return [x, p + ((a * x + f) % p + p) % p, c]; });
    } else { rows = named.get(label); n = /^[a-z]+$/.test(label) ? doc.n : Number(label.split('/').pop()); }
    if (!rows || !Number.isInteger(n)) die('missing ' + s.path + ' ' + label);
    let k = n;
    if (s.role === 'extension') k = n + 1; else if (!s.role.startsWith('primary:') && doc.n === n && Number.isInteger(doc.k) && doc.k > n) k = doc.k;
    const t = rows.map(([u, v, c]) => (u < v ? [u, v, c] : [v, u, c])).sort(cmpRow);
    const parts = [head(n, 0), le32([].concat(...t))]; if (k !== n) parts.push(le32([k]));
    const key = sha(Buffer.concat(parts)); if (key !== want) die('key differs ' + s.path + ' ' + label);
    const line = key + ' ' + n + ' ' + k + ' ' + t.map(r => r.join(' ')).join(' ');
    if (ed.has(key) && ed.get(key) !== line) die('clash'); ed.set(key, line);
  }
}
fs.writeFileSync(oe, [...ed.keys()].sort().map(q => ed.get(q)).join('\n') + '\n');
console.log(`edge lists: files ${E.sources.length}, named entries ${entries}, distinct ${ed.size}`);
