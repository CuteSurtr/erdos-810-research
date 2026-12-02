// lean_b.js LEANDIR OUT : second decoder of the witnesses stored in the Lean modules, written separately from lean_a.py (JavaScript, BigInt).
// It works on the token stream: every top-level definition whose body starts with "#[" or "[" becomes a nested list of BigInt, and every theorem
// statement "M ≤ maxRainbowC4Edges n" is followed by the arguments after "apply" or "certify_orbits". Same output format as lean_a.py.
'use strict';
const fs = require('fs'), path = require('path');
const [dir, out] = process.argv.slice(2); const recs = [];
function list(d) { return fs.readdirSync(d, { withFileTypes: true }).flatMap(e => e.isDirectory() ? list(path.join(d, e.name)) : e.name.endsWith('.lean') ? [path.join(d, e.name)] : []); }
function strip(s) { return s.replace(/\/-[\s\S]*?-\//g, ' ').replace(/--[^\n]*/g, ' '); }
function nested(tok, i) {                           // tok[i] is '[' or '(' ; returns [value, next]
  const close = tok[i] === '[' ? ']' : ')', v = []; i++;
  while (tok[i] !== close) {
    if (tok[i] === '[' || tok[i] === '(') { const [x, j] = nested(tok, i); v.push(x); i = j; }
    else if (/^[0-9]+$/.test(tok[i])) { v.push(BigInt(tok[i])); i++; }
    else if (tok[i] === ',') i++; else throw new Error('unexpected token ' + tok[i]);
  }
  return [v, i + 1];
}
for (const f of list(dir)) {
  const tok = strip(fs.readFileSync(f, 'utf8')).match(/[A-Za-z_][\w.']*|[0-9]+|#\[|:=|≤|[\[\](),:]|\S/g);
  const mod = path.relative(dir, f).replace(/\.lean$/, '').split(path.sep).join('.'); const defs = new Map();
  for (let i = 0; i < tok.length; i++) {
    if (tok[i] === 'def') {
      const name = tok[i + 1]; let j = i; while (tok[j] !== ':=') j++;
      if (tok[j + 1] === '#[' || tok[j + 1] === '[') {
        const save = tok[j + 1]; tok[j + 1] = '[';
        try { defs.set(name, nested(tok, j + 1)[0]); } catch (e) { /* not a literal list */ }
        tok[j + 1] = save;
        const m = /^cert([0-9]+)$/.exec(name);
        if (m && defs.has(name)) { const n = Number(m[1]); recs.push([`${mod}.${name}`, n, defs.get(name).map(([[a, b], c]) => [Number(a), Number(b), Number(c)])]); }
      }
    }
    if (tok[i] === 'theorem') {
      let j = i; while (tok[j] !== ':=' && j < i + 40) j++;
      const p = tok.slice(i, j).indexOf('≤'); if (p < 0) continue;
      if (!/maxRainbowC4Edges$/.test(tok[i + p + 1]) || !/^[0-9]+$/.test(tok[i + p - 1]) || !/^[0-9]+$/.test(tok[i + p + 2])) continue;
      const n = Number(tok[i + p + 2]), name = `${mod}.${tok[i + 1]}`; let k = j + 1; if (tok[k] !== 'by') continue; k++;
      const E = [];
      if (tok[k] === 'apply') {
        const rows = defs.get(tok[k + 2]); let q = k + 2; while (!/^[0-9]+$/.test(tok[q])) q++;
        const w = BigInt(tok[q]), base = 1n << w;
        rows.forEach((r, a) => { let b = 0; while (r > 0n) { const x = r % base; r /= base; if (x > 0n) { if (b <= a || b >= n) throw new Error(name + ' stray entry'); E.push([a, b, Number((x - 1n) % BigInt(n))]); } b++; } });
      } else if (tok[k] === 'certify_orbits') {
        let q = k; while (tok[q] !== '[') q++; const orb = nested(tok, q)[0];
        for (let i0 = 0; i0 < n; i0++) for (const [d, g] of orb) { const y = (i0 + Number(d)) % n; E.push([Math.min(i0, y), Math.max(i0, y), (i0 + Number(g)) % n]); }
      } else continue;
      recs.push([name, n, E]);
    }
  }
}
recs.sort((a, b) => (a[0] < b[0] ? -1 : 1));
fs.writeFileSync(out, recs.map(([name, n, E]) => { E.sort((x, y) => x[0] - y[0] || x[1] - y[1] || x[2] - y[2]); return `${name} ${n} ${n} ` + E.map(e => e.join(' ')).join(' '); }).join('\n') + '\n');
console.log('witnesses', recs.length);
