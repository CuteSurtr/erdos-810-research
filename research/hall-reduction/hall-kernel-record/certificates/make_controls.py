"""Make damaged copies of a core certificate (negative controls).

Usage: python3 make_controls.py CNF LRAT OUTDIR

Writes, next to a list controls.tsv (name, cnf file, lrat file, what was changed):
  no_empty     the last step (the empty clause) is removed
  last_hint    the last hint of the last step is removed
  wrong_hint   in the middle derived clause the first hint is replaced by a live clause that is
               not unit: the first clause of the formula or of the proof that is not deleted
               before this step, is not one of its hints, has no literal that is made true and
               at least two literals that are left when the derived clause is assumed to fail
  lost_literal in the middle derived clause the first literal is removed
  lost_clause  the first original clause among the hints of the first derived clause is replaced
               in the formula by a unit clause on a new variable, so that all clause numbers stay
               the same

The middle derived clause is the first one in the second half of the proof with at least two
literals and two hints.
"""
import sys
from pathlib import Path

cnf, lrat, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
proof = lrat.read_text().split('\n')
while proof and not proof[-1].strip():
    proof.pop()
steps = [i for i, line in enumerate(proof) if line.split()[1] != 'd']


def split(line):
    words = line.split()
    z = words.index('0', 1)
    return words[0], words[1:z], words[z + 1:-1]


def join(ident, lits, hints):
    return ' '.join([ident, *lits, '0', *hints, '0'])


rows = []


def write(name, lines, note, formula=None):
    target = out / f'{name}.lrat'
    target.write_text('\n'.join(lines) + '\n')
    if formula is None:
        rows.append((name, str(cnf.name), target.name, note))
    else:
        (out / f'{name}.cnf').write_text(formula)
        rows.append((name, f'{name}.cnf', target.name, note))


last = steps[-1]
ident, lits, hints = split(proof[last])
assert not lits
write('no_empty', proof[:last] + proof[last + 1:], 'the empty clause step is removed')
write('last_hint', proof[:last] + [join(ident, lits, hints[:-1])] + proof[last + 1:],
      'the last hint of the empty clause step is removed')

middle = next(i for i in steps[len(steps) // 2:] if len(split(proof[i])[1]) >= 2 and len(split(proof[i])[2]) >= 2)
ident, lits, hints = split(proof[middle])
lines = cnf.read_text().split('\n')
live = {}
for line in lines:
    if line and line[0] not in 'pc':
        live[len(live) + 1] = [int(x) for x in line.split()[:-1]]
for line in proof[:middle]:
    words = line.split()
    if words[1] == 'd':
        for x in words[2:-1]:
            live.pop(int(x), None)
    else:
        live[int(words[0])] = [int(x) for x in split(line)[1]]
false = {int(x) for x in lits}
own = {int(x) for x in hints}
wrong = next(k for k in sorted(live) if k not in own and not any(-x in false for x in live[k])
             and sum(x not in false for x in live[k]) >= 2)
write('wrong_hint', proof[:middle] + [join(ident, lits, [str(wrong)] + hints[1:])] + proof[middle + 1:],
      f'first hint of clause {ident} replaced by {wrong}, a live clause that is not unit')
write('lost_literal', proof[:middle] + [join(ident, lits[1:], hints)] + proof[middle + 1:],
      f'literal {lits[0]} removed from clause {ident}')

head = lines[0].split()
variables, clauses = int(head[2]), int(head[3])
first = steps[0]
used = next(int(h) for h in split(proof[first])[2] if int(h) <= clauses)
changed = list(lines)
changed[0] = f'p cnf {variables + 1} {clauses}'
changed[used] = f'{variables + 1} 0'
write('lost_clause', proof, f'clause {used} of the formula replaced by a unit clause on a new variable',
      '\n'.join(changed))
(out / 'controls.tsv').write_text(''.join('\t'.join(r) + '\n' for r in rows))
