"""Audit every module of the package, also those that the last `lake build` did not produce.

Usage: python3 complete_audit.py PACKAGE OLD WORK OUT [--from-old MODULE ...]

PACKAGE    the package folder (sources, .lake/build of the last build, .lake/packages); read only
OLD        a package folder with an earlier build; read only
WORK       folder for the compiled files of this run
OUT        output folder: coverage.tsv, modules.txt, missing.txt, objects.tsv, theorems.tsv,
           summary.tsv, native.tsv, run.log
--from-old modules that are too large to compile here: their compiled files are taken from OLD,
           provided that the module and everything that it imports have the same sources there

The origin of each compiled file is written to coverage.tsv:
  build      made by the last `lake build` in PACKAGE; the Lake traces of these files are compared
             with the current sources (Objects.lean, objects.tsv)
  here       compiled by this program from the source in PACKAGE
  old        taken from OLD, the module and all first-party modules below it have equal sources

Folders with a hyphen in their name hold programs and not modules; they are left out. The exit
code is 3 if a module has no compiled file, if a compiled file of PACKAGE does not belong to the
current sources, or if it has no source file. The counts are numbers of theorem entries
(see Audit.lean).
"""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import sys

package, old, work, out = (Path(a).resolve() for a in sys.argv[1:5])
from_old = set(sys.argv[6:]) if len(sys.argv) > 5 and sys.argv[5] == '--from-old' else set()
here = Path(__file__).resolve().parent
work.mkdir(parents=True, exist_ok=True)
out.mkdir(parents=True, exist_ok=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rel(module):
    return Path(*module.split('.'))


def source(root, module):
    for base in (root, root.parent / 'local-progress'):
        p = base / rel(module).with_suffix('.lean')
        if p.is_file():
            return p
    return None


def imports(path):
    found = []
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            found += line.split('--', 1)[0].split()[1:]
        elif line.strip() and not line.startswith(('--', '/-')):
            break
    return found


modules = []
for p in sorted(package.rglob('*.lean')):
    parts = p.relative_to(package).parts
    if parts[0] != '.lake' and not any('-' in d for d in parts[:-1]):
        modules.append('.'.join(p.relative_to(package).with_suffix('').parts))
modules.append('BruteForce')
order, seen = [], set()


def visit(m):
    if m in seen:
        return
    seen.add(m)
    p = source(package, m)
    if p is None:
        return
    for k in imports(p):
        visit(k)
    order.append(m)


for m in modules:
    visit(m)

same = {}


def same_sources(m):
    if m not in same:
        a, b = source(package, m), source(old, m)
        same[m] = bool(a and b and digest(a) == digest(b) and
                       all(same_sources(k) for k in imports(a) if source(package, k)))
    return same[m]


prefix = subprocess.run(['lean', '--print-prefix'], cwd=package, text=True, capture_output=True, check=True).stdout.strip()
lean = os.path.join(prefix, 'bin', 'lean')
built = package / '.lake' / 'build' / 'lib' / 'lean'
paths = [str(work.resolve()), str(built)] + [str(p) for p in sorted((package / '.lake' / 'packages').glob('*/.lake/build/lib/lean'))]
env = dict(os.environ, LEAN_PATH=':'.join(paths), LEAN_NUM_THREADS='1')
rows, missing = [], []
for m in order:
    p = source(package, m)
    target = work / rel(m).with_suffix('.olean')
    if (built / rel(m).with_suffix('.olean')).is_file():
        if target.is_file():
            raise SystemExit(f'WORK has another compiled file of {m}; use a new folder')
        origin = 'build'
    elif m in from_old:
        assert same_sources(m), f'{m}: sources differ'
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(old / '.lake' / 'build' / 'lib' / 'lean' / rel(m).with_suffix('.olean'), target)
        origin = 'old'
    else:
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file():
            run = subprocess.run(['nice', '-n', '5', lean, '-j1', '-s', '65536', '-o',
                                  str(target.resolve()), str(p.resolve())], env=env, cwd=p.parent, text=True, capture_output=True)
            if run.returncode:
                print(m, run.stdout[:2000], run.stderr[:2000])
                missing.append(m)
                continue
            print('compiled', m, '(with warnings)' if 'warning' in run.stdout else '', flush=True)
        origin = 'here'
    rows.append((m, os.path.relpath(p, package), digest(p), origin))
(out / 'coverage.tsv').write_text('module\tsource\tsource_sha256\torigin\n' + ''.join('\t'.join(r) + '\n' for r in sorted(rows)))
(out / 'modules.txt').write_text(''.join(r[0] + '\n' for r in sorted(rows)))
(out / 'missing.txt').write_text(''.join(m + '\n' for m in missing))
listing = work / 'objects.in'
listing.write_text(''.join(f'{m}\t{s}\n' for m, s, _, o in sorted(rows) if o == 'build'))
subprocess.run([lean, '--run', str(here / 'Objects.lean'), str(package), str(listing),
                str(out / 'objects.tsv')], check=True)
states = dict(line.split('\t') for line in (out / 'objects.tsv').read_text().splitlines()[1:])
stale = [m for m in states if states[m] != 'current']
known = {r[0] for r in rows}
sourceless = sorted(m for m in ('.'.join(p.relative_to(built).with_suffix('').parts) for p in built.rglob('*.olean'))
                    if m not in known)
run = subprocess.run([lean, '--run', str(here / 'Audit.lean'), '--check', '25', str(out / 'modules.txt'),
                      str(out / 'theorems.tsv'), str(out / 'summary.tsv')], env=env, text=True, capture_output=True)
log = run.stdout + run.stderr
if run.returncode:
    print(log)
    sys.exit(1)
counts = {k: sum(r[3] == k for r in rows) for k in ('build', 'here', 'old')}
log += f'compiled files: {counts["build"]} from the last build, {counts["here"]} compiled here, {counts["old"]} from the earlier build (equal sources)\n'
log += f'modules without a compiled file: {len(missing)}\n'
log += f'compiled files of the last build that do not belong to the current sources: {len(stale)}\n'
log += ''.join(f'  {m}: {states[m]}\n' for m in stale)
log += f'compiled files of the last build without a source file: {len(sourceless)}\n'
log += ''.join(f'  {m}\n' for m in sourceless)
log += f'the audit is {"incomplete" if missing or stale or sourceless else "complete"}\n'
(out / 'run.log').write_text(log)
native = [l.split('\t') for l in (out / 'theorems.tsv').read_text().splitlines()[1:]]
(out / 'native.tsv').write_text('module\tname\torigin\n' + ''.join(
    f'{r[1]}\t{r[0]}\t{r[4]}\n' for r in sorted(native, key=lambda r: (r[1], r[0])) if r[3] == 'native'))
print(log)
sys.exit(3 if missing or stale or sourceless else 0)
