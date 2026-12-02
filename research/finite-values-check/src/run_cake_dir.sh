#!/bin/bash
# run_cake_dir.sh DIR OUT.tsv : cake_lpr on every DIR/*.cnf that has DIR/*.trim.lrat. Negative controls for each: the proof without its last clause, and for
# the formulas of xgraphs.py (names x..) the unchanged proof with a weakened formula (satisfiable by CaDiCaL). Exactly one line "s VERIFIED UNSAT" counts.
set -u
H=$(cd "$(dirname "$0")" && pwd); D=$1; OUT=$2; T=${TOOLS:?}; : > "$OUT"; sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
run() { o=$("$T/cake_lpr" --CML_HEAP_SIZE=${HEAP:-3000} --CML_STACK_SIZE=${STACK:-600} "$3" "$4" 2>&1); rc=$?
  printf '%s\t%s\t%s\t%s\tverified_lines=%s\texit=%s\n' "$1" "$2" "$(sha "$3")" "$(sha "$4")" "$(printf '%s\n' "$o" | grep -cx 's VERIFIED UNSAT')" $rc >> "$OUT"; }
for c in "$D"/*.cnf; do b=${c%.cnf}; [ -s "$b.trim.lrat" ] || continue; nm=$(basename "$b")
  run accept "$nm" "$c" "$b.trim.lrat"
  python3 -B -I -c "
import sys
L=open(sys.argv[1]).read().split('\n')
while L and not L[-1]: L.pop()
i=max(i for i,l in enumerate(L) if l.split()[1:2]==['0']); del L[i]; open(sys.argv[2],'w').write('\n'.join(L)+'\n')" "$b.trim.lrat" "$b.cut.lrat"
  run reject "${nm}_cut" "$c" "$b.cut.lrat"
  case $nm in x*) k=${nm##*_k}; mkdir -p "$D/weak"; python3 -B -I "$H/weaken_x.py" "$c" "$D/weak/$nm.weak" "$k"; "$T/cadical" -q "$D/weak/$nm.weak" > /dev/null 2>&1; echo "$nm weakened: cadical exit $? (10 = satisfiable)"; run reject "${nm}_weak" "$D/weak/$nm.weak" "$b.trim.lrat";; esac
done
echo DONE >> "$OUT"
