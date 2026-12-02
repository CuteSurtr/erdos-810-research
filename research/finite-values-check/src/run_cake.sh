#!/bin/bash
# run_cake.sh CNFDIR CONTROLDIR OUT.tsv : cake_lpr on every formula and on every negative control. One job at a time.
# A formula counts as CERTIFIED only if the output contains exactly one line equal to "s VERIFIED UNSAT". The exit code is recorded only.
set -u
D=$1; C=$2; OUT=$3; T=${TOOLS:?}
LOG=${OUT%.tsv}.out; : > "$OUT"; : > "$LOG"
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
run() { # kind name cnf proof
  o=$("$T/cake_lpr" --CML_HEAP_SIZE=${HEAP:-3000} --CML_STACK_SIZE=${STACK:-600} "$3" "$4" 2>&1); rc=$?
  v=$(printf '%s\n' "$o" | grep -cx 's VERIFIED UNSAT')
  printf '%s\t%s\t%s\t%s\tverified_lines=%s\texit=%s\n' "$1" "$2" "$(sha "$3")" "$(sha "$4")" "$v" "$rc" >> "$OUT"
  printf '### %s %s\n%s\n' "$1" "$2" "$o" >> "$LOG"
}
for c in "$D"/enc*_n*_e*_k*.cnf; do b=${c%.cnf}; [ -s "$b.trim.lrat" ] && run accept "$(basename "$b")" "$c" "$b.trim.lrat"; done
for c in "$D"/enc*_n*_e*_k*.cnf; do b=$(basename "${c%.cnf}"); [ -s "$C/${b}_cut.lrat" ] || continue
  for k in cut hint flip; do run reject "${b}_$k" "$c" "$C/${b}_$k.lrat"; done
  run reject "${b}_weak" "$C/${b}_weak.cnf" "${c%.cnf}.trim.lrat"
done
# a proof for one formula offered for another one
[ -s "$D/enc1_n9_e24_k9.trim.lrat" ] && run reject cross_enc1_proof_for_enc2_n9_e24 "$D/enc2_n9_e24_k9.cnf" "$D/enc1_n9_e24_k9.trim.lrat"
[ -s "$D/enc1_n9_e24_k9.trim.lrat" ] && run reject cross_n9_e24_proof_for_n9_e25 "$D/enc1_n9_e25_k10.cnf" "$D/enc1_n9_e24_k9.trim.lrat"
echo DONE >> "$OUT"
