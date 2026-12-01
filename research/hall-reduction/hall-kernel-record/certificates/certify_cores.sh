#!/bin/sh
# Certify the two core formulas with cake_lpr and run the negative controls.
#
#   sh certify_cores.sh CAKE_LPR DATA OUT
#
# CAKE_LPR  the cake_lpr binary (SHA-256 is recorded)
# DATA      folder with sixteen/core.cnf, sixteen/core.lrat, eighteen/core.cnf, eighteen/core.lrat
# OUT       output folder: certificates.tsv and the raw outputs
#
# A formula counts as CERTIFIED only if cake_lpr prints exactly the line "s VERIFIED UNSAT".
# A damaged certificate must not produce that line.
set -eu
CAKE=$1; DATA=$2; OUT=$3
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }
T="$OUT/certificates.tsv"
printf 'name\tcnf_sha256\tproof_sha256\tverdict\tcake_lpr_sha256\tnote\n' > "$T"
CH=$(hash "$CAKE")
bad=0
run() { # name cnf proof expected note
  "$CAKE" --CML_HEAP_SIZE=2000 --CML_STACK_SIZE=500 "$2" "$3" > "$OUT/$1.out" 2> "$OUT/$1.err" || true
  if grep -qx 's VERIFIED UNSAT' "$OUT/$1.out"; then v=CERTIFIED; else v=REJECTED; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$(hash "$2")" "$(hash "$3")" "$v" "$CH" "$5" >> "$T"
  if [ "$v" != "$4" ]; then bad=1; echo "UNEXPECTED: $1 is $v, expected $4"; fi
}
for c in sixteen eighteen; do
  run "$c" "$DATA/$c/core.cnf" "$DATA/$c/core.lrat" CERTIFIED "the core formula and its LRAT proof"
  python3 -I "$HERE/make_controls.py" "$DATA/$c/core.cnf" "$DATA/$c/core.lrat" "$OUT/controls-$c"
  while IFS="$(printf '\t')" read -r name cnf lrat note; do
    if [ -f "$OUT/controls-$c/$cnf" ]; then f="$OUT/controls-$c/$cnf"; else f="$DATA/$c/core.cnf"; fi
    run "$c-$name" "$f" "$OUT/controls-$c/$lrat" REJECTED "negative control: $note"
  done < "$OUT/controls-$c/controls.tsv"
done
cat "$T" | cut -f1,4,6
if [ "$bad" = 0 ]; then echo "all verdicts as expected"; else echo "SOME VERDICTS ARE NOT AS EXPECTED"; exit 1; fi
