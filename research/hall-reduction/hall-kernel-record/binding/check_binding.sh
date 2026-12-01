#!/bin/sh
# Compare the Lean formulas with the two DIMACS files.
#
#   sh check_binding.sh PACKAGE OUT
#
# PACKAGE  a package folder in which HallKernel has been built (with sixteen/ and eighteen/)
# OUT      output folder: binding.tsv, binding.log and the printed formulas
#
# See CheckBinding.lean. All SHA-256 values of a core must be equal.
set -eu
PKG=$(cd "$1" && pwd); mkdir -p "$2"; OUT=$(cd "$2" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN_PATH="$PKG/.lake/build/lib/lean"
for p in "$PKG"/.lake/packages/*/; do
  if [ -d "$p.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$p.lake/build/lib/lean"; fi
done
export LEAN_PATH
BINDING_OUT="$OUT"; export BINDING_OUT
cd "$PKG"
lean "$HERE/CheckBinding.lean" > "$OUT/binding.log" 2>&1 || { cat "$OUT/binding.log"; exit 1; }
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }
printf 'core\tsource\tsha256\n' > "$OUT/binding.tsv"
bad=0
for c in sixteen eighteen; do
  h=$(hash "$PKG/$c/core.cnf")
  printf '%s\tfile core.cnf\t%s\n' "$c" "$h" >> "$OUT/binding.tsv"
  for k in literal parsed kernel; do
    g=$(hash "$OUT/$c.$k")
    printf '%s\t%s\t%s\n' "$c" "$k" "$g" >> "$OUT/binding.tsv"
    [ "$g" = "$h" ] || bad=1
  done
done
cat "$OUT/binding.log" "$OUT/binding.tsv"
if [ "$bad" = 0 ]; then echo "all formulas equal the files"; else echo "A FORMULA DIFFERS FROM ITS FILE"; exit 1; fi
