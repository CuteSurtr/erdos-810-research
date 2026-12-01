#!/bin/sh
# Negative controls for the kernel replay: damaged certificates must not compile.
#
#   sh run_damaged.sh PACKAGE CONTROLS DATA OUT [CORE...]
#
# PACKAGE   a package folder in which HallKernel has been built
# CONTROLS  the output folder of certify_cores.sh (controls-sixteen, controls-eighteen)
# DATA      folder with sixteen/core.cnf, sixteen/core.lrat, eighteen/core.cnf, eighteen/core.lrat
# OUT       output folder: damaged.tsv and one log per control
# CORE      sixteen and/or eighteen (default: both)
#
# Each damaged pair is loaded with the same command as the real proof (load_lrat). The line of
# a control is REJECTED only if lean fails, the theorem `unsat` was not declared, and the log
# has an error; the first error line is recorded. The undamaged pair is not repeated here.
set -eu
PKG=$(cd "$1" && pwd); CTL=$(cd "$2" && pwd); DATA=$(cd "$3" && pwd); mkdir -p "$4"; OUT=$(cd "$4" && pwd)
shift 4
[ $# -gt 0 ] || set -- sixteen eighteen
LEAN_PATH="$PKG/.lake/build/lib/lean"
for p in "$PKG"/.lake/packages/*/; do
  if [ -d "$p.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$p.lake/build/lib/lean"; fi
done
export LEAN_PATH
T="$OUT/damaged.tsv"
printf 'control\tverdict\tfirst error\tseconds\n' > "$T"
bad=0
for c in "$@"; do
  case $c in sixteen) N=SixteenCore;; eighteen) N=EighteenCore;; *) echo "unknown core $c"; exit 2;; esac
  while IFS="$(printf '\t')" read -r name cnf lrat note; do
    W="$OUT/work"; rm -rf "$W"; mkdir -p "$W"
    if [ -f "$CTL/controls-$c/$cnf" ]; then cp "$CTL/controls-$c/$cnf" "$W/damaged.cnf"; else cp "$DATA/$c/core.cnf" "$W/damaged.cnf"; fi
    cp "$CTL/controls-$c/$lrat" "$W/damaged.lrat"
    cat > "$W/Damaged.lean" <<LEAN
import HallKernel.$N
namespace Erdos810.HallKernel
load_lrat $N "damaged.cnf" "damaged.lrat" chunk 5000
#check $N.unsat
end Erdos810.HallKernel
LEAN
    s=$(date +%s)
    if (cd "$PKG" && nice -n 5 lean -j1 -s 65536 -DElab.async=false "$W/Damaged.lean") > "$OUT/$c-$name.raw" 2>&1; then r=0; else r=1; fi
    e=$(date +%s)
    sed "s|$W/||g" "$OUT/$c-$name.raw" > "$OUT/$c-$name.log"; rm -f "$OUT/$c-$name.raw"
    first=$(grep -m1 'error' "$OUT/$c-$name.log" | cut -c1-160 || true)
    if [ "$r" = 1 ] && [ -n "$first" ] && grep -qi 'unknown.*unsat' "$OUT/$c-$name.log"; then v=REJECTED; else v=ACCEPTED; bad=1; fi
    printf '%s-%s\t%s\t%s\t%s\n' "$c" "$name" "$v" "$first" "$((e-s))" >> "$T"
    rm -rf "$W"
  done < "$CTL/controls-$c/controls.tsv"
done
cat "$T"
if [ "$bad" = 0 ]; then echo "every damaged certificate was rejected"; else echo "SOME DAMAGED CERTIFICATE WAS ACCEPTED"; exit 1; fi
