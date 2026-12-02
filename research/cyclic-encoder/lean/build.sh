#!/bin/sh
# usage: LEAN=/path/to/lean sh build.sh
# Compiles the part without Mathlib one file after the other (Lean 4.24.0, at most 3 GB) and links the two programs.
# On macOS the linker may need SDKROOT to be set.  Equivalent: lake build
set -e
: "${LEAN:=lean}"
export LEAN_PATH=.
for m in $(sed -n 's/^import CycEnc[.]//p' CycEnc.lean); do
  echo "--- $m"
  "$LEAN" -j1 -s 65536 -DElab.async=false -o CycEnc/$m.olean -i CycEnc/$m.ilean -c CycEnc/$m.c CycEnc/$m.lean
done
"$LEAN" -j1 -o CycEnc.olean -i CycEnc.ilean CycEnc.lean
"$LEAN" -j1 -c Main.c Main.lean
"$LEAN" -j1 -c Leaves.c Leaves.lean
LEANC="$(dirname "$LEAN")/leanc"
C="CycEnc/Generator.c CycEnc/Dimacs.c CycEnc/Sound.c CycEnc/Model.c CycEnc/Count.c CycEnc/Text.c"
"$LEANC" -O2 -o cycenc_lean Main.c $C
"$LEANC" -O2 -o leaves_lean Leaves.c $C CycEnc/Cubes.c CycEnc/Trees.c CycEnc/TreesSmall.c CycEnc/Tree48.c CycEnc/Tree52.c
echo "built"
