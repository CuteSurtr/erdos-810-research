#!/bin/sh
# usage: LEAN=/path/to/lean MATHLIB_PATH=dir1:dir2:... sh build.sh
# Compiles the part that uses Mathlib v4.24.0, one file after the other (2 to 3 GB, with BRUTEFORCE_PATH).  MATHLIB_PATH lists
# the build folders (.lake/build/lib/lean) of Mathlib and its dependencies.  Run lean/build.sh first.
# If BRUTEFORCE_PATH is set, it is a folder with a compiled BruteForce.olean, and third-party/BruteForce.lean is not compiled.
# Without it third-party/BruteForce.lean is compiled first.  That needs more than 5.6 GB and was not done here.
set -e
: "${LEAN:=lean}"
if [ -z "$BRUTEFORCE_PATH" ]; then
  LEAN_PATH="$MATHLIB_PATH" "$LEAN" -j1 -s 65536 -o third-party/BruteForce.olean third-party/BruteForce.lean
  BRUTEFORCE_PATH=third-party
fi
export LEAN_PATH="$MATHLIB_PATH:../lean:.:$BRUTEFORCE_PATH"
for m in $(sed -n 's/^import CycEncGraph[.]//p' CycEncGraph.lean); do
  echo "--- $m"
  "$LEAN" -j1 -s 65536 -DElab.async=false -o CycEncGraph/$m.olean -i CycEncGraph/$m.ilean CycEncGraph/$m.lean
done
"$LEAN" -j1 -o CycEncGraph.olean -i CycEncGraph.ilean CycEncGraph.lean
"$LEAN" -j1 -s 65536 AxiomAudit.lean > axiom_audit.txt
echo "built"
