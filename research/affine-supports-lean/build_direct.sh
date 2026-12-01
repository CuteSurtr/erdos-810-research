#!/bin/sh
# Compiles every module with the Lean kernel and prints the axioms audit.
#
# usage:  LEAN=<lean 4.24.0 binary> LEAN_PATH=<directories of the compiled Mathlib v4.24.0 and its dependencies> sh build_direct.sh [OUTDIR]
#
# One core, about 2 minutes, at most 3 GB of memory.
set -e
LEAN=${LEAN:-lean}
OUT=${1:-build}
mkdir -p "$OUT/PolySupp"
LEAN_PATH="$LEAN_PATH:$OUT"
export LEAN_PATH
for M in Core Graph Fourier Blocks Moments Counting Collinear Energy Kloosterman Numeric NumericElem Main Elementary Statement Sanity CommonSupport CommonQualitative NearCommon CommonRate; do
  echo "== $M"
  "$LEAN" -j1 -s 65536 -DElab.async=false -o "$OUT/PolySupp/$M.olean" "PolySupp/$M.lean"
done
echo "== Audit"
"$LEAN" -j1 -s 65536 -DElab.async=false Audit.lean
