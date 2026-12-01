#!/bin/sh
# Rebuild the library HallKernel from the package sources and check it again.
#
#   sh rebuild.sh PACKAGE WORK [CAKE_LPR]
#
# PACKAGE   the folder research/hall-reduction of the repository, with .lake/packages
#           (Mathlib compiled for Lean 4.24.0); it is only read
# WORK      a new folder; the package sources, the library HallKernel and all outputs go there
# CAKE_LPR  the cake_lpr binary (optional; without it steps 6 and 7 are left out)
#
# Steps
#   1  copy the sources to WORK; HallKernel is taken from this folder if it is here and from
#      PACKAGE otherwise; its lakefile section is added if it is missing
#   2  lake build HallKernel                             -> WORK/out/lake-build.log
#      (the two replays first, with their progress      -> WORK/out/replay-progress-*.txt)
#   3  axiom audit of every theorem entry of HallKernel  -> WORK/out/audit
#   4  the raw output of #print axioms                   -> WORK/out/print-axioms.log
#   5  the Lean formulas are the two DIMACS files        -> WORK/out/binding
#   6  cake_lpr on both cores, with negative controls    -> WORK/out/certificates
#   7  damaged proofs are rejected by the kernel replay  -> WORK/out/damaged
#   8  a second kernel pass over the compiled library    -> WORK/out/recheck.log
#
# The build takes about ten minutes on one core and up to 7 GB (BruteForce); steps 7 and 8 about
# twenty minutes. No step uses the network. Set LEAN_NUM_THREADS to limit the number of parallel
# processes; with more than one the memory of several modules adds up.
#
# These steps cover the library HallKernel, its audit, the link to the files, the two
# certificates, the controls and the second kernel pass. The rest of the record has its own
# commands, which name their arguments in their headers:
#   audit/run_audit.sh           axiom audit of a compiled package (results/audit-older-objects)
#   audit/complete_audit.py      the same for all modules of the package, with the origin of each
#                                compiled file (results/audit-package)
#   receipts/refresh_receipts.py compiles the degree modules from source and writes
#                                receipts/degree-receipt.json
#   extra/check_extra.sh         the thirteen larger lower bounds, in small pieces (results/extra)
set -eu
PKG=$(cd "$1" && pwd)
mkdir -p "$2"; WORK=$(cd "$2" && pwd)
CAKE=${3:-}
HERE=$(cd "$(dirname "$0")" && pwd)
NEW="$WORK/research/hall-reduction"
OUT="$WORK/out"
mkdir -p "$OUT" "$WORK/research/local-progress" "$NEW/.lake"
(cd "$PKG" && find . -path ./.lake -prune -o -type f -print | cpio -pdm "$NEW" 2> /dev/null)
cp "$PKG/../local-progress/BruteForce.lean" "$WORK/research/local-progress/"
[ -e "$NEW/.lake/packages" ] || ln -s "$(cd "$PKG/.lake/packages" && pwd)" "$NEW/.lake/packages"
if [ -d "$HERE/HallKernel" ]; then cp -R "$HERE/HallKernel" "$HERE/HallKernel.lean" "$NEW/"; fi
grep -q '^name = "HallKernel"' "$NEW/lakefile.toml" || cat "$HERE/lakefile-addition.toml" >> "$NEW/lakefile.toml"
for c in sixteen eighteen; do
  (cd "$NEW/$c" && shasum -a 256 *.cnf *.lrat *.txt)
done > "$OUT/data-sha256.txt"
scrub() { sed "s|$WORK|WORK|g; s|$HERE|HERE|g; s|$PKG|PACKAGE|g"; }
: > "$OUT/lake-build.log"
build() { # target, progress file
  echo "lake build $1" >> "$OUT/lake-build.log"
  (cd "$NEW"; if [ -n "$2" ]; then LRAT_PROGRESS=$2; export LRAT_PROGRESS; fi; lake build "$1") 2>&1 |
    scrub >> "$OUT/lake-build.log"
  echo "lake build $1: $(tail -1 "$OUT/lake-build.log")"
  tail -1 "$OUT/lake-build.log" | grep -q '^Build completed successfully'
}
rm -f "$OUT"/replay-progress-*.txt
build HallKernel.SixteenReplay "$OUT/replay-progress-sixteen.txt"
build HallKernel.EighteenReplay "$OUT/replay-progress-eighteen.txt"
unset LRAT_PROGRESS
build HallKernel ""
sh "$HERE/audit/run_audit.sh" "$NEW" "$OUT/audit" 1 HallKernel
LEAN_PATH="$NEW/.lake/build/lib/lean"
for p in "$NEW"/.lake/packages/*/; do
  if [ -d "$p.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$p.lake/build/lib/lean"; fi
done
export LEAN_PATH
(cd "$NEW" && lean "$HERE/audit/PrintAxioms.lean") > "$OUT/print-axioms.log" 2>&1
sh "$HERE/binding/check_binding.sh" "$NEW" "$OUT/binding"
if [ -n "$CAKE" ]; then
  sh "$HERE/certificates/certify_cores.sh" "$CAKE" "$NEW" "$OUT/certificates"
  sh "$HERE/controls/run_damaged.sh" "$NEW" "$OUT/certificates" "$NEW" "$OUT/damaged"
else
  echo "no cake_lpr: steps 6 and 7 are left out"
fi
: > "$OUT/recheck.log"
for m in Bits Lrat LratLoad Chunks SixteenCore SixteenOptions SixteenSymmetry SixteenRules SixteenSoundness \
  EighteenCore EighteenStructure EighteenOptions EighteenSoundness Numbers SixteenReplay EighteenReplay \
  Unconditional Controls Compare; do
  (cd "$NEW" && lean -s 65536 --run "$HERE/audit/Recheck.lean" "HallKernel.$m") >> "$OUT/recheck.log" 2>&1
done
cat "$OUT/recheck.log"
if [ -n "$CAKE" ]; then echo "all steps finished"; else echo "finished without steps 6 and 7"; fi
