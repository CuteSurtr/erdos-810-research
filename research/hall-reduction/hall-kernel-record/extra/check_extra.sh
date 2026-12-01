#!/bin/sh
# Check the thirteen larger lower bounds in small pieces (about ten minutes, up to 5 GB).
#
#   sh check_extra.sh PACKAGE OUT
#
# PACKAGE  a package folder in which at least TripleCertificate has been built
# OUT      output folder: TripleBoundsLowMemory.olean, low-memory.log, compare.log
#
# If LargerTripleBounds and CensusImprovements have been built in PACKAGE too, the statements
# are compared with theirs.
set -eu
PKG=$(cd "$1" && pwd); mkdir -p "$2"; OUT=$(cd "$2" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN_PATH="$OUT:$PKG/.lake/build/lib/lean"
for p in "$PKG"/.lake/packages/*/; do
  if [ -d "$p.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$p.lake/build/lib/lean"; fi
done
export LEAN_PATH
python3 -I "$HERE/make_low_memory.py" "$PKG" | cmp - "$HERE/TripleBoundsLowMemory.lean"
LEAN="$(cd "$PKG" && lean --print-prefix)/bin/lean"
cd "$HERE"
"$LEAN" --version
"$LEAN" -j1 -s 65536 -DElab.async=false -DwarningAsError=true -o "$OUT/TripleBoundsLowMemory.olean" \
  TripleBoundsLowMemory.lean > "$OUT/low-memory.log" 2>&1
cat "$OUT/low-memory.log"
B="$PKG/.lake/build/lib/lean"
if [ -f "$B/LargerTripleBounds.olean" ] && [ -f "$B/CensusImprovements.olean" ]; then
  "$LEAN" CompareTripleBounds.lean > "$OUT/compare.log" 2>&1
  cat "$OUT/compare.log"
fi
