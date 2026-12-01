#!/bin/sh
# Audit the axioms of every theorem entry of a compiled Lake package.
#
#   sh run_audit.sh PACKAGE OUT [N [PREFIX]]
#
# PACKAGE  the package folder (lakefile.toml, lean-toolchain, .lake/build, .lake/packages);
#          it is only read, and lake is not run
# OUT      output folder: modules.txt, sources.tsv, objects.tsv, missing.txt, sourceless.txt,
#          stale.txt, theorems.tsv, summary.tsv, native.tsv, run.log
# N        every N-th axiom set is computed a second time with Lean.CollectAxioms (default 25)
# PREFIX   only the modules whose name starts with PREFIX (default: all)
#
# The audit covers the modules that have a compiled file. It is incomplete, with exit code 3, if
# one of these lists is not empty:
#   missing.txt     source files without a compiled file
#   sourceless.txt  compiled files without a source file
#   stale.txt       compiled files that do not belong to the current sources: the Lake trace has
#                   another hash of the source, of a data file, of the compiled file or of the
#                   compiled files below it, or there is no trace (Objects.lean; the reason of
#                   each is in objects.tsv)
# Folders with a hyphen in their name hold programs and not modules; they are left out.
set -eu
PKG=$(cd "$1" && pwd)
mkdir -p "$2"
OUT=$(cd "$2" && pwd)
N=${3:-25}
PREFIX=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
LIB="$PKG/.lake/build/lib/lean"
TAB=$(printf '\t')
(cd "$LIB" && find . -name '*.olean' | sed 's|^\./||; s|\.olean$||; s|/|.|g' | LC_ALL=C sort) |
  awk -v p="$PREFIX" 'index($0,p)==1' > "$OUT/modules.txt"
# source files of the package: the top folder, its module folders, and the libraries with a srcDir
row() { # module, path below PACKAGE
  case $1 in "$PREFIX"*) ;; *) return 0;; esac
  if [ -f "$LIB/$(printf '%s' "$1" | tr . /).olean" ]; then c=compiled; else c=missing; fi
  printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$(shasum -a 256 "$PKG/$2" | cut -d' ' -f1)" "$c"
}
module() { printf '%s' "$1" | sed 's|\.lean$||; s|/|.|g'; }
(cd "$PKG" && find . -name '*.lean' -not -path './.lake/*' -not -path './*-*/*' | sed 's|^\./||' | LC_ALL=C sort) |
  while IFS= read -r f; do row "$(module "$f")" "$f"; done > "$OUT/sources.tsv"
awk '/^\[/ { if (d != "") print n "\t" d; n=""; d="" }
     /^name *=/ { split($0, a, "\""); n=a[2] }
     /^srcDir *=/ { split($0, a, "\""); d=a[2] }
     END { if (d != "") print n "\t" d }' "$PKG/lakefile.toml" |
  while IFS="$TAB" read -r n d; do
    (cd "$PKG/$d" && { [ ! -f "$n.lean" ] || echo "$n.lean"; [ ! -d "$n" ] || find "$n" -name '*.lean' | LC_ALL=C sort; }) |
      while IFS= read -r f; do [ -f "$PKG/$f" ] || row "$(module "$f")" "$d/$f"; done
  done >> "$OUT/sources.tsv"
awk -F'\t' '$4=="missing"{print $1}' "$OUT/sources.tsv" > "$OUT/missing.txt"
# compiled files without a source file, and compiled files of other sources
cut -f1 "$OUT/sources.tsv" | LC_ALL=C sort | LC_ALL=C comm -13 - "$OUT/modules.txt" > "$OUT/sourceless.txt"
awk -F'\t' 'FILENAME==ARGV[1] {s[$1]=$2; next} {print $1 "\t" (($1 in s) ? s[$1] : "-")}' \
  "$OUT/sources.tsv" "$OUT/modules.txt" > "$OUT/objects.in"
cd "$PKG"
lean --run "$HERE/Objects.lean" "$PKG" "$OUT/objects.in" "$OUT/objects.tsv"
rm -f "$OUT/objects.in"
awk -F'\t' 'NR>1 && $2!="current" && index($2,"no source")!=1 {print $1}' "$OUT/objects.tsv" > "$OUT/stale.txt"
LEAN_PATH="$LIB"
for p in "$PKG"/.lake/packages/*/; do
  if [ -d "$p.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$p.lake/build/lib/lean"; fi
done
export LEAN_PATH
lean --run "$HERE/Audit.lean" --check "$N" "$OUT/modules.txt" "$OUT/theorems.tsv" "$OUT/summary.tsv" > "$OUT/run.log" 2>&1 || { cat "$OUT/run.log"; exit 1; }
{ printf 'module\tname\torigin\n'; awk -F'\t' '$4=="native"{print $2"\t"$1"\t"$5}' "$OUT/theorems.tsv" | LC_ALL=C sort; } > "$OUT/native.tsv"
lines() { wc -l < "$1" | tr -d ' '; }
objects=$(lines "$OUT/modules.txt")
sourceless=$(lines "$OUT/sourceless.txt")
entries=$(awk 'NR>1' "$OUT/theorems.tsv" | wc -l | tr -d ' ')
lost=$(awk -F'\t' 'FILENAME==ARGV[1] {s[$1]; next} FNR>1 && ($2 in s)' "$OUT/sourceless.txt" "$OUT/theorems.tsv" | wc -l | tr -d ' ')
if [ -s "$OUT/missing.txt" ] || [ -s "$OUT/sourceless.txt" ] || [ -s "$OUT/stale.txt" ]; then r=incomplete; else r=complete; fi
{
  echo "theorem entries of other kind: $(awk -F'\t' 'NR>1 && $4=="other"' "$OUT/theorems.tsv" | wc -l | tr -d ' ')"
  echo "source files without a compiled file: $(lines "$OUT/missing.txt")"
  echo "compiled files without a source file: $sourceless ($lost theorem entries)"
  echo "compiled files with a source file: $((objects - sourceless)) ($((entries - lost)) theorem entries)"
  echo "compiled files that do not belong to the current sources: $(lines "$OUT/stale.txt")"
  awk -F'\t' 'NR>1 && $2!="current" {print "  " $1 ": " $2}' "$OUT/objects.tsv"
  echo "the audit is $r"
} >> "$OUT/run.log"
cat "$OUT/run.log"
if [ "$r" = incomplete ]; then echo "see missing.txt, sourceless.txt and stale.txt"; exit 3; fi
