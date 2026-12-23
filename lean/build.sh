#!/bin/bash
# Clean build, kernel replay and axiom audit of the modules listed in order.txt.
# Usage: ERDOS810_LEAN=<built checkout of erdos-810-lean at 534bc36> ./build.sh <empty output directory>
# Needs lean and leanchecker 4.33.1 on PATH. Mathlib comes from the .lake directory of that checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dep=$(cd "${ERDOS810_LEAN:?set ERDOS810_LEAN}" && pwd)
mkdir -p "${1:?output directory}"
out=$(cd "$1" && pwd)
[ -z "$(ls -A "$out")" ] || { echo "output directory is not empty: $out" >&2; exit 2; }
[[ "$(lean --version)" == *"version 4.33.1"* ]] || { echo "need Lean 4.33.1" >&2; exit 2; }
path=$out:$dep/.lake/build/lib/lean
for p in "$dep"/.lake/packages/*/.lake/build/lib/lean; do path=$path:$p; done
export LEAN_PATH=$path
mapfile -t mods < "$here/order.txt"

# order.txt must list exactly the source files.
diff <(printf '%s\n' "${mods[@]}" | sort) <(cd "$here/src" && ls ./*.lean | sed 's|^\./||; s|\.lean$||' | sort)

cd "$here/src"
for m in "${mods[@]}"; do
  lean -j1 -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 || { cat "$out/$m.log"; echo "BUILD FAIL $m"; exit 1; }
  if grep -q "declaration uses 'sorry'\|declaration uses \`sorry\`" "$out/$m.log"; then echo "SORRY $m"; exit 1; fi
done
echo "built ${#mods[@]} modules"

for m in "${mods[@]}"; do
  leanchecker "$m" > "$out/$m.check.log" 2>&1 || { cat "$out/$m.check.log"; echo "KERNEL REPLAY FAIL $m"; exit 1; }
done
echo "kernel replay passed for ${#mods[@]} modules"

{
  printf 'import %s\n' "${mods[@]}"
  echo 'import Lean.Util.CollectAxioms'
  echo 'open Lean Elab Command'
  printf 'def auditModules : List Name := ['
  printf '`%s, ' "${mods[@]:0:${#mods[@]}-1}"; printf '`%s]\n' "${mods[-1]}"
  cat "$here/audit.lean.in"
} > "$out/Audit.lean"
lean "$out/Audit.lean" | tee "$out/audit.log"
grep -q "PASS" "$out/audit.log"
