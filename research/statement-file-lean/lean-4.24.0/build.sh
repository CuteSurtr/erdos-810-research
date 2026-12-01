#!/bin/bash
# Compiles the files with Lean 4.24.0 and Mathlib v4.24.0, audits the axioms of every declaration,
# and compiles the two import-free files a second time with auto-bound names switched off.
# usage: LEAN=<lean 4.24.0> LEAN_PATH=<search path of a compiled Mathlib v4.24.0> bash build.sh <output folder>
# (inside a Mathlib v4.24.0 checkout, "lake env printenv LEAN_PATH" prints the search path)
# MODULES="..." restricts the run; BruteForce needs about 5 GB of memory and a minute, the rest 3 to 4 GB.
here=$(cd "$(dirname "$0")" && pwd); out=${1:?output folder}; mkdir -p "$out"; cd "$out" || exit 1
cp "$here"/*.lean . ; export LEAN_PATH="$PWD:$LEAN_PATH"; bad=0
mods=${MODULES:-"HypergraphReduction SemanticAudit ProperBipartiteLift BipartiteHypergraphExtraction ExtremalReplacementCertificate BruteForce"}
run() { log=$1; shift; "$@" > "$log" 2>&1; c=$?; echo "$log exit $c"; [ $c = 0 ] || bad=1; }
"$LEAN" --version | tee version.txt
F="-j1 -s 65536 -DElab.async=false --root=."
for m in AxiomAudit $mods; do run $m.out "$LEAN" $F -o $m.olean $m.lean; done
for m in controls $mods; do run Audit_$m.out "$LEAN" $F Audit_$m.lean; done
for m in HypergraphReduction SemanticAudit; do
  run ${m}_noAutoImplicit.out "$LEAN" $F -DautoImplicit=false -DrelaxedAutoImplicit=false $m.lean
done
# every declaration outside the marked controls uses the standard axioms only
for m in $mods; do
  grep -q "with any other axiom 0; other constants [0-9]*, of these with any other axiom 0; axiom declarations 0" Audit_$m.out || { echo "audit of $m failed"; bad=1; }
  grep -h "SUMMARY" Audit_$m.out
done
# the controls must be reported
grep -q "usesSorry' depends on axioms: \[sorryAx\]" Audit_controls.out || bad=1
grep -q "AXIOM DECLARED: AxiomAuditControl.declared" Audit_controls.out || bad=1
[ $bad = 0 ] && echo "all checks passed" || { echo "SOME CHECK FAILED"; exit 1; }
