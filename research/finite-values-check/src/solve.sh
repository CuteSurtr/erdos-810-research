#!/bin/sh
# solve.sh CNF : CaDiCaL with an LRAT proof, then lrat-trim. Writes CNF.lrat (raw), CNF.trim.lrat and a log line.
T=${TOOLS:?set TOOLS to the folder with cadical and lrat-trim}
c="$1"; b="${c%.cnf}"
"$T/cadical" -q --lrat --binary=false "$c" "$b.lrat" > "$b.solve.out" 2>&1; rc=$?
echo "cadical exit=$rc $(head -1 "$b.solve.out") raw_lrat_bytes=$(stat -f %z "$b.lrat" 2>/dev/null || stat -c %s "$b.lrat")" > "$b.solve.log"
if [ $rc = 20 ]; then "$T/lrat-trim" -a "$c" "$b.lrat" "$b.trim.lrat" > "$b.trim.out" 2>&1; echo "lrat-trim exit=$? trimmed_bytes=$(stat -f %z "$b.trim.lrat" 2>/dev/null || stat -c %s "$b.trim.lrat")" >> "$b.solve.log"; fi
cat "$b.solve.log"
