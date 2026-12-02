#!/bin/bash
# make_cnfs.sh OUTDIR : all formulas (three encoders) and their LRAT proofs. TOOLS must point to cadical and lrat-trim.
set -u
H=$(cd "$(dirname "$0")" && pwd); O=$1; mkdir -p "$O"
while read -r n e k; do
  python3 -B -I "$H/enc1.py" $n $e -k $k -o "$O/enc1_n${n}_e${e}_k${k}.cnf" 2>/dev/null
  python3 -B -I "$H/enc2.py" $n $k $e > "$O/enc2_n${n}_e${e}_k${k}.cnf"
  [ "$n" = 10 ] && M=--max || M=
  python3 -B -I "$H/enc3.py" $n $e $k "$O/enc3_n${n}_e${e}_k${k}.cnf" $M > "$O/enc3_n${n}_e${e}_k${k}.info"
  for x in enc1 enc2 enc3; do echo "== ${x} n=$n e=$e k=$k"; sh "$H/solve.sh" "$O/${x}_n${n}_e${e}_k${k}.cnf"; done
done <<LIST
4 6 4
5 8 5
6 12 6
7 15 7
8 18 8
9 24 9
9 25 10
10 31 10
LIST
