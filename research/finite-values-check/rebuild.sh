#!/bin/bash
# rebuild.sh WORKDIR [part ...]      WORKDIR should be new.      parts: witnesses small eleven levels complement sat sat11 xgraphs   (default: all)
# Rebuilds and re-checks this folder from its own files. One process at a time (two with a pipe). Needs a shell, python3, node (second decoder of the
# Lean modules only), a C/C++ compiler, xz, shasum. NAUTY = folder of a built nauty 2.8.9 (geng, nauty.a, *W1.o); TOOLS = folder with cadical 3.0.1,
# lrat-trim and cake_lpr. The unpacked archive (nauty2_8_9.tar.gz) used here has SHA-256
# c97ab42bf48796a86a598bce3e9269047ca2b32c14fc23e07208a244fe52c4ee .
set -eu
HERE=$(cd "$(dirname "$0")" && pwd); W=${1:?work folder}; shift; mkdir -p "$W"; W=$(cd "$W" && pwd); PARTS=${*:-witnesses small eleven levels complement sat sat11 xgraphs}
S=$HERE/src; A=$HERE/archived; B=$W/bin; mkdir -p "$B"; CC=${CC:-cc}; CXX=${CXX:-c++}; PY="python3 -B -I"; export LC_ALL=C
has() { case " $PARTS " in *" $1 "*) return 0;; *) return 1;; esac; }
need_nauty() { : "${NAUTY:?set NAUTY to a built nauty 2.8.9 folder}"; W1="$NAUTY/gtoolsW.o $NAUTY/nautyW1.o $NAUTY/nautilW1.o $NAUTY/naugraphW1.o $NAUTY/schreier.o $NAUTY/naurng.o"; G=$NAUTY/geng; }
cxx() { [ -x "$B/$1" ] || $CXX -O3 -march=native -std=c++17 -o "$B/$1" "$S/$1.cpp"; }
PAIRS="4:5 4:6 5:7 5:8 6:11 6:12 7:14 7:15 8:17 8:18 9:23 9:24 10:30 10:31"

if has witnesses; then
  echo "== witnesses"; cxx check_b; mkdir -p "$W/wit"; : > "$W/wit/empty.txt"
  for f in cyclic edges lean october colourings13 extra; do xz -dc "$HERE/witnesses/$f.txt.xz" > "$W/wit/$f.txt"; done
  ( cd "$W/wit"
    one() { "$B/check_b" "$2" "$3" "$1.b"; $PY "$S/check_a.py" "$2" "$3" "$1.a"; cmp "$1.a" "$1.b"; echo "$1: both programs agree, $(wc -l < "$1.a" | tr -d ' ') witnesses, invalid $(grep -c INVALID "$1.a" || true), not rainbow $(awk '$7==0' "$1.a" | wc -l | tr -d ' ')"; }
    one archive cyclic.txt edges.txt
    for f in lean october colourings13 extra; do one $f empty.txt $f.txt; done
    $PY "$S/mutate.py" cyclic.txt edges.txt mut_cyc.txt mut_edges.txt; one damaged mut_cyc.txt mut_edges.txt; $PY "$S/duplicates.py" cyclic.txt edges.txt archive.a
    shasum -a 256 damaged.a; shasum -a 256 archive.a lean.a october.a colourings13.a extra.a | tee sums; diff sums "$HERE/witnesses/results.sha256" && echo "results equal to the recorded hashes" )
fi
if has small; then
  need_nauty; echo "== n <= 10"; mkdir -p "$W/small"; cxx decide2; cxx isocheck; $CC -O3 -march=native -o "$B/m810" "$A/m810.c"; $CC -O3 -march=native -o "$B/filt810" "$A/filt810.c"
  for p in $PAIRS; do n=${p%:*}; e=${p#*:}; f=$W/small/g_${n}_$e
    "$G" -q $n $e:$e > $f.g6; "$B/m810" $n -a < $f.g6 > $f.res 2> $f.err1; "$B/decide2" $n -c < $f.g6 > $f.dec 2> $f.err2
    echo "n=$n e=$e list $($PY "$S/polya2.py" $n $e | sed 's/.* //') by Burnside; $("$B/isocheck" $n $e -t < $f.g6)"; $PY "$S/verify_certs.py" $n $f.g6 $f.res $f.dec; done
  for n in 2 3 4 5 6 7 8 9; do "$G" -q $n > $W/small/all$n.g6; "$B/filt810" $n B < $W/small/all$n.g6 2>&1 >/dev/null | tail -1; "$B/decide2" $n < $W/small/all$n.g6 2>&1 >/dev/null; done
fi
if has eleven; then
  need_nauty; echo "== n = 11"; mkdir -p "$W/eleven"; cxx decide2; cxx isocheck; $CC -O3 -march=native -o "$B/filt810" "$A/filt810.c"
  $CC -O3 -march=native -DMAXN=WORDSIZE -DWORDSIZE=32 -I"$NAUTY" -DPRUNE=prune810 -DSUMMARY=summary810 -o "$B/geng810" "$NAUTY/geng.c" "$A/prune810.c" $W1 2>/dev/null
  for e in 36 35 34; do M810_K=11 "$B/geng810" 11 $e:$e > $W/eleven/p$e.g6 2> $W/eleven/p$e.log; echo "pruned e=$e: $(wc -l < $W/eleven/p$e.g6 | tr -d ' ') graphs"; done
  "$G" -q 11 35:35 > $W/eleven/g35.g6; wc -l < $W/eleven/g35.g6; "$B/filt810" 11 B < $W/eleven/g35.g6 2>&1 >/dev/null; "$B/decide2" 11 < $W/eleven/g35.g6
  "$G" -q 11 34:34 | "$B/decide2" 11 > $W/eleven/u34.txt; $PY "$S/polya2.py" 11 34 35 36
  [ -n "${SKIP_ISO:-}" ] || "$B/isocheck" 11 35 -t < $W/eleven/g35.g6          # about ten minutes
fi
if has levels; then
  need_nauty; echo "== level enumerations"; [ ! -e "$W/levels" ] || { echo "$W/levels exists: use a fresh work folder"; exit 1; }; mkdir -p "$W/levels"; cxx levels2; cxx samelists; cxx colour3; $CC -O3 -march=native -I"$NAUTY" -o "$B/ext" "$A/ext.c" "$NAUTY/nauty.a"; export EXT=$B/ext
  for q in 4:4:6 5:5:8 6:6:12 7:7:15 8:8:18 9:9:23 9:9:24 9:10:24 9:10:25 10:10:30 10:10:31 10:11:30 10:11:31 11:11:34 11:11:35 11:12:36 11:12:37 12:12:40 12:12:41; do IFS=: read -r n k T <<< "$q"
    "$B/levels2" $n $k $T -v > $W/levels/l_${n}_${k}_$T.g6 2> $W/levels/l_${n}_${k}_$T.log; tail -1 $W/levels/l_${n}_${k}_$T.log
    d=$W/levels/e_${n}_${k}_$T; $PY "$A/run_ext.py" --n $n --k $k --T $T --dir $d --workers 1 --shards 1 --canon-final > $d.log 2>&1; $PY "$A/codes2g6.py" $n $d/F${n}_$T.bin > $d.g6
    "$B/samelists" $W/levels/l_${n}_${k}_$T.g6 $d.g6 | sed "s#$W/levels/##g"; $PY "$S/compare_counts.py" $W/levels/l_${n}_${k}_$T.log $d.log; done
  for q in 9_9_23 9_10_24 10_10_30 10_11_30 11_11_34 11_12_36 12_12_40; do k=$(echo $q | cut -d_ -f2)
    [ -f "$HERE/lists/optimal_$q.g6" ] && "$B/samelists" $W/levels/l_$q.g6 "$HERE/lists/optimal_$q.g6" | sed "s#$W/levels/##; s#$HERE/##"
    "$B/colour3" $k < $W/levels/l_$q.g6 > $W/levels/c_$q.txt; $PY "$S/verify_certs.py" $k $W/levels/l_$q.g6 $W/levels/c_$q.txt; done
  [ -n "${SKIP_13:-}" ] || "$B/levels2" 13 13 48
fi
if has complement; then
  need_nauty; echo "== complements"; mkdir -p "$W/comp"; $CC -O3 -march=native -DMAXN=WORDSIZE -DWORDSIZE=32 -I"$NAUTY" -DPRUNE=prune3 -DSUMMARY=summary3 -o "$B/geng3" "$NAUTY/geng.c" "$S/prune3.c" $W1 2>/dev/null
  for q in 7:7 8:11 8:10 9:13 9:12 10:15 10:14 11:21 11:20 12:26 12:25 13:30; do n=${q%:*}; e=${q#*:}; P3_K=$n "$B/geng3" $n $e:$e > $W/comp/g_${n}_$e.g6 2> $W/comp/g_${n}_$e.err; echo "n=$n missing pairs $e: $(wc -l < $W/comp/g_${n}_$e.g6 | tr -d ' ') good graphs"; done
fi
if has sat; then
  : "${TOOLS:?set TOOLS}"; export TOOLS; echo "== formulas"; cd "$W"; bash "$S/make_cnfs.sh" "$W/cnf" ; ( cd "$W/cnf" && shasum -a 256 -c "$HERE/certificates/cnf.sha256" )
  $PY "$S/make_controls.py" "$W/cnf" "$W/controls"; bash "$S/run_cake.sh" "$W/cnf" "$W/controls" "$W/cake.tsv"; cut -f1,2,5 "$W/cake.tsv"
  $PY "$S/positive_controls.py" "$W/poscnf" "$W/pos.txt"; : > "$W/empty.txt"; cxx check_b; "$B/check_b" "$W/empty.txt" "$W/pos.txt" "$W/pos.b"; $PY "$S/check_a.py" "$W/empty.txt" "$W/pos.txt" "$W/pos.a"; cmp "$W/pos.a" "$W/pos.b"
fi
if has sat11; then
  : "${TOOLS:?set TOOLS}"; export TOOLS; echo "== formulas with eleven colours (proofs of about 300 MB)"; mkdir -p "$W/cnf11" "$W/cnf11s"
  for e in 31 32; do $PY "$S/enc1.py" 10 $e -k 11 -o "$W/cnf11/enc1_n10_e${e}_k11.cnf" 2>/dev/null; $PY "$S/enc2.py" 10 11 $e > "$W/cnf11/enc2_n10_e${e}_k11.cnf"; $PY "$S/enc3.py" 10 $e 11 "$W/cnf11/enc3_n10_e${e}_k11.cnf" --max > "$W/cnf11/enc3_n10_e${e}_k11.info"; for x in enc1 enc2 enc3; do sh "$S/solve.sh" "$W/cnf11/${x}_n10_e${e}_k11.cnf"; done; done
  ( cd "$W/cnf11" && shasum -a 256 -c "$HERE/certificates/cnf11.sha256" ); bash "$S/run_cake_dir.sh" "$W/cnf11" "$W/cake11.tsv"; cut -f1,2,5 "$W/cake11.tsv"
  for x in enc1 enc2 enc3; do for y in cnf trim.lrat; do cp "$W/cnf11/${x}_n10_e32_k11.$y" "$W/cnf11s/"; done; done; cp "$W/cnf11/enc3_n10_e32_k11.info" "$W/cnf11s/"
  $PY "$S/make_controls.py" "$W/cnf11s" "$W/controls11"; bash "$S/run_cake.sh" "$W/cnf11s" "$W/controls11" "$W/cake11c.tsv"; cut -f1,2,5 "$W/cake11c.tsv"
fi
if has xgraphs; then
  : "${TOOLS:?set TOOLS}"; export TOOLS; echo "== graphs without a clique certificate"; $PY "$S/xgraphs.py" "$W/xcnf"; bash "$S/run_cake_dir.sh" "$W/xcnf" "$W/cake_x.tsv"; cut -f1,2,5 "$W/cake_x.tsv"
fi
echo REBUILD DONE: $PARTS
