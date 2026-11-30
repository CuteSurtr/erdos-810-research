#!/usr/bin/env python3
"""Check all 3,705 leaves with the LRAT checker of the Lean library, by native evaluation (optional, about 1 h).

usage (in this folder, after "lake build"):
  python3 run_native.py --base c_43_11_3.cnf --table leaves.tsv --cores DIR --tools DIR --work EMPTY_DIR --log FILE
                        [--size 25] [--first 0] [--last 3704]
For every batch: write the files (make_batch.py), compile the batch with Lean, delete the included texts.  The compiled
batches stay below .lake/build/lib/lean/Cyc43Native.  At the end Cyc43Native/All.lean is written; it proves
  Cyc43.leafVerdicts_native : forall cube in cubes, Unsat (readDimacs (genLeafText cube))
and everything that is built on it is "Lean with native evaluation"."""
import argparse, os, pathlib, shutil, subprocess, sys, time
p = argparse.ArgumentParser()
for name in ("base", "table", "cores", "tools", "work", "log"):
    p.add_argument("--" + name, required=True)
p.add_argument("--size", type=int, default=25)
p.add_argument("--first", type=int, default=0)
p.add_argument("--last", type=int, default=3704)
opt = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
lib = here / ".lake/build/lib/lean/Cyc43Native"
work = pathlib.Path(opt.work).resolve()
src = work / "src"
env = dict(os.environ, LEAN_NUM_THREADS="1")
starts = list(range(0, 3705, opt.size))
def lean(source, olean, root):
    t = time.time()
    q = subprocess.run(["lake", "env", "lean", "-j1", "-s", "65536", "-M", "10000", "-DwarningAsError=true", "--root=" + str(root), "-o", str(olean), str(source)],
                       cwd=here, env=env, capture_output=True, text=True)
    text = " ".join((q.stdout + q.stderr).split()).replace(str(src) + "/", "").replace(str(here) + "/", "")
    return q.returncode, text, time.time() - t
for a in starts:
    n = min(opt.size, 3705 - a)
    if a + n - 1 < opt.first or a > opt.last: continue
    olean = lib / ("Batch%04d.olean" % a)
    if olean.exists(): continue
    t = time.time()
    subprocess.run([sys.executable, "-B", str(here / "make_batch.py"), str(a), str(n), "--base", opt.base, "--table", opt.table, "--cores", opt.cores,
                    "--tools", opt.tools, "--work", str(work / "tmp"), "--out", str(src)], check=True)
    prep = time.time() - t
    tmp = lib / ("Batch%04d.tmp" % a)
    code, text, secs = lean(src / "Cyc43Native" / ("Batch%04d.lean" % a), tmp, src)
    good = code == 0 and text == "'Cyc43.Batch%04d.unsat' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]" % a
    with open(opt.log, "a") as f:
        f.write("batch %04d leaves %d-%d exit %d prepare %.1fs lean %.1fs %s: %s\n" % (a, a, a + n - 1, code, prep, secs, "OK" if good else "NOT OK", text))
    if not good:
        sys.exit("batch %d failed" % a)
    os.replace(tmp, olean)
    shutil.rmtree(src / "Cyc43Native")
if all((lib / ("Batch%04d.olean" % a)).exists() for a in starts):
    L = ["import Cyc43Native.Check"] + ["import Cyc43Native.Batch%04d" % a for a in starts]
    L += ["", "set_option autoImplicit false", "", "namespace Cyc43", "",
          "theorem all_leaves_native (i : Nat) (hi : i < 3705) : Std.Sat.CNF.Unsat (gen ++ units (cubeAt i)) := by"]
    for a in starts[:-1]:
        L.append("  rcases Nat.lt_or_ge i %d with h | h%s" % (a + opt.size, ""))
        L.append("  · exact Batch%04d.unsat i (by omega) h" % a)
    L.append("  exact Batch%04d.unsat i (by omega) hi" % starts[-1])
    L += ["", "/-- All leaf verdicts, by native evaluation. -/",
          "theorem leafVerdicts_native : ∀ cube ∈ cubes, Std.Sat.CNF.Unsat (readDimacs (genLeafText cube)) :=",
          "  verdicts_of_all all_leaves_native", "",
          "/-- The base formula is unsatisfiable, by native evaluation. -/",
          "theorem gen_unsat_native : Std.Sat.CNF.Unsat (readDimacs genText) := gen_unsat leafVerdicts_native", "", "end Cyc43", "",
          "#print axioms Cyc43.leafVerdicts_native", "#print axioms Cyc43.gen_unsat_native"]
    out = here / "Cyc43Native" / "All.lean"
    out.write_text("\n".join(L) + "\n")
    code, text, secs = lean(out, lib / "All.olean", here)
    with open(opt.log, "a") as f:
        f.write("All.lean exit %d %.1fs: %s\n" % (code, secs, text))
    print("All.lean: exit", code, text)
