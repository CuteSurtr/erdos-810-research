#!/usr/bin/env python3
"""Summary of certify56.py outputs: acceptance counts, times per leaf, estimate for the whole class; result table.

usage: summary56.py --table leaves.tsv --runs FILE.jsonl ... [--results OUT.tsv] [--sample archive:300 --sample streamed:30 --sample extra:17]
With --sample only the first N ranks of a class are counted (and it is reported if one of them is missing)."""
import argparse, collections, csv, json, math, statistics

def stats(v):
    v = sorted(v)
    n, m = len(v), sum(v) / len(v)
    sd = math.sqrt(sum((x - m) ** 2 for x in v) / (n - 1)) if n > 1 else 0.0
    return dict(n=n, mean=m, se=sd / math.sqrt(n), median=statistics.median(v), max=v[-1], total=sum(v))

def show(name, s, unit="s"):
    return "%s: mean %.2f (standard error %.2f), median %.2f, largest %.2f, total %.0f %s" % (name, s["mean"], s["se"], s["median"], s["max"], s["total"], unit)

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--table", required=True)
    p.add_argument("--runs", nargs="+", required=True)
    p.add_argument("--results")
    p.add_argument("--sample", action="append", default=[])
    o = p.parse_args()
    table = {int(r["idx"]): r for r in csv.DictReader(open(o.table, newline=""), delimiter="\t")}
    size = collections.Counter(r["class"] for r in table.values())
    recs = {}
    attempts = collections.Counter()
    for name in o.runs:
        for line in open(name):
            r = json.loads(line)
            attempts[r["idx"]] += 1
            if r["idx"] not in recs or recs[r["idx"]]["verdict"] != "CERTIFIED":
                recs[r["idx"]] = r
    print("leaves with a record: %d, lines: %d" % (len(recs), sum(attempts.values())))
    for spec in o.sample:
        cls, n = spec.split(":")
        want = {int(r["idx"]) for r in table.values() if r["class"] == cls and int(r["rank"]) < int(n)}
        have = [recs[i] for i in want if i in recs]
        print("\n%s: sample of the first %d ranks (of %d leaves); run: %d; not run: %d" % (cls, len(want), size[cls], len(have), len(want) - len(have)))
        print("  verdicts:", dict(collections.Counter(r["verdict"] for r in have)))
        print("  storage:", dict(collections.Counter(r["kind"] for r in have)))
        print("  LRAT digests that could be compared with a recorded digest:", sum("lrat_equals_record" in r for r in have), "equal:", sum(r.get("lrat_equals_record", False) for r in have))
        print("  steps with RAT:", sum(r.get("rat_lemmas", 0) for r in have), " core lemmas:", sum(r.get("core_lemmas", 0) for r in have), " LRAT bytes:", sum(r.get("lrat_bytes", 0) for r in have))
        if not have:
            continue
        for key, label in (("leaf_cpu", "processor time per leaf"), ("drat_trim_cpu", "drat-trim"), ("cake_cpu", "cake_lpr"), ("leaf_wall", "wall time per leaf (shared machine)")):
            v = [r[key] for r in have if key in r]
            if v:
                print("  " + show(label, stats(v)))
        s = stats([r["leaf_cpu"] for r in have])
        print("  whole class by extrapolation: %.1f h of processor time (two standard errors: %.1f h)" % (s["mean"] * size[cls] / 3600, 2 * s["se"] * size[cls] / 3600))
        # least squares line  cpu = a + b * (recorded size of the packed proof)  from the sample, added up over the whole class
        pts = [(int(table[r["idx"]]["stored_bytes"]), r["leaf_cpu"]) for r in have if table[r["idx"]]["stored_bytes"] and "leaf_cpu" in r]
        mx, my = sum(x for x, _ in pts) / len(pts), sum(y for _, y in pts) / len(pts)
        sxx = sum((x - mx) ** 2 for x, _ in pts)
        if len(pts) > 2 and sxx:
            slope = sum((x - mx) * (y - my) for x, y in pts) / sxx
            cls_sizes = [int(r["stored_bytes"]) for r in table.values() if r["class"] == cls and r["stored_bytes"]]
            print("  whole class by the recorded sizes (%d leaves, %.0f MB packed): %.1f h of processor time (%.2f s + %.2f s per packed MB)" % (
                len(cls_sizes), sum(cls_sizes) / 1e6, sum(my + slope * (x - mx) for x in cls_sizes) / 3600, my - slope * mx, slope * 1e6))
        b = stats([r.get("lrat_bytes", 0) for r in have])
        print("  LRAT per leaf: mean %.1f MB, largest %.1f MB" % (b["mean"] / 1e6, b["max"] / 1e6))
    if o.sample:
        limit = {c: int(n) for c, n in (x.split(":") for x in o.sample)}
        rest = [r for i, r in recs.items() if int(table[i]["rank"]) >= limit.get(table[i]["class"], 0)]
        if rest:
            print("\nfurther leaves (not part of the random sample): %d" % len(rest))
            print("  verdicts:", dict(collections.Counter((r["class"], r["verdict"]) for r in rest)))
            print("  LRAT digests that could be compared with a recorded digest:", sum("lrat_equals_record" in r for r in rest), "equal:", sum(r.get("lrat_equals_record", False) for r in rest))
            print("  processor time: %.0f s, LRAT bytes: %d" % (sum(r.get("leaf_cpu", 0) for r in rest), sum(r.get("lrat_bytes", 0) for r in rest)))
    if o.results:
        cols = "idx class rank cube verdict cnf_sha256 proof_sha256 proof_bytes lrat_sha256 lrat_bytes core_lemmas rat_lemmas leaf_cpu cake_stdout".split()
        with open(o.results, "w") as f:
            f.write("\t".join(cols) + "\n")
            for i in sorted(recs):
                r = dict(recs[i], cake_stdout=recs[i].get("cake_stdout", "").strip("\n"))
                f.write("\t".join(str(r.get(k, "")) for k in cols) + "\n")

if __name__ == "__main__":
    main()
