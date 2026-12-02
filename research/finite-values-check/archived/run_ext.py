#!/usr/bin/env python3
"""Driver: decide whether some n-vertex graph with exactly T edges is K-good.

Thresholds: f(n) = T, f(j-1) = f(j) - floor(2 f(j) / j).
Level j (2 <= j < n): L_j = K-good graphs on j vertices with >= f(j) edges,
generated from L_{j-1} by adding a minimum-degree vertex.
Final level n: exact T edges.
Shards (res/mod over parent index) run in parallel; each shard output is kept
(checkpoint) and skipped if already present.
"""
import argparse, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

EXT = os.environ["EXT"]

def thresholds(n, T):
    f = {n: T}
    for j in range(n, 1, -1):
        f[j - 1] = max(0, f[j] - (2 * f[j]) // j)
    return f

def run_level(args, j, f, final):
    d = args.dir
    inp = os.path.join(d, f"L{j-1}.bin")
    outp = os.path.join(d, f"L{j}.bin" if not final else f"F{j}_{args.T}.bin")
    if os.path.exists(outp) and not final:
        print(f"level {j}: exists, skip", flush=True)
        return
    nsz = os.path.getsize(inp) // 16
    mod = 1 if nsz < 2000 else args.shards
    t0 = time.time()
    def one(r):
        so = os.path.join(d, f"s{j}{'F' if final else ''}_{r}_{mod}.bin")
        lo = so + ".log"
        if os.path.exists(lo) and os.path.exists(so):
            return open(lo).read()
        cmd = [EXT, "-k", str(args.k), "-j", str(j), "-i", inp, "-o", so,
               "-r", str(r), "-m", str(mod)]
        if args.dump:
            cmd += ["-D", os.path.join(d, f"dump{j}{'F' if final else ''}_{r}_{mod}.bin")]
        if final:
            cmd += ["-x", str(args.T)]
            if args.canon_final: cmd += ["-c"]
        else:
            cmd += ["-f", str(f[j])]
        out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
        with open(lo + ".tmp", "w") as fh: fh.write(out)
        os.rename(lo + ".tmp", lo)
        return out
    with ThreadPoolExecutor(args.workers) as ex:
        logs = list(ex.map(one, range(mod)))
    cand = good = 0
    certs = []
    for L in logs:
        for line in L.splitlines():
            if line.startswith("ext "):
                w = line.split()
                cand += int(w[w.index("cand") + 1]); good += int(w[w.index("good") + 1])
            if line.startswith("CERT"): certs.append(line)
    shard_files = [os.path.join(d, f"s{j}{'F' if final else ''}_{r}_{mod}.bin") for r in range(mod)]
    m = subprocess.run([EXT, "-M", outp] + shard_files, capture_output=True, text=True, check=True).stdout.strip()
    # histogram
    cnt = os.path.getsize(outp) // 16
    print(f"level {j}{' FINAL' if final else ''}: f={f[j] if not final else args.T} parents={nsz} cand={cand} good={good} unique={cnt} ({m}) time={time.time()-t0:.1f}s", flush=True)
    for c in certs[:3]: print(c, flush=True)
    if not args.keep:
        for s in shard_files:
            os.remove(s)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--T", type=int, required=True)
    ap.add_argument("--dir", required=True)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--shards", type=int, default=64)
    ap.add_argument("--upto", type=int, default=None, help="stop after building this level")
    ap.add_argument("--canon-final", action="store_true")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--dump", action="store_true", help="dump every candidate with its verdict")
    args = ap.parse_args()
    os.makedirs(args.dir, exist_ok=True)
    f = thresholds(args.n, args.T)
    print("thresholds:", [f[j] for j in range(1, args.n + 1)], flush=True)
    seed = os.path.join(args.dir, "L1.bin")
    if not os.path.exists(seed):
        subprocess.run([EXT, "-S", seed], check=True)
    last = args.n - 1 if args.upto is None else min(args.upto, args.n - 1)
    for j in range(2, last + 1):
        run_level(args, j, f, False)
    if args.upto is None or args.upto >= args.n:
        run_level(args, args.n, f, True)

if __name__ == "__main__":
    main()
