"""Verify and run the exact fixed-family completion search for sparse triples."""
import argparse
from collections import defaultdict
from datetime import datetime
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import time

from audit_triples import read_witness
from run_search import save


def valid(family):
    return all(bin(a | b | c | d).count("1") >= 8 for a, b, c, d in combinations(family, 4))


def query(exe, n, base, target, seed, millis):
    payload = f"{n} {target} {millis} {seed} {len(base)}\n" + " ".join(map(str, base)) + "\n"
    out = subprocess.run([exe], input=payload, capture_output=True, text=True, check=True,
                         timeout=max(30, millis / 1000 + 15)).stdout.splitlines()
    status, candidates, visited = out[0].split()
    family = tuple(map(int, out[1].split())) if status == "SAT" else ()
    if status == "SAT":
        if len(family) != target or not set(base) <= set(family):
            raise ValueError("completion did not preserve its fixed triples")
        read_witness(n, target, family)
    return status, family, int(candidates), int(visited)


def crosscheck(exe):
    rng = random.Random(810411)
    total = 0
    for n in (7, 8, 9):
        universe = [sum(1 << x for x in t) for t in combinations(range(n), 3)]
        for _ in range(45):
            order = rng.sample(universe, len(universe))
            base = []
            for t in order:
                if valid(base + [t]):
                    base.append(t)
            base = rng.sample(base, rng.randrange(1, len(base) + 1))
            candidates = [t for t in universe if t not in base and valid(base + [t])]
            for extra in (1, 2):
                expect = any(valid(base + list(option)) for option in combinations(candidates, extra))
                status, _, _, _ = query(exe, n, base, len(base) + extra, rng.randrange(10**8), 1500)
                if status != ("SAT" if expect else "UNSAT"):
                    raise ValueError((n, base, extra, status, expect))
                total += 1
    print(f"{total} exact fixed-family cases agreed with independent exhaustive search")


def masks(triples):
    return tuple(sorted(sum(1 << x for x in t) for t in triples))


def run(scratch, end):
    exe = scratch / "triple_neighborhood"
    dest = scratch / "triple-neighborhood"
    dest.mkdir(exist_ok=True)
    rng = random.Random(810412)
    sizes = list(range(21, 31))
    pools, best = defaultdict(list), {}
    previous = {}
    with (dest / "attempts.jsonl").open("a", buffering=1) as log:
        while time.time() + 3 < end:
            for folder in (scratch / "triple-local", dest):
                for path in folder.glob("n*.json"):
                    stamp = path.stat().st_mtime_ns
                    if previous.get(path) == stamp:
                        continue
                    previous[path] = stamp
                    n = int(path.stem[1:])
                    fam = masks(json.loads(path.read_text()))
                    read_witness(n, len(fam), fam)
                    if len(fam) > best.get(n, 0):
                        best[n], pools[n] = len(fam), [fam]
                    elif len(fam) == best[n] and fam not in pools[n]:
                        pools[n].append(fam)
            eligible = [n for n in sizes if pools[n] and not (n == 21 and best[n] >= 32)]
            if not eligible:
                break
            n = rng.choice(eligible + [n for n in eligible if n <= 24])
            incumbent = rng.choice(pools[n])
            removed = rng.choice((3, 4, 5, 6, 7, 8, 10, 12))
            if rng.randrange(3) == 0:
                # Vary the constraints near an entire vertex of the family.
                star = 1 << rng.randrange(n)
                priority = sorted(incumbent, key=lambda t: (bool(t & star), rng.random()))
                base = priority[:-removed]
            else:
                base = rng.sample(incumbent, len(incumbent) - removed)
            target = len(incumbent) + (rng.randrange(5) != 0)
            seed = rng.randrange(2**31)
            status, answer, count, visited = query(exe, n, base, target, seed, rng.randrange(400, 1801))
            if status == "SAT":
                answer = tuple(sorted(answer))
                if len(answer) > best[n]:
                    best[n], pools[n] = len(answer), [answer]
                    save(dest / f"n{n}.json", read_witness(n, len(answer), answer))
                elif answer not in pools[n]:
                    pools[n] = (pools[n] + [answer])[-16:]
            log.write(json.dumps({"time": time.time(), "n": n, "fixed": len(base), "target": target,
                                  "seed": seed, "result": status, "candidates": count, "nodes": visited}) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--stop", type=datetime.fromisoformat)
    args = parser.parse_args()
    if args.check:
        crosscheck(args.scratch.resolve() / "triple_neighborhood")
    elif args.stop is None or args.stop.tzinfo is None:
        parser.error("supply a timezone-aware stop time")
    else:
        run(args.scratch.resolve(), args.stop.timestamp())
