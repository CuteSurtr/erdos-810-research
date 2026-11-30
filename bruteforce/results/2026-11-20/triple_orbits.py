"""Search cyclic symmetry classes and audit orbit witnesses independently."""
import argparse
from datetime import datetime
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import time

from audit_triples import read_witness
from run_search import save
from triple_neighborhood import valid


def query(exe, n, period, fixed, target, seconds, seed):
    data = f"{n} {period} {fixed} {target} {seconds} {seed}\n"
    p = subprocess.run([exe], input=data, text=True, capture_output=True, check=True, timeout=seconds+20)
    rows = p.stdout.splitlines()
    status, orbits, models, cuts = rows[0].split()
    family = tuple(map(int, rows[1].split())) if status == "SAT" else ()
    if status == "SAT":
        if len(family) < target:
            raise ValueError("undersized SAT witness")
        checked = read_witness(n, len(family), family)
        perm = permutation(n, period, fixed)
        images = {tuple(sorted(perm[i] for i in t)) for t in checked}
        if images != set(map(tuple, checked)):
            raise ValueError("witness does not have the advertised symmetry")
    return status, family, [int(orbits), int(models), int(cuts)]


def permutation(n, period, fixed):
    return list(range(fixed)) + [
        fixed + ((x-fixed)//period)*period + (x-fixed+1)%period for x in range(fixed,n)
    ]


def brute(n, period, fixed):
    perm = permutation(n, period, fixed)
    seen, orbits = set(), []
    for triple in combinations(range(n), 3):
        if triple in seen:
            continue
        t = triple
        orbit = []
        while t not in seen:
            seen.add(t)
            orbit.append(sum(1<<x for x in t))
            t = tuple(sorted(perm[x] for x in t))
        if valid(orbit):
            orbits.append(orbit)
    def visit(index, family):
        result = len(family)
        for i in range(index, len(orbits)):
            grown = family+orbits[i]
            if valid(grown):
                result = max(result, visit(i+1, grown))
        return result
    return visit(0, [])


def crosscheck(exe):
    checked = 0
    for n, p, fixed in [(7,2,1),(7,3,1),(7,3,4),(7,5,2),(7,7,0),
                         (8,2,0),(8,3,2),(8,4,0),(8,5,3),(9,2,1),(9,3,0),(9,4,1),(9,7,2)]:
        optimum = brute(n,p,fixed)
        for target in range(1, optimum+2):
            status, _, _ = query(exe,n,p,fixed,target,8,810+checked)
            if status != ("SAT" if target <= optimum else "UNSAT"):
                raise ValueError((n,p,fixed,target,optimum,status))
            checked += 1
    print(f"{checked} targets matched exhaustive symmetry-class enumeration",flush=True)


def run(scratch, stop):
    dest = scratch/"triple-orbits"
    dest.mkdir(exist_ok=True)
    rng = random.Random(810418)
    options = [(n,p,f) for n in range(21,31) for p in (2,3,4,5,6,7)
               for f in range(n%p, min(6,n-p)+1, p)]
    with (dest/"attempts.jsonl").open("a",buffering=1) as log:
        while time.time()+5 < stop:
            n,p,f = rng.choice(options)
            previous = [json.loads(path.read_text()) for folder in ("triple-local","triple-neighborhood","triple-orbits")
                        for path in (scratch/folder).glob(f"n{n}.json")]
            target=max(map(len,previous),default=n)+1
            seconds = min(rng.choice([25,50,80]), int(stop-time.time())-2)
            seed=rng.randrange(2**30)
            status, answer, metrics = query(scratch/"triple_orbits",n,p,f,target,seconds,seed)
            if status=="SAT":
                save(dest/f"n{n}.json",read_witness(n,len(answer),answer))
            log.write(json.dumps({"time":time.time(),"n":n,"period":p,"fixed":f,"target":target,
                                  "seed":seed,"seconds":seconds,"status":status,"metrics":metrics})+"\n")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(__doc__)
    parser.add_argument("scratch",type=Path)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--stop",type=datetime.fromisoformat)
    args=parser.parse_args()
    if args.check:
        crosscheck(args.scratch.resolve()/"triple_orbits")
    elif args.stop is None or args.stop.tzinfo is None:
        parser.error("supply a timezone-aware cutoff")
    else:
        run(args.scratch.resolve(),args.stop.timestamp())
