"""Seek dense (7,4)-free families and verify each new construction on all quadruples."""
import argparse
from datetime import datetime
import json
from pathlib import Path
import random
import subprocess
import time

from audit_triples import read_witness
from run_search import save


def main(scratch, stop):
    data = json.loads(Path(__file__).with_name("triples.json").read_text())
    best = {int(n):ts for n,ts in data["witnesses"].items()}
    output = scratch / "triple-local"
    output.mkdir(exist_ok=True)
    for path in output.glob("n*.json"):
        best[int(path.stem[1:])] = json.loads(path.read_text())
    rng = random.Random(810281)
    sizes = list(range(21,31))
    trials = {n:0 for n in sizes}
    with (output / "attempts.jsonl").open("a",buffering=1) as log:
        while time.time()+2 < stop:
            if (output / "STOP").exists():
                break
            # Fresh vertex counts get a seed by adjoining isolated vertices.
            n = min(rng.sample(sizes,len(sizes)),key=lambda k:trials[k])
            size,source = max((len(ts),k) for k,ts in best.items() if k <= n)
            target = size+1
            if n == 21 and target > 32:  # the verified 20-point upper bound gives 32
                sizes.remove(n)
                continue
            seed = rng.randrange(10000000)
            seconds = max(1,min(35,int(stop-time.time())-1))
            masks = [sum(1<<x for x in t) for t in best[source]]
            header = f"{n} {target} {seconds} {seed} {size}"
            payload = header+"\n"+" ".join(map(str,masks))+"\n"
            run = subprocess.run([scratch / "triple_local"],input=payload,capture_output=True,
                                 text=True,check=True,timeout=seconds+10)
            result = run.stdout.splitlines()
            status,*metrics = result[0].split()
            row = {"time":time.time(),"n":n,"target":target,"source":source,"seed":seed,
                   "status":status,"metrics":list(map(int,metrics))}
            if status == "SAT":
                best[n] = read_witness(n,target,list(map(int,result[1].split())))
                save(output / f"n{n}.json", best[n])
            log.write(json.dumps(row)+"\n")
            trials[n] += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("scratch",type=Path)
    parser.add_argument("--stop",type=datetime.fromisoformat,required=True)
    args = parser.parse_args()
    if args.stop.tzinfo is None:
        parser.error("a timezone-aware cutoff is required")
    main(args.scratch.resolve(),args.stop.timestamp())
