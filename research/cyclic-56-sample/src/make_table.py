#!/usr/bin/env python3
"""Build the table of the 18,760 closed leaves (and the list of all 19,045 cubes) from the local records.

"closed" and "open" mean the status in the partition table of 24 November 2026 only; later records refute some of the 285 cubes that
are open in it (README, "What is not claimed").

Every formula digest is computed again from the base formula and the cube; the records (archive index, catalogue of the
streamed formulas, journal of the extra leaves, partition table, public leaf logs, Lean receipts) must agree with it.
Nothing is solved or checked here.  The formulas are only hashed.

stored_bytes is the recorded size of the packed proof (compact proofs: of the gzip form).

usage: make_table.py --base base.cnf --inputs DIR --archive DIR --kept DIR --lean-batches DIR --out DIR
"""
import argparse, collections, gzip, hashlib, json, os, pathlib, sqlite3, sys, urllib.parse

BASE_SHA = "7a96db2d27407c3b3f971800021e1d2f7c97ec58614e558820ce6256270b09ad"
N, K, H, NV, NC = 56, 14, 27, 23272, 1144581
HEADER = b"p cnf %d %d\n" % (NV, NC)
SEED = "cyc56sample-20261201"
LOGS = ["PUSH2/N56/logs/leaves_n56.jsonl", "RESUME_20261106/logs/n56-new.jsonl",
        "MAC_20261106/compute-20261107T0505KST/cyclic/logs/prior-run-normalized.jsonl",
        "MAC_20261106/compute-20261107T0505KST/cyclic/logs/new-leaves.jsonl",
        "LINUX_20261108/cyclic/logs/new-leaves.jsonl"]
COLUMNS = ("idx class rank cube units cnf_sha256 kind stored proof_format proof_sha256 proof_bytes recorded_lrat_sha256 "
           "public_log solver_proof_sha256 stored_bytes").split()

def literal(t):
    if ":" in t:
        d, g = map(int, t.split(":"))
        assert 1 <= d <= H and 0 <= g < N
        return 1 + (d - 1) * N + g
    d = int(t)
    assert 1 <= abs(d) <= H
    return H * N + d if d > 0 else -(H * N - d)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "inputs", "archive", "kept", "lean-batches", "out"):
        p.add_argument("--" + name, required=True, type=pathlib.Path)
    o = p.parse_args()
    base = o.base.read_bytes()
    assert sha(base) == BASE_SHA and base.count(HEADER) == 1
    prefix = {}
    def digest(units):
        n = len(units)
        if n not in prefix:
            prefix[n] = hashlib.sha256(base.replace(HEADER, b"p cnf %d %d\n" % (NV, NC + n), 1))
        h = prefix[n].copy()
        h.update(b"".join(b"%d 0\n" % u for u in units))
        return h.hexdigest()
    # partition table
    table = [json.loads(l) for l in gzip.open(o.inputs / "coverage/Terminal cubes.jsonl.gz", "rt")]
    assert len(table) == 19045 == len({tuple(r["cube"]) for r in table})
    closed, opened = {}, {}
    for i, r in enumerate(table):
        u = [literal(t) for t in r["cube"]]
        assert digest(u) == r["formula_sha256"], r
        (closed if r["kind"] == "certified" else opened)[r["formula_sha256"]] = (i, r["cube"], u)
    assert (len(closed), len(opened)) == (18760, 285)
    # public logs
    public = {}
    for name in LOGS:
        for k, line in enumerate(open(o.inputs / "public" / name), 1):
            r = json.loads(line)
            if (r["n"], r["k"]) != (N, K) or r["res"] != "UNSAT":
                continue
            assert r["check"] == "s VERIFIED UNSAT"
            u = [literal(str(t)) for t in r["cube"]]
            assert digest(u) == r["cnf_sha256"] and r["cnf_sha256"] not in public
            assert closed[r["cnf_sha256"]][1] == [str(t) for t in r["cube"]]
            public[r["cnf_sha256"]] = ("%s:%d" % (name, k), r.get("proof_sha256", ""), r.get("checker", ""))
    # archive index
    db = sqlite3.connect("file:" + urllib.parse.quote(str(o.inputs / "archive/index.sqlite")) + "?mode=ro&immutable=1", uri=True)
    db.row_factory = sqlite3.Row
    index = collections.defaultdict(list)
    for r in db.execute("select * from proofs where base=? order by path", (BASE_SHA,)):
        index[r["formula_sha"]].append(r)
    lean = {}
    for f in o.lean_batches.glob("*.json"):
        j = json.loads(f.read_bytes())
        if j["base_sha256"] == BASE_SHA:
            for x in j["leaves"]:
                assert x["formula_sha256"] not in lean
                lean[x["formula_sha256"]] = x
    assert len(index) == len(lean) == 18075 and set(index) == set(lean)
    rows, count = {}, collections.Counter()
    for s, v in index.items():
        i, cube, u = closed[s]
        blob = b"".join(b"%d 0\n" % x for x in u)
        assert all(bytes(r["units"]) == blob for r in v) and sha(blob) == lean[s]["units_sha256"]
        r = v[0]
        if s in public and public[s][1]:
            assert public[s][1] == r["raw_sha"]
        row = dict(idx=i, cls="archive", cube=cube, units=u, cnf=s)
        if r["state"] == "removed":
            assert len(v) == 1
            h = r["compact_sha"]
            a = o.archive / "certificates" / h[:2] / (h + ".drat.gz")
            b = o.archive / "Certificate encoding/objects" / h[:2] / (h + ".xz")
            assert a.is_file() != b.is_file(), s
            row.update(kind="archive-gz" if a.is_file() else "archive-xz", stored=h, fmt="DRAT",
                       proof=lean[s]["canonical_drat_sha256"], size="", lrat="", packed=r["compact_bytes"])
        else:
            assert r["state"] == "kept" and (o.kept / r["path"]).stat().st_size == r["gzip_bytes"]
            row.update(kind="kept-gz", stored=r["path"], fmt="DRAT", proof=r["raw_sha"], size=r["raw_bytes"], lrat="", packed=r["gzip_bytes"])
        row["solver_proof"] = r["raw_sha"]
        rows[s] = row
        count[row["kind"]] += 1
    # streamed formulas
    for line in gzip.open(o.inputs / "streamed/Historical streamed formulas.jsonl.gz", "rt"):
        c = json.loads(line)
        s = c["formula_sha"]
        i, cube, u = closed[s]
        assert c["base"] == BASE_SHA and list(c["cube"]) == cube and s not in rows and s in public
        assert public[s][0] == "%s:%d" % (c["log"], c["line"])
        j = json.loads((o.inputs / "streamed/records" / (s + ".json")).read_bytes())
        assert j["formula_sha256"] == s and j["base_sha256"] == BASE_SHA and j["cube"] == cube
        row = dict(idx=i, cls="streamed", cube=cube, units=u, cnf=s, lrat=j["verified_lrat_sha256"])
        if j.get("kind") == "regenerated-native-lrat":
            row.update(kind="no-stored-proof", stored="", fmt="", proof="", size="", packed="")
        else:
            h = j["packed_sha256"]
            a = o.archive.parent / "Cyclic coverage/Streamed frontier proofs/Certificates" / (h + ".drat.gz")
            b = o.archive.parent / "Cyclic coverage/Streamed frontier proofs/Clause encoded certificates/Objects" / (h + ".xz")
            assert a.is_file() != b.is_file(), s
            row.update(kind="streamed-gz" if a.is_file() else "streamed-xz", stored=h, fmt="DRAT", proof=j["compact_drat_sha256"], size="",
                       packed=j["packed_bytes"])
        rows[s] = row
        count[row["kind"]] += 1
    # extra leaves
    for line in open(o.inputs / "coverage/Checked leaves.jsonl"):
        j = json.loads(line)
        s = j["cnf_sha256"]
        i, cube, u = closed[s]
        assert j["cube"] == cube and s not in rows and s not in public and (j["n"], j["k"], j["res"]) == (N, K, "UNSAT")
        fmt = j.get("format", "LRAT")
        row = dict(idx=i, cls="extra", cube=cube, units=u, cnf=s, kind="extra-zst-" + fmt.lower(), stored=j["proof"], fmt=fmt,
                   proof=j["drat_sha256"] if fmt == "DRAT" else j["lrat_sha256"],
                   size=j["drat_bytes"] if fmt == "DRAT" else j["lrat_bytes"], lrat=j["lrat_sha256"])
        row["packed"] = j["compressed_bytes"]
        rows[s] = row
        count[row["kind"]] += 1
    assert set(rows) == set(closed)
    by = collections.Counter(r["cls"] for r in rows.values())
    assert by == {"archive": 18075, "streamed": 668, "extra": 17}
    assert set(public) == {s for s, r in rows.items() if r["cls"] != "extra"}
    for cls in by:
        order = sorted((r for r in rows.values() if r["cls"] == cls), key=lambda r: sha(("%s:%s" % (SEED, r["cnf"])).encode()))
        for k, r in enumerate(order):
            r["rank"] = k
    with open(o.out / "leaves.tsv", "w") as f:
        f.write("\t".join(COLUMNS) + "\n")
        for r in sorted(rows.values(), key=lambda r: r["idx"]):
            log = public.get(r["cnf"], ("", "", ""))
            f.write("\t".join(map(str, [r["idx"], r["cls"], r["rank"], ",".join(r["cube"]), " ".join(map(str, r["units"])), r["cnf"], r["kind"],
                    r["stored"], r["fmt"], r["proof"], r["size"], r["lrat"], log[0], log[1] or r.get("solver_proof", ""), r["packed"]])) + "\n")
    with open(o.out / "cubes.tsv", "w") as f:
        f.write("idx\tstatus\tcube\tunits\tcnf_sha256\n")
        for i, r in enumerate(table):
            f.write("%d\t%s\t%s\t%s\t%s\n" % (i, "closed" if r["kind"] == "certified" else "open", ",".join(r["cube"]),
                    " ".join(str(literal(t)) for t in r["cube"]), r["formula_sha256"]))
    print("all digests regenerated: 19045 cubes, 18760 closed, 285 open;", dict(by), dict(count))
    print("seed of the order:", SEED)
    for name in LOGS:
        print(sha((o.inputs / "public" / name).read_bytes()), name)
    print("rows of the public logs:", len(public), dict(collections.Counter(v[2] for v in public.values())))
    for name in ("leaves.tsv", "cubes.tsv"):
        print(sha((o.out / name).read_bytes()), name)

if __name__ == "__main__":
    main()
