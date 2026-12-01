#!/usr/bin/env python3
"""Certify leaf formulas of the cyclic 56-point formula (k = 14) with cake_lpr, one leaf after the other.

A leaf is the base formula (output of "cycenc 56 14 3") with the clause count raised and one unit clause per cube literal.
For every selected row of the leaf table
  1. the leaf CNF is written again from the base formula and the cube; its SHA-256 must be the recorded one,
  2. the stored proof is unpacked; its SHA-256 must be the recorded one,
  3. a DRAT proof is turned into LRAT with drat-trim (untrusted; a stored LRAT proof is used as it is),
  4. cake_lpr reads the FULL leaf CNF and the LRAT file.
Verdicts: CERTIFIED  the standard output of cake_lpr is exactly the line "s VERIFIED UNSAT";
          MISMATCH   a regenerated SHA-256 differs from the record (nothing is checked then);
          REJECTED   cake_lpr ran and reported that the proof or a file is wrong;
          UNKNOWN    anything else (time limit, memory, crash, no stored proof).
One JSON line per leaf is appended to the output file.  On a restart the leaves that are already CERTIFIED there are skipped.

usage: certify56.py --base base.cnf --table leaves.tsv --tools DIR --work DIR --out FILE.jsonl
                    --select CLASS:FIRST-LAST[:STEP] [--select ...]
                    ( --proofs DIR | --archive DIR --coverage DIR --kept DIR )
CLASS is archive, streamed or extra; FIRST-LAST are ranks (the order by SHA-256 of "SEED:formula digest", column rank);
"archive:0-299" are the first 300 ranks, "archive:0-18074" is the whole class.
--proofs     folder with the proofs as NNNNN.drat.xz / NNNNN.lrat.xz (NNNNN = column idx), as in the published package
--archive    folder "Cyclic archive recovery", --coverage folder "Cyclic coverage", --kept folder with the kept gzip proofs
"""
import argparse, csv, gzip, hashlib, json, lzma, os, pathlib, re, shutil, signal, struct, subprocess, sys, time

BASE_SHA = "7a96db2d27407c3b3f971800021e1d2f7c97ec58614e558820ce6256270b09ad"
NV, NC = 23272, 1144581
HEADER = b"p cnf %d %d\n" % (NV, NC)
GOOD = b"s VERIFIED UNSAT\n"
REF = struct.Struct(">8s32sH4Q")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()

def read_table(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def leaf_cnf(base, units):
    return base.replace(HEADER, b"p cnf %d %d\n" % (NV, NC + len(units)), 1) + b"".join(b"%d 0\n" % u for u in units)

class Mismatch(Exception):
    pass

class Unknown(Exception):
    pass

def run(cmd, folder, limit, out):
    """run a command in the folder; returns (exit code or None after the time limit, CPU seconds, wall seconds, peak MB)"""
    t = time.time()
    with open(folder / (out + ".out"), "wb") as o, open(folder / (out + ".err"), "wb") as e:
        p = subprocess.Popen(cmd, cwd=folder, stdin=subprocess.DEVNULL, stdout=o, stderr=e)
        stopped = False
        while True:
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.time() - t > limit and not stopped:
                stopped = True
                os.kill(p.pid, signal.SIGKILL)
            time.sleep(0.02)
        p.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    return None if stopped else p.returncode, round(usage.ru_utime + usage.ru_stime, 3), round(time.time() - t, 3), round(peak)

# ---- stored proofs -------------------------------------------------------------------------------------------------

def put(out, value):
    while value >= 128:
        out.append(128 | (value & 127))
        value >>= 7
    out.append(value)

class Decoder:
    """DRATREF1: binary DRAT with references to clauses of the base formula and to earlier clauses of the proof"""
    def __init__(self, base):
        self.base, self.clauses = base, None
    def prepare(self):
        self.clauses = [None]
        for line in self.base.splitlines():
            if line[:1] in (b"c", b"p") or not line:
                continue
            body = bytearray()
            for l in map(int, line.split()):
                if l:
                    put(body, 2 * abs(l) + (l < 0))
            self.clauses.append(bytes(body))
        assert len(self.clauses) == NC + 1
    @staticmethod
    def end(data, pos):
        """position of the 0 byte that ends the clause: every literal is a varint, so no literal starts with 0"""
        k = data.find(b"\0", pos)
        while k > pos and data[k - 1] & 128:
            k = data.find(b"\0", k + 1)
        assert k >= 0
        return k
    @staticmethod
    def integer(data, pos):
        value = shift = 0
        while True:
            byte = data[pos]
            pos += 1
            value |= (byte & 127) << shift
            if byte < 128:
                return value, pos
            shift += 7
    def __call__(self, plain):
        magic, identity, head, count, n_explicit, n_base, n_refs = REF.unpack_from(plain)
        assert magic == b"DRATREF1" and identity.hex() == BASE_SHA
        assert REF.size + head + count + n_explicit + n_base + n_refs == len(plain)
        if self.clauses is None:
            self.prepare()
        pos = REF.size + head
        actions = plain[pos:pos + count]; pos += count
        explicit = plain[pos:pos + n_explicit]; pos += n_explicit
        base = plain[pos:pos + n_base]; refs = plain[pos + n_base:]
        history, raw = [], bytearray()
        e = b = r = last = 0
        for flag in actions:
            if flag < 2:
                k = self.end(explicit, e)
                body, e = explicit[e:k], k + 1
            elif flag < 4:
                delta, b = self.integer(base, b)
                last += -(delta // 2) - 1 if delta & 1 else delta // 2
                body = self.clauses[last]
            else:
                dist, r = self.integer(refs, r)
                body = history[-dist]
            history.append(body)
            raw.append(100 if flag & 1 else 97)
            raw += body
            raw.append(0)
        assert (e, b, r) == (len(explicit), len(base), len(refs))
        return bytes(raw)

def unpack(data, decode):
    plain = lzma.decompress(data)
    if plain[:8] == b"CYCDRAT1":
        return plain[12 + int.from_bytes(plain[8:12], "big"):]
    if plain[:8] == b"DRATREF1":
        return decode(plain)
    raise Mismatch("unknown container of the stored proof")

def stored_path(row, opt):
    kind, name = row["kind"], row["stored"]
    if opt.proofs:
        return opt.proofs / ("%05d.%s.xz" % (int(row["idx"]), row["proof_format"].lower()))
    if kind.startswith("archive"):
        return opt.archive / (("certificates/%s/%s.drat.gz" if kind.endswith("gz") else "Certificate encoding/objects/%s/%s.xz") % (name[:2], name))
    if kind == "kept-gz":
        return opt.kept / name
    if kind.startswith("streamed"):
        return opt.coverage / "Streamed frontier proofs" / (("Certificates/%s.drat.gz" if kind.endswith("gz") else "Clause encoded certificates/Objects/%s.xz") % name)
    if kind.startswith("extra"):
        return opt.coverage / name
    raise Unknown("no stored proof")

def write_proof(row, opt, decode, target):
    """unpack the stored proof to the target file and compare its SHA-256 with the record"""
    src = stored_path(row, opt)
    if not src.is_file():
        raise Unknown("stored proof is missing")
    if opt.proofs:
        with lzma.open(src) as i, open(target, "wb") as o:
            shutil.copyfileobj(i, o, 1 << 20)
    elif src.suffix == ".zst":
        with open(target, "wb") as o:
            subprocess.run([opt.zstd, "-q", "-d", "-c", str(src)], stdout=o, check=True)
    else:
        data = src.read_bytes()
        if row["kind"] in ("archive-gz", "streamed-gz") and sha(data) != row["stored"]:
            raise Mismatch("SHA-256 of the stored file")
        target.write_bytes(gzip.decompress(data) if src.suffix == ".gz" else unpack(data, decode))
    got = sha_file(target)
    if got != row["proof_sha256"]:
        raise Mismatch("SHA-256 of the stored proof: %s" % got)
    return got

# ---- one leaf ------------------------------------------------------------------------------------------------------

def one(row, base, opt, decode):
    folder = opt.work
    cnf, drat, lrat = folder / "leaf.cnf", folder / "leaf.drat", folder / "leaf.lrat"
    for f in (cnf, drat, lrat):
        f.unlink(missing_ok=True)
    rec = {"idx": int(row["idx"]), "class": row["class"], "rank": int(row["rank"]), "cube": row["cube"], "kind": row["kind"], "verdict": "UNKNOWN"}
    t = time.time()
    try:
        cnf.write_bytes(leaf_cnf(base, [int(x) for x in row["units"].split()]))
        rec["cnf_sha256"] = sha_file(cnf)
        if rec["cnf_sha256"] != row["cnf_sha256"]:
            raise Mismatch("SHA-256 of the leaf formula")
        proof = lrat if row["proof_format"] == "LRAT" else drat
        rec["proof_sha256"] = write_proof(row, opt, decode, proof)
        rec["proof_bytes"] = proof.stat().st_size
        if proof is drat:
            code, rec["drat_trim_cpu"], rec["drat_trim_wall"], rec["drat_trim_mb"] = run(
                [opt.tools / "drat-trim", "leaf.cnf", "leaf.drat", "-L", "leaf.lrat"], folder, opt.limit, "drat-trim")
            lines = [x.strip() for x in (folder / "drat-trim.out").read_bytes().replace(b"\r", b"\n").split(b"\n")]
            rec["drat_trim"] = "s VERIFIED" if b"s VERIFIED" in lines and code == 0 else "NOT VERIFIED (exit %s)" % code
            for x in lines:
                if b"lemmas in core using" in x:
                    rec["core_lemmas"] = int(x.split()[1])
                if b"RAT lemmas in core" in x:
                    rec["rat_lemmas"] = int(x.split()[1])
            if not lrat.is_file() or not lrat.stat().st_size:
                raise Unknown("drat-trim wrote no LRAT file")
        rec["lrat_sha256"], rec["lrat_bytes"] = sha_file(lrat), lrat.stat().st_size
        if row["recorded_lrat_sha256"]:
            rec["lrat_equals_record"] = rec["lrat_sha256"] == row["recorded_lrat_sha256"]
        code, rec["cake_cpu"], rec["cake_wall"], rec["cake_mb"] = run(
            [opt.tools / "cake_lpr", "--CML_HEAP_SIZE=%d" % opt.heap, "--CML_STACK_SIZE=%d" % opt.stack, "leaf.cnf", "leaf.lrat"],
            folder, opt.limit, "cake")
        rec["cake_heap_stack"] = [opt.heap, opt.stack]
        out, err = (folder / "cake.out").read_bytes(), (folder / "cake.err").read_bytes()
        rec["cake_stdout"], rec["cake_stderr"] = out.decode("ascii", "replace")[:300], err.decode("ascii", "replace")[:300]
        # the files that cake_lpr has just read are hashed again
        if sha_file(cnf) != rec["cnf_sha256"] or sha_file(lrat) != rec["lrat_sha256"]:
            raise Unknown("a file changed during the check")
        if out == GOOD:
            rec["verdict"] = "CERTIFIED"
        elif code is None:
            rec["error"] = "time limit"
        elif b"heap" in err.lower() or b"stack" in err.lower() or code < 0:
            rec["error"] = "memory or signal, exit %s" % code
        else:
            rec["verdict"] = "REJECTED"
    except Mismatch as e:
        rec["verdict"], rec["error"] = "MISMATCH", str(e)
    except Unknown as e:
        rec["error"] = str(e)
    except Exception as e:
        rec["error"] = repr(e).replace(str(pathlib.Path.home()), "~")[:300]
    rec["leaf_wall"] = round(time.time() - t, 3)
    rec["leaf_cpu"] = round(sum(os.times()[:4]) - one.cpu, 3)
    one.cpu = sum(os.times()[:4])
    for f in (drat, lrat):
        f.unlink(missing_ok=True)
    return rec
one.cpu = 0.0

def selection(text):
    cls, span, *step = text.split(":")
    first, last = map(int, span.split("-"))
    return cls, range(first, last + 1, int(step[0]) if step else 1)

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "table", "tools", "work", "out"):
        p.add_argument("--" + name, required=True, type=pathlib.Path)
    for name in ("proofs", "archive", "coverage", "kept"):
        p.add_argument("--" + name, type=pathlib.Path)
    p.add_argument("--select", action="append", required=True)
    p.add_argument("--heap", type=int, default=3000, help="MB, cake_lpr --CML_HEAP_SIZE")
    p.add_argument("--stack", type=int, default=600, help="MB, cake_lpr --CML_STACK_SIZE")
    p.add_argument("--limit", type=int, default=3600, help="seconds for one drat-trim or cake_lpr run")
    p.add_argument("--zstd", default="zstd")
    p.add_argument("--stop-after", type=float, help="start no new leaf after this many minutes")
    opt = p.parse_args()
    opt.tools, opt.work = opt.tools.resolve(), opt.work.resolve()
    base = opt.base.read_bytes()
    assert sha(base) == BASE_SHA and base.count(HEADER) == 1
    rows = {(r["class"], int(r["rank"])): r for r in read_table(opt.table)}
    assert len(rows) == 18760
    opt.work.mkdir(parents=True, exist_ok=True)
    done = set()
    if opt.out.exists():
        for line in open(opt.out):
            r = json.loads(line)
            if r["verdict"] == "CERTIFIED":
                done.add(r["idx"])
    decode, start, count = Decoder(base), time.time(), {}
    todo = [rows[c, k] for c, ranks in map(selection, opt.select) for k in ranks if (c, k) in rows]
    todo = [r for r in todo if int(r["idx"]) not in done]
    print("to do:", len(todo), "skipped (already CERTIFIED):", len(done), flush=True)
    one.cpu = sum(os.times()[:4])
    for k, row in enumerate(todo, 1):
        if opt.stop_after and time.time() - start > 60 * opt.stop_after:
            print("stopped by --stop-after", flush=True)
            break
        rec = one(row, base, opt, decode)
        with open(opt.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
            f.flush()
            os.fsync(f.fileno())
        count[rec["verdict"]] = count.get(rec["verdict"], 0) + 1
        if rec["verdict"] != "CERTIFIED" or k % 10 == 0 or k <= 3:
            print(k, "of", len(todo), count, rec["class"], rec["rank"], rec["verdict"], rec.get("error", ""), "wall", rec["leaf_wall"], "cpu", rec["leaf_cpu"], flush=True)
    print("finished this run:", count, flush=True)

if __name__ == "__main__":
    main()
