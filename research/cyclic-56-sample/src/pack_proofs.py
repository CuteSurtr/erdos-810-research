#!/usr/bin/env python3
"""Write the proofs of selected leaves as NNNNN.drat.xz / NNNNN.lrat.xz (the layout that certify56.py --proofs reads) and
put them into tar files of at most LIMIT MB.  Every proof is compared with the SHA-256 of the leaf table before and after packing.

Preset 3 does not reproduce four members of the tar files of this package byte for byte: 00854 and 09068 match preset 4, 07855 and
14766 have a dictionary of 16 MiB.  Their unpacked proofs have the recorded SHA-256.

usage: pack_proofs.py --base base.cnf --table leaves.tsv --select CLASS:FIRST-LAST[:STEP] ... --work DIR --out DIR
                      [--archive DIR --coverage DIR --kept DIR] [--limit 90]
"""
import argparse, hashlib, io, lzma, pathlib, tarfile
import certify56 as c

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "table", "work", "out"):
        p.add_argument("--" + name, required=True, type=pathlib.Path)
    for name in ("archive", "coverage", "kept"):
        p.add_argument("--" + name, type=pathlib.Path)
    p.add_argument("--select", action="append", required=True)
    p.add_argument("--limit", type=float, default=90)
    p.add_argument("--prefix", default="proofs")
    p.add_argument("--zstd", default="zstd")
    opt = p.parse_args()
    opt.proofs = None
    opt.work.mkdir(parents=True, exist_ok=True)
    opt.out.mkdir(parents=True, exist_ok=True)
    base = opt.base.read_bytes()
    assert c.sha(base) == c.BASE_SHA
    decode = c.Decoder(base)
    rows = {(r["class"], int(r["rank"])): r for r in c.read_table(opt.table)}
    todo = sorted({int(rows[k, n]["idx"]): rows[k, n] for k, ranks in map(c.selection, opt.select) for n in ranks if (k, n) in rows}.items())
    raw = packed = 0
    tmp = opt.work / "raw.bin"
    for idx, row in todo:
        target = opt.work / ("%05d.%s.xz" % (idx, row["proof_format"].lower()))
        if not target.exists():
            c.write_proof(row, opt, decode, tmp)
            part = target.with_suffix(".part")
            with open(tmp, "rb") as i, lzma.open(part, "wb", preset=3) as o:
                while chunk := i.read(1 << 20):
                    o.write(chunk)
            part.rename(target)
        h, n = hashlib.sha256(), 0
        with lzma.open(target) as f:
            while chunk := f.read(1 << 20):
                h.update(chunk); n += len(chunk)
        assert h.hexdigest() == row["proof_sha256"], idx
        raw += n; packed += target.stat().st_size
    tmp.unlink(missing_ok=True)
    parts, size = [[]], 0
    for idx, row in todo:
        f = opt.work / ("%05d.%s.xz" % (idx, row["proof_format"].lower()))
        n = f.stat().st_size + 1536
        if parts[-1] and size + n > opt.limit * 1e6:
            parts.append([]); size = 0
        parts[-1].append(f); size += n
    for k, files in enumerate(parts):
        name = opt.out / ("%s-%02d.tar" % (opt.prefix, k))
        with tarfile.open(name, "w", format=tarfile.USTAR_FORMAT) as t:
            for f in files:
                info = tarfile.TarInfo(f.name)
                info.size, info.mode, info.mtime = f.stat().st_size, 0o644, 0
                with open(f, "rb") as s:
                    t.addfile(info, s)
        print(name.name, len(files), "proofs", name.stat().st_size, "bytes", c.sha_file(name), flush=True)
    print(len(todo), "proofs,", raw, "bytes unpacked,", packed, "bytes packed")

if __name__ == "__main__":
    main()
