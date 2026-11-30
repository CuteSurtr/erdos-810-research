"""Rebuild the real-plane obstruction and its corollaries from the recorded Lean formulas."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from select_lrat_core import restrict

HERE = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = STANDARD | {"Lean.ofReduceBool", "Lean.trustCompiler"}
RESULTS = [
    "SharpPlanarObstruction.checked", "SharpPlanarObstruction.minimal_bound",
    "SharpPlanarObstruction.sharp", "SharpPlanarObstruction.small_obstruction",
    "SharpPlanarObstruction.ten_point_test", "SharpPlanarObstruction.common_vertices",
    "SharpPlanarObstruction.transversal", "SharpPlanarObstruction.cup_extension",
    "PlanarTenWitness.minimal_witness", "PlanarLocalDeletion.plane_local_deletion",
    "ConvexBoundaryChains.split_chains", "PlanarSmallCups.small_cup_delta",
    "PlanarSmallCups.weak_delta_through_twice",
]

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(4 << 20), b""):
            h.update(block)
    return h.hexdigest()

def check_solver(command, message):
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 20 or message not in result.stdout:
        raise RuntimeError(f"{command[0]} exited {result.returncode}\n{result.stdout[-1200:]!r}")

class LeanModules:
    def __init__(self, project, lake, work, deps):
        self.project, self.work = project.resolve(), work
        subprocess.run([lake, "build", *deps], cwd=self.project, check=True)
        self.lean = Path(subprocess.check_output([lake, "env", "which", "lean"], cwd=self.project, text=True).strip())
        path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=self.project, text=True).strip()
        self.env = dict(os.environ, LEAN_NUM_THREADS="1",
                        LEAN_PATH=os.pathsep.join([str(work), *(str((self.project/p).resolve()) for p in path.split(os.pathsep) if p)]))
        self.theorems = {}

    def build(self, name, folder=None, allowed=NATIVE):
        folder = folder or self.work
        source = folder / (name + ".lean")
        file = source.with_suffix(".olean")
        names = set(re.findall(r"^#print axioms ([\w.]+)$", source.read_text(), re.M))
        result = subprocess.run([self.lean, "-j1", "-s", "65536", "-M", "14000", "-DwarningAsError=true",
                                 "--root=" + str(folder), "-o", file, source],
                                cwd=self.project, env=self.env, capture_output=True, text=True)
        if result.returncode or result.stderr.strip():
            raise RuntimeError(f"Lean failed on {name}\n{result.stdout[-2600:]}\n{result.stderr[-1300:]}")
        found = {n: set(a.strip() for a in axes.split(",") if a.strip()) for n, axes in
                 re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", result.stdout)}
        if set(found) != names or any(not axes <= allowed for axes in found.values()):
            raise ValueError(f"Unexpected theorems or assumptions in {name}: {found}")
        for n, axes in found.items():
            if n in self.theorems and self.theorems[n] != axes:
                raise ValueError(f"Independent import changed the assumptions of {n}")
            self.theorems[n] = axes
        if folder != self.work:
            os.replace(file, self.work / file.name)
        return found

class Build(LeanModules):
    def __init__(self, project, tools, lake, work):
        self.project, self.work = project.resolve(), work
        self.reference = json.loads((HERE / "cases.json").read_bytes())
        self.tools = {}
        for name in ("cadical", "lrat-trim"):
            executable = tools / name if tools else shutil.which(name)
            if not executable or not os.access(executable, os.X_OK):
                raise FileNotFoundError(f"Missing {name}. Supply its directory with --tool-dir.")
            self.tools[name] = Path(executable).resolve()
        if (self.project / "lean-toolchain").read_text().strip() != self.reference["toolchain"]:
            raise ValueError("The checkout has a different Lean toolchain")
        for name, digest in self.reference["geometry"].items():
            if sha(self.project / (name.replace(".", "/") + ".lean")) != digest:
                raise ValueError(f"The geometric dependency {name} differs from the proof inputs")
        deps = ["ErdosSzekeres.OrientationConvexity", "ErdosSzekeres.OrientationPackets",
                "ErdosSzekeres.OrientationObstructions", "ErdosSzekeres.Omission.ProjectiveTransfer",
                "ErdosSzekeres.Suk.FourPoint", "ErdosSzekeres.LowerBound.Defs",
                "ErdosSzekeres.Omission.PlanarChains"]
        super().__init__(self.project, lake, work, deps)
        for f in HERE.glob("*.lean"):
            shutil.copyfile(f, work / f.name)
        shutil.copyfile(HERE.parent / "PolygonTransversals.lean", work / "PolygonTransversals.lean")

    def formula(self, writer, n, output):
        subprocess.run([self.lean, "-j1", "-s", "65536", "-DwarningAsError=true", "--run",
                        self.work / (writer + ".lean"), str(n), output],
                       cwd=self.project, env=self.env, check=True)

    def initial(self):
        for mod in ("PolygonTransversals", "TenPointReduction", "TenPointPlane", "SmallDeletion", "SmallDeletionPlane"):
            self.build(mod, allowed=STANDARD)
        for row in self.reference["small"]:
            n = row["points"]
            cnf = self.work / f"case{n}.cnf"
            lrat = self.work / f"case{n}.lrat"
            self.formula("WriteSmallDeletion", n, cnf)
            packed = HERE / (lrat.name + ".gz")
            lrat.write_bytes(gzip.decompress(packed.read_bytes()))
            if (sha(cnf), sha(lrat), sha(packed)) != (row["cnf_sha256"], row["lrat_sha256"], row["stored_sha256"]):
                raise ValueError(f"Initial planar proof differs at size {n}")
            check_solver([self.tools["lrat-trim"], "-S", cnf, lrat], b"s VERIFIED")
        self.build("SmallDeletionProofs")

    def finite(self, family, row):
        n = row["n"]
        with tempfile.TemporaryDirectory(dir=self.work) as tmp:
            folder = Path(tmp)
            formula, raw, trimmed = (folder / f for f in ("full.cnf", "raw.lrat", "trimmed.lrat"))
            self.formula("Write" + family + "System", n, formula)
            check_solver([self.tools["cadical"], "-q", "--lrat", "--binary=false", formula, raw], b"s UNSATISFIABLE")
            check_solver([self.tools["lrat-trim"], "-a", formula, raw, trimmed], b"s VERIFIED")
            count, added = restrict(formula, trimmed, folder)
            core = folder / "core.lrat"
            check_solver([self.tools["lrat-trim"], "-S", folder / "core.cnf", core], b"s VERIFIED")
            recovered = dict(n=n, cnf_sha256=sha(formula), raw_sha256=sha(raw), trimmed_sha256=sha(trimmed),
                             positions_sha256=sha(folder/"positions.txt"), selected_lrat_sha256=sha(core),
                             selected_lrat_bytes=core.stat().st_size, initial_used=count, derived=added)
            if recovered != row:
                raise ValueError(f"The {family} size-{n} refutation differs from its reference")
            module = f"{family}Size{n}"
            extra = "open DeletionSystems (positions derivation)\n" if family == "Triple" else ""
            text = f"""import Check{family}System
open Std.Sat {family}Systems
{extra}namespace {module}
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem no_model : CNF.Unsat (formula {n}) := by
  apply checked {n} (positions (include_str "positions.txt")) (derivation (include_str "core.lrat"))
  native_decide
end {module}
assert_no_sorry {module}.no_model
#print axioms {module}.no_model
"""
            (folder / (module + ".lean")).write_text(text)
            self.build(module, folder)
            print(f"Lean checked {family} at size {n}", flush=True)

    def verify(self):
        self.initial()
        for mod in ("DeletionSystems", "DeletionSystemPlane", "CheckDeletionSystem"):
            self.build(mod, allowed=STANDARD)
        for family, sizes in (("Deletion", range(9, 17)), ("Triple", range(11, 19))):
            rows = self.reference[family]
            if [r["n"] for r in rows] != list(sizes):
                raise ValueError(f"Incomplete finite cardinalities for {family}")
            if family == "Triple":
                for name in ("PlanarLocalDeletion", "PlanarOmissionBound", "TripleSystems", "PlanarTripleSystems",
                             "TwoDeletions", "PlanarTenWitness", "PlanarTransversals", "SharpPlanarCertificate",
                             "CheckTripleSystem"):
                    self.build(name)
            for row in rows:
                self.finite(family, row)
        for name in ("SharpPlanarObstruction", "PlanarCupExtension", "SharpCupExtension"):
            self.build(name)
        for name in ("PlanarBoundaryChains", "PlanarSmallCups"):
            self.build(name, allowed=STANDARD)
        self.build("WeakDeltaTwice")
        audit = self.work / "ReimportSharpObstruction.lean"
        audit.write_text("import WeakDeltaTwice\n" + "".join(
            f"assert_no_sorry {n}\n#print axioms {n}\n" for n in RESULTS))
        if set(self.build(audit.stem)) != set(RESULTS):
            raise ValueError("Missing final imported theorem")
        print("Lean reimported the sharp ten-point bound, integer witness, deletion theorems and weak D(5,n) through 2n.", flush=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--es-project", required=True, type=Path, help="Pinned Erdős–Szekeres Lean checkout")
    p.add_argument("--tool-dir", type=Path, help="Directory with cadical and lrat-trim, otherwise use PATH")
    p.add_argument("--lake", default="lake", help="Lake executable that selects the checkout's Lean 4.24.0")
    p.add_argument("--scratch", type=Path, help="Parent for temporary proof and object files")
    args = p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        Build(args.es_project, args.tool_dir, args.lake, Path(tmp).resolve()).verify()

if __name__ == "__main__":
    main()
