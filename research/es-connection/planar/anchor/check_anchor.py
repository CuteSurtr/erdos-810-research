"""Check the real-plane properties and all 1,024 extensions of the seventeen-point cup."""
import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from certificates import generate

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check import LeanModules, sha

GEOMETRY = ("ErdosSzekeres.OrientationConvexity", "ErdosSzekeres.OrientationObstructions")
MODULES = ("AnchorInput", "AnchorCoordinates", "AnchorCandidates", "AnchorBits", "AnchorPositive",
           "AnchorBitTables", "AnchorCheckedFamilies", "AnchorEnumerations", "VerifiedAnchor")
RESULTS = ("general_position", "shape_counts", "repair_counts", "avoids", "right_ending_cup",
           "anchor_cup", "right_ending_cap", "weak_repair", "no_single_repair", "heptagon_counts",
           "extension_counts")


def check_anchor(project, lake, work):
    reference = json.loads((HERE.parent / "cases.json").read_bytes())
    if (project / "lean-toolchain").read_text().strip() != reference["toolchain"]:
        raise ValueError("The checkout uses a different Lean toolchain")
    for name, expected in reference["geometry"].items():
        if sha(project / (name.replace(".", "/") + ".lean")) != expected:
            raise ValueError(f"The geometric input {name} differs from the recorded source")
    example = HERE.parents[1] / "octagon-anchor.json"
    table_counts = generate(json.loads(example.read_bytes()), work)
    for source in HERE.glob("*.lean"):
        shutil.copyfile(source, work / source.name)
    compiler = LeanModules(project, lake, work, [*GEOMETRY, "Mathlib.Combinatorics.Colex"])
    for name in MODULES:
        compiler.build(name)
    fullnames = {"OctagonAnchor." + n for n in RESULTS}
    audit = work / "ReadOctagonAnchor.lean"
    audit.write_text("import VerifiedAnchor\n" + "".join(
        f"assert_no_sorry {n}\n#print axioms {n}\n" for n in sorted(fullnames)))
    found = compiler.build(audit.stem)
    if set(found) != fullnames:
        raise ValueError("The imported anchor results differ from the expected declarations")
    return dict(completed=datetime.now().astimezone().isoformat(timespec="seconds"),
                coordinate_sha256=sha(example), toolchain=reference["toolchain"], geometric_sources="planar/cases.json",
                point_count=17, subset_masks=131072, exterior_extensions=1024, table_counts=table_counts,
                heptagons=55, exterior_heptagons=10, hitting_pairs=25, valid_repairs_by_added_size=[0,0,17,34,16,3,0,0,0,0,0],
                source_sha256={f.name:sha(f) for f in sorted(HERE.iterdir()) if f.suffix in (".lean",".py")},
                generated_sha256={f.name:sha(f) for f in sorted(work.iterdir())
                                  if f.suffix==".txt" or f.stem in ("AnchorInput","AnchorCandidates","AnchorBitTables") and f.suffix==".lean"},
                axioms={n:sorted(v) for n,v in found.items()}, independent_import_sha256=sha(audit.with_suffix(".olean")))


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--es-project", type=Path, required=True)
    arg.add_argument("--lake", default="lake")
    arg.add_argument("--scratch", type=Path)
    arg.add_argument("--receipt", type=Path)
    args = arg.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        record = check_anchor(args.es_project.resolve(),args.lake,Path(tmp).resolve())
    if args.receipt:
        with tempfile.NamedTemporaryFile("w", dir=args.receipt.parent, delete=False) as fp:
            json.dump(record, fp, indent=2)
            fp.write("\n")
            fp.flush()
            os.fsync(fp.fileno())
            staged = Path(fp.name)
        os.replace(staged, args.receipt)
    print("Lean independently imported the seventeen-point octagon example and its exact repair counts.")

if __name__ == "__main__":
    main()
