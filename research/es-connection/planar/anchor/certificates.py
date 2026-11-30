"""Generate finite witnesses from the integer coordinates of the octagon example."""
from itertools import combinations
from pathlib import Path


KINDS = (("gon7", 7, 4, 51), ("gon8", 8, 4, 51), ("cap4", 4, 3, 50),
         ("cap5", 5, 3, 50), ("cup7", 7, 3, 49))


def mask(points):
    return sum(1 << i for i in points)


def lean_set(ids):
    return "{" + ",".join(map(str, ids)) + "}"


def write_input(record, folder):
    points = record["points"]
    if len(points) != 17 or any(len(p) != 2 or not all(type(x) is int for x in p) for p in points):
        raise ValueError("Expected seventeen integer coordinate pairs")
    if any(a[0] >= b[0] for a, b in zip(points, points[1:])):
        raise ValueError("The indices must be in strictly increasing horizontal order")
    for field in ("right_ending_cup", "repair"):
        ids = record[field]
        if any(type(i) is not int or i not in range(17) for i in ids) or len(ids) != len(set(ids)):
            raise ValueError(f"Invalid point indices in {field}")
    coords = ",".join(f"![{x},{y}]" for x, y in points)
    lines = ["import Mathlib.Data.Fin.VecNotation", "import Mathlib.Data.Finset.Basic",
             "namespace OctagonAnchor", f"def coords : Fin 17 → Fin 2 → ℤ := ![{coords}]",
             "def anchorIndices : Finset (Fin 17) := " + lean_set(record["right_ending_cup"]),
             "def repairIndices : Finset (Fin 17) := " + lean_set(record["repair"]), "end OctagonAnchor"]
    (folder / "AnchorInput.lean").write_text("\n".join(lines) + "\n")


def small_labels(points):
    def cross(i, j, k):
        (a, b), (c, d), (e, f) = (points[x] for x in (i, j, k))
        return (c-a)*(f-b) - (d-b)*(e-a)

    def hull_chain(seq):
        chain = []
        for i in seq:
            while len(chain) >= 2 and cross(chain[-2], chain[-1], i) <= 0:
                chain.pop()
            chain.append(i)
        return chain

    labels = bytearray(b"0" * (1 << len(points)))
    for q in combinations(range(len(points)), 3):
        turn = cross(*q)
        if not turn:
            raise ValueError("Collinear input triple")
        labels[mask(q)] = 49 if turn > 0 else 50
    for q in combinations(range(len(points)), 4):
        if len(hull_chain(q)) + len(hull_chain(reversed(q))) - 2 == 4:
            labels[mask(q)] = 51
    return labels


def generate(record, folder):
    write_input(record, folder)
    labels = small_labels(record["points"])
    (folder / "Small table.txt").write_bytes(labels)
    sets = ["import AnchorCoordinates", "namespace OctagonAnchor"]
    bits = ["import AnchorCandidates", "namespace OctagonAnchor"]
    counts = {}
    for name, size, arity, tag in KINDS:
        certificates = bytearray(b"A" * (4 * len(labels)))
        positives = []
        for s in combinations(range(len(record["points"])), size):
            for q in combinations(s, arity):
                witness = mask(q)
                if labels[witness] != tag:
                    offset = 4 * mask(s)
                    for j in range(4):
                        certificates[offset+j] = 65 + ((witness >> (5*j)) & 31)
                    break
            else:
                positives.append(s)
        items = ",\n  ".join("(" + lean_set(s) + " : Finset I)" for s in positives)
        sets.append(f"def {name} : Finset (Finset I) := ([{items}] : List (Finset I)).toFinset")
        filename = name + "Bits.txt"
        (folder / filename).write_bytes(certificates)
        bits.append(f'def {name}Bits := (include_str "{filename}").toUTF8')
        counts[name] = len(positives)
    for mod, lines in (("AnchorCandidates", sets), ("AnchorBitTables", bits)):
        (folder / (mod + ".lean")).write_text("\n".join([*lines, "end OctagonAnchor", ""]))
    return counts
