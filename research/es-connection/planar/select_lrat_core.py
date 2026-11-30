"""Restrict a historical LRAT derivation to the initial clauses named in its hints."""
from pathlib import Path

def restrict(formula, exported, destination):
    used=set()
    additions=[]
    with formula.open("rb") as source:
        header=next(line for line in source if line.startswith(b"p cnf ")).split()
    variables, total=map(int,header[2:])
    with exported.open("rb") as stream:
        for line in stream:
            fields=line.split(None,2)
            if not fields or fields[0]==b"c":
                continue
            if fields[1]==b"d":
                # Deletions are replayed in the second pass after clause numbering is known.
                continue
            numbers=list(map(int,line.split()))
            split=numbers.index(0,1)
            if numbers[-1]!=0:
                raise ValueError("Unterminated LRAT addition")
            for n in numbers[split+1:-1]:
                if 0<abs(n)<=total:
                    used.add(abs(n))
            additions.append(numbers[0])
    ordered=sorted(used)
    mapping={old:i for i,old in enumerate(ordered,1)}
    for old in additions:
        if old in mapping or old<=total:
            raise ValueError("Duplicate derived clause ID")
        mapping[old]=len(mapping)+1
    core=destination/"core.cnf"
    with formula.open("rb") as source,core.open("wb") as out:
        out.write(f"p cnf {variables} {len(ordered)}\n".encode())
        i=0
        for line in source:
            if not line.strip() or line.startswith((b"p",b"c")):
                continue
            i+=1
            if i in used:
                out.write(line)
        if i!=total:
            raise ValueError("The DIMACS clause count differs from its header")
    lrat=destination/"core.lrat"
    with exported.open("rb") as stream, lrat.open("wb") as out:
        last=len(ordered)
        for line in stream:
            fields=line.split(None,2)
            if not fields or fields[0]==b"c":
                continue
            if fields[1]==b"d":
                remove=[mapping[k] for k in map(int,fields[2].split()) if k in mapping]
                if remove:
                    out.write((f"{last} d "+" ".join(map(str,remove))+" 0\n").encode())
                continue
            ns=list(map(int,line.split()))
            split=ns.index(0,1)
            hints=[mapping[abs(k)] if k>0 else -mapping[-k] for k in ns[split+1:-1]]
            last=mapping[ns[0]]
            out.write((" ".join(map(str,[last,*ns[1:split+1],*hints,0]))+"\n").encode())
    (destination/"positions.txt").write_text(" ".join(str(i-1) for i in ordered))
    return len(ordered),len(additions)
