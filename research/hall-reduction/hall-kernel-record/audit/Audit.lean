import Lean

/-!
# Axiom audit of a list of compiled modules

Usage:  lean --run Audit.lean MODULES.txt THEOREMS.tsv SUMMARY.tsv

`MODULES.txt` holds one module name per line. All of them are imported into one
environment (the .olean files are found through LEAN_PATH) and every theorem entry, that is,
every constant of these modules that is a theorem, is written to THEOREMS.tsv with the columns

  name  module  axioms  kind  origin

* `axioms`  the axioms the entry depends on, sorted, comma separated ("none" if empty)
* `kind`    standard  only propext, Classical.choice, Quot.sound (or none)
            native    Lean.ofReduceBool or Lean.trustCompiler occurs, and nothing else
                      outside the standard three
            other     anything else (sorryAx, a declared axiom, ...)
* `origin`  source    the declaration has a source position and is public
            private   the declaration has a source position and is private
            auto      made by the elaborator (equation lemmas, match lemmas, _proof_n, ...)

Most entries are of the last kind: the number of theorem entries is not the number of theorems
that are written in the sources. The printed line gives the three numbers (public, private,
generated).

SUMMARY.tsv has one line for each module:  module, number of theorem entries, standard, native,
other, number of axiom declarations, number of unsafe or partial declarations (without the
`_unsafe_rec` copies that the compiler makes of recursive functions).

The axiom sets are computed by one memoised search over the constants of the environment
(types and values), the same relation that `#print axioms` follows. `--check N` recomputes
the set of every N-th entry with `Lean.CollectAxioms` and compares.
-/

open Lean

namespace AxiomAudit

/-- Inductive types, their constructors and mutual companions refer to each other, so they
share one node of the dependency graph. -/
def node (env : Environment) (c : Name) : Name :=
  match env.find? c with
  | some (.inductInfo v) => v.all.headD v.name
  | some (.ctorInfo v) =>
    match env.find? v.induct with
    | some (.inductInfo w) => w.all.headD w.name
    | _ => v.induct
  | _ => c

/-- The nodes that a node refers to. -/
def dependencies (env : Environment) (c : Name) : Array Name := Id.run do
  let mut out : NameSet := {}
  let put (s : NameSet) (e : Expr) : NameSet :=
    e.foldConsts s fun d s => let k := node env d; if k == c then s else s.insert k
  match env.find? c with
  | some (.axiomInfo v) => out := put out v.type
  | some (.defnInfo v) => out := put (put out v.type) v.value
  | some (.thmInfo v) => out := put (put out v.type) v.value
  | some (.opaqueInfo v) => out := put (put out v.type) v.value
  | some (.quotInfo _) => pure ()
  | some (.recInfo v) => out := put out v.type
  | some (.ctorInfo v) => out := put out v.type
  | some (.inductInfo v) =>
    for i in v.all do
      if let some (.inductInfo w) := env.find? i then
        out := put out w.type
        for k in w.ctors do
          if let some (.ctorInfo u) := env.find? k then out := put out u.type
  | none => pure ()
  return out.toArray

structure State where
  mask : Std.HashMap Name Nat := {}
  axioms : Array Name := #[]

/-- Depth-first search with an explicit stack; every finished node gets the set of axioms
below it, as a bit mask. -/
partial def visit (env : Environment) (root : Name) (st : State) : Except String State := do
  let mut st := st
  let start := node env root
  if st.mask.contains start then return st
  let mut stack : Array (Name × Array Name × Nat × Nat) := #[]
  let mut active : NameSet := {}
  stack := stack.push (start, dependencies env start, 0, 0)
  active := active.insert start
  while !stack.isEmpty do
    let (c, deps, i, acc) := stack.back!
    if h : i < deps.size then
      let d := deps[i]
      match st.mask[d]? with
      | some m => stack := stack.set! (stack.size-1) (c, deps, i+1, acc ||| m)
      | none =>
        if active.contains d then throw s!"cycle through {d}"
        active := active.insert d
        stack := stack.push (d, dependencies env d, 0, 0)
    else
      let mut acc := acc
      if let some (.axiomInfo _) := env.find? c then
        acc := acc ||| (1 <<< st.axioms.size)
        st := { st with axioms := st.axioms.push c }
      st := { st with mask := st.mask.insert c acc }
      active := active.erase c
      stack := stack.pop
  return st

def axiomsOf (env : Environment) (st : State) (c : Name) : Array Name :=
  let m := st.mask.getD (node env c) 0
  let all := (Array.range st.axioms.size).filter (fun i => m.testBit i)
  (all.map (fun i => st.axioms[i]!)).qsort (fun a b => a.toString < b.toString)

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
def native : List Name := [``Lean.ofReduceBool, ``Lean.trustCompiler]

def kind (axs : Array Name) : String :=
  if axs.all (standard.contains ·) then "standard"
  else if axs.all (fun a => standard.contains a || native.contains a) then "native"
  else "other"

def showAxioms (axs : Array Name) : String :=
  if axs.isEmpty then "none" else ",".intercalate (axs.toList.map toString)

def origin (env : Environment) (c : Name) : String :=
  if (declRangeExt.find? env c).isSome then
    (if isPrivateName c then "private" else "source")
  else "auto"

/-- A private name is written as `private module:name`. -/
def showName (c : Name) : String :=
  match privateToUserName? c with
  | some u => s!"private:{u}"
  | none => toString c

end AxiomAudit

open AxiomAudit in
unsafe def main (args : List String) : IO UInt32 := do
  let (args, every) := match args with
    | "--check" :: n :: rest => (rest, n.toNat!)
    | _ => (args, 0)
  let [list, out, sums] := args
    | IO.eprintln "usage: lean --run Audit.lean [--check N] MODULES.txt THEOREMS.tsv SUMMARY.tsv"; return 2
  initSearchPath (← getBuildDir)
  let names := ((← IO.FS.lines list).map (·.trim)).filter (fun s => !s.isEmpty && !s.startsWith "#")
  let modules := names.map (·.toName)
  let env ← importModules (modules.map (fun m => { module := m })) {} (trustLevel := 0)
  let wanted : NameSet := modules.foldl (·.insert ·) {}
  let mut st : State := {}
  let mut rows : Array String := #[]
  let mut sum : Array String := #["module\ttheorem_entries\tstandard\tnative\tother\taxiom_declarations\tunsafe_or_partial"]
  let mut seen := 0
  let mut checked := 0
  let mut total := 0
  let mut totals := (0,0,0)
  let mut origins := (0,0,0)
  let mut nativeOrigins := (0,0,0)
  let mut declared : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless wanted.contains m do continue
    let mut counts := (0,0,0)
    let mut axdecls := 0
    let mut bad := 0
    let consts := env.header.moduleData[i]!.constants
    for c in consts do
      if (c.isUnsafe || c.isPartial) && !(c.name matches .str _ "_unsafe_rec") then bad := bad+1
      match c with
      | .axiomInfo v => axdecls := axdecls+1; declared := declared.push v.name
      | .thmInfo v =>
        match visit env v.name st with
        | .error e => throw (IO.userError e)
        | .ok s => st := s
        let axs := axiomsOf env st v.name
        let k := kind axs
        let (a,b,d) := counts
        counts := match k with | "standard" => (a+1,b,d) | "native" => (a,b+1,d) | _ => (a,b,d+1)
        let o := origin env v.name
        let add := fun (p, q, r) => match o with
          | "source" => (p+1,q,r) | "private" => (p,q+1,r) | _ => (p,q,r+1)
        origins := add origins
        if k == "native" then nativeOrigins := add nativeOrigins
        rows := rows.push s!"{showName v.name}\t{m}\t{showAxioms axs}\t{k}\t{o}"
        seen := seen+1
        if every ≠ 0 && seen % every = 0 then
          let (_, s) := ((CollectAxioms.collect v.name).run env).run {}
          let direct := s.axioms.qsort (fun a b => a.toString < b.toString)
          if direct ≠ axs then
            throw (IO.userError s!"{v.name}: memo {axs} differs from CollectAxioms {direct}")
          checked := checked+1
      | _ => pure ()
    let (a,b,d) := counts
    let (x,y,z) := totals
    totals := (x+a,y+b,z+d)
    total := total+a+b+d
    sum := sum.push s!"{m}\t{a+b+d}\t{a}\t{b}\t{d}\t{axdecls}\t{bad}"
  let header := "name\tmodule\taxioms\tkind\torigin"
  IO.FS.writeFile out ("\n".intercalate (header :: (rows.qsort (· < ·)).toList) ++ "\n")
  IO.FS.writeFile sums ("\n".intercalate sum.toList ++ "\n")
  let (x,y,z) := totals
  IO.println s!"Lean {Lean.versionString}"
  let (p,q,r) := origins
  IO.println s!"{modules.size} modules, {total} theorem entries ({p} public, {q} private, {r} generated): {x} standard, {y} native, {z} other"
  if y > 0 then
    let (p,q,r) := nativeOrigins
    IO.println s!"native entries: {p} public, {q} private, {r} generated"
  IO.println s!"axioms met: {showAxioms (st.axioms.qsort (fun a b => a.toString < b.toString))}"
  IO.println s!"axioms declared in these modules: {showAxioms declared}"
  IO.println s!"{checked} sets recomputed with CollectAxioms, all equal"
  return 0
