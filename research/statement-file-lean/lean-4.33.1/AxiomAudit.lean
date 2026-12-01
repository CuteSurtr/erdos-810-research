import Lean

/-! Axiom audit of whole modules. `#audit_module M` goes through every constant that the imported
module `M` declares (private and auxiliary ones included) and prints, for each theorem, the axioms
its proof uses, in the wording of `#print axioms`. Definitions, axioms and opaque constants that use
any other axiom are listed too. `#list_sorry M` prints the theorems of `M` whose proofs use
`sorryAx`, with their statements as elaborated and their source positions. -/

open Lean Elab Command

def axiomLine (n : Name) (ax : Array Name) : String :=
  if ax.isEmpty then s!"'{n}' does not depend on any axioms"
  else s!"'{n}' depends on axioms: {(ax.qsort Name.lt).toList}"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- All constants that the imported module `m` declares, sorted by name. -/
def constantsOf (env : Environment) (m : Name) : Option (Array Name) := do
  let idx ← env.getModuleIdx? m
  let a := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    if env.getModuleIdxFor? n == some idx then acc.push n else acc
  return a.qsort fun x y => x.toString < y.toString

elab "#audit_module " m:ident : command => do
  let env ← getEnv
  let some names := constantsOf env m.getId | throwError "module {m.getId} is not imported"
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut lines : Array String := #[s!"MODULE {m.getId}: {names.size} constants"]
  let mut nThm := 0; let mut nStd := 0; let mut nNone := 0; let mut nOther := 0; let mut nAx := 0
  let mut nDef := 0; let mut defOther := 0; let mut nSorry := 0
  for n in names do
    let some ci := env.find? n | continue
    let ax ← liftCoreM <| collectAxioms n
    let ok := ax.all (std.contains ·)
    match ci with
    | .thmInfo _ =>
      nThm := nThm + 1
      if ax.isEmpty then nNone := nNone + 1
      if ok then nStd := nStd + 1 else nOther := nOther + 1
      if ax.contains ``sorryAx then nSorry := nSorry + 1
      lines := lines.push (axiomLine n ax)
    | .axiomInfo _ => nAx := nAx + 1; lines := lines.push s!"AXIOM DECLARED: {n}"
    | _ =>
      nDef := nDef + 1
      unless ok do
        defOther := defOther + 1
        lines := lines.push s!"NON-THEOREM ({kindOf ci}) {axiomLine n ax}"
  lines := lines.push s!"SUMMARY {m.getId}: theorems {nThm}, of these without axioms {nNone}, with only propext/Classical.choice/Quot.sound (or none) {nStd}, with any other axiom {nOther} (sorryAx in {nSorry}); other constants {nDef}, of these with any other axiom {defOther}; axiom declarations {nAx}"
  logInfo ("\n".intercalate lines.toList)

elab "#list_sorry " m:ident : command => do
  let env ← getEnv
  let some names := constantsOf env m.getId | throwError "module {m.getId} is not imported"
  let mut msg : MessageData := m!"declarations of {m.getId} that use sorryAx:"
  let mut k : Nat := 0
  for n in names do
    let some ci := env.find? n | continue
    let ax ← liftCoreM <| collectAxioms n
    if ax.contains ``sorryAx then
      k := k + 1
      let pos ← liftCoreM <| findDeclarationRanges? n
      let line := match pos with | some r => s!"line {r.selectionRange.pos.line}" | none => "no position"
      let inType := (ci.type.getUsedConstants.contains ``sorryAx)
      msg := msg ++ m!"\n\n{k}. {n} ({kindOf ci}, {line}; sorryAx in the statement itself: {inType})\n{ci.type}"
  logInfo (msg ++ m!"\n\nTOTAL {k}")

/-! Controls: the audit must report `sorryAx`, a declared axiom and native evaluation. -/
namespace AxiomAuditControl
theorem usesSorry : 1 + 1 = 2 := by sorry
axiom declared : 2 + 2 = 4
theorem usesDeclared : 2 + 2 = 4 := declared
theorem usesNative : 10 ^ 3 = 1000 := by native_decide
theorem usesNothing : 1 = 1 := rfl
end AxiomAuditControl
