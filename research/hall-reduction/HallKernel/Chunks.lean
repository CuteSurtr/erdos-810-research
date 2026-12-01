import HallKernel.LratLoad

/-! # Checking a Boolean test on an initial segment, in chunks

`check_upto name : f below n chunk m` declares the theorem `name : Upto f n`, which says
that the test `f : Nat → Bool` is true on `0, ..., n-1`. The kernel evaluates `f` on `m`
consecutive numbers per auxiliary theorem, so that its caches stay small. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

/-- `f` is true on `j, ..., j+n-1`. -/
noncomputable def allNext (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih j => Bool.rec false (ih (Nat.add j 1)) (f j)) n

theorem allNext_sound {f : Nat → Bool} (n : Nat) : ∀ j, allNext f n j = true →
    ∀ i, j ≤ i → i < j + n → f i = true := by
  induction n with
  | zero => intro j _ i lo hi; omega
  | succ n ih =>
    intro j test i lo hi
    change Bool.rec (motive := fun _ => Bool) false (allNext f n (j + 1)) (f j) = true at test
    cases first : f j with
    | false => rw [first] at test; cases test
    | true =>
      rw [first] at test
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact first
      · exact ih (j + 1) test i lt (by omega)

/-- `f` is true on `0, ..., b-1`. -/
def Upto (f : Nat → Bool) (b : Nat) : Prop := ∀ i, i < b → f i = true

theorem Upto.start (f : Nat → Bool) : Upto f 0 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem Upto.extend {f : Nat → Bool} {b : Nat} (before : Upto f b) (n : Nat)
    (more : allNext f n b = true) : Upto f (b + n) := by
  intro i hi
  rcases Nat.lt_or_ge i b with lt | ge
  · exact before i lt
  · exact allNext_sound n b more i ge hi

open Lean Elab Command Term

elab "check_upto " id:ident " : " f:term " below " total:num " chunk " size:num : command => do
  let name := (← getCurrNamespace) ++ id.getId
  let type := Expr.forallE `i (mkConst ``Nat) (mkConst ``Bool) .default
  let f ← liftTermElabM do
    let e ← elabTermEnsuringType f (some type)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let n := total.getNat
  let mut proof := mkApp (mkConst ``Upto.start) f
  let mut lo := 0
  let mut part := 0
  while lo < n do
    let m := min size.getNat (n - lo)
    let thm := name ++ Name.mkSimple s!"part_{part}"
    let t0 ← IO.monoMsNow
    Lrat.declareTheorem thm
      (Lrat.isTrue (mkApp3 (mkConst ``allNext) f (mkRawNatLit m) (mkRawNatLit lo))) Lrat.reflTrue
    let t1 ← IO.monoMsNow
    Lrat.progress s!"{name} part {part}: {lo}..{lo+m-1}, {t1-t0} ms"
    proof := mkAppN (mkConst ``Upto.extend) #[f, mkRawNatLit lo, proof, mkRawNatLit m, mkConst thm]
    lo := lo + m
    part := part + 1
  Lrat.declareTheorem name (mkApp2 (mkConst ``Upto) f (mkRawNatLit n)) proof

end Erdos810.HallKernel
