import CycEnc.Text

/-!
# Splitting into cubes

A refutation of the formula can be put together from refutations of the formula with the unit clauses of cubes, if the
cubes cover every assignment that satisfies the formula.  `textWith n k sym extra` is the text with more clauses at the
end: the same lines, with the larger number of clauses in the `p` line.

`cubes43` are the 3,705 cubes of the refutation for 43 vertices and `k = 11`; that they cover is proved here.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- The unit clauses of a cube. -/
def unitsOf (cube : List (Literal Nat)) : CNF Nat := cube.map fun l => [l]

/-- The clause that excludes a cube. -/
def blocker (cube : List (Literal Nat)) : Cls := cube.map fun l => (l.1, !l.2)

/-- A formula with more clauses at the end. -/
def Formula.extend (f : Formula) (extra : CNF Nat) : Formula := { f with clauses := f.clauses ++ extra }

/-- The text of the formula with more clauses at the end. -/
def textWith (n k sym : Nat) (extra : CNF Nat) : String := ((build n k sym).extend extra).text n

/-- The characters of this text: head, clauses of the formula, additional clauses. -/
theorem textWith_data (n k sym : Nat) (extra : CNF Nat) : (textWith n k sym extra).data =
    header n ((build n k sym).extend extra) ++ (showCNF (formula n k sym) ++ showCNF extra) := by
  rw [textWith, Formula.text, foldl_text]
  show header n _ ++ showCNF ((build n k sym).clauses ++ extra) = _
  rw [showCNF_append]
  rfl

theorem textWith_nil (n k sym : Nat) : textWith n k sym [] = text n k sym := by
  have : (build n k sym).extend [] = build n k sym := by simp [Formula.extend]
  rw [textWith, this, text]

theorem readDimacs_textWith (n k sym : Nat) (extra : CNF Nat) (h : ∀ c ∈ extra, ∀ l ∈ c, l.1 ≠ 0) :
    readDimacs (textWith n k sym extra) = formula n k sym ++ extra := by
  rw [textWith, readDimacs_formula_text]
  · rfl
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact formula_pos n k sym c hc
    · exact h c hc

theorem readDimacs_units (n k sym : Nat) (cube : List (Literal Nat)) (h : ∀ l ∈ cube, l.1 ≠ 0) :
    readDimacs (textWith n k sym (unitsOf cube)) = formula n k sym ++ unitsOf cube := by
  apply readDimacs_textWith
  intro c hc l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp hl]
  exact h m hm

theorem eval_unitsOf (a : Nat → Bool) (cube : List (Literal Nat)) :
    CNF.eval a (unitsOf cube) = true ↔ ∀ l ∈ cube, a l.1 = l.2 := by
  simp [unitsOf, CNF.eval, CNF.Clause.eval]

theorem eval_blocker (a : Nat → Bool) (cube : List (Literal Nat)) :
    CNF.Clause.eval a (blocker cube) = true ↔ ¬ ∀ l ∈ cube, a l.1 = l.2 := by
  induction cube with
  | nil => simp [blocker]
  | cons l cube ih =>
    have e : CNF.Clause.eval a (blocker (l :: cube)) = ((a l.1 == !l.2) || CNF.Clause.eval a (blocker cube)) := rfl
    rw [e, Bool.or_eq_true, ih]
    simp only [List.mem_cons, forall_eq_or_imp, not_and]
    cases a l.1 <;> cases l.2 <;> simp

/-- **Composition.**  If the cubes cover every assignment that satisfies the formula, and the formula is unsatisfiable
under every cube, then the formula is unsatisfiable. -/
theorem unsat_of_cubes {n k sym : Nat} (cubes : List (List (Literal Nat))) (hpos : ∀ c ∈ cubes, ∀ l ∈ c, l.1 ≠ 0)
    (cov : ∀ a, SatAll a (formula n k sym) → ∃ c ∈ cubes, ∀ l ∈ c, a l.1 = l.2)
    (leaf : ∀ c ∈ cubes, CNF.Unsat (readDimacs (textWith n k sym (unitsOf c)))) :
    CNF.Unsat (readDimacs (text n k sym)) := by
  rw [readDimacs_text]
  intro a
  cases h : CNF.eval a (formula n k sym) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨c, hc, hl⟩ := cov a ((eval_eq_true_iff a _).mp h)
    have := leaf c hc a
    rw [readDimacs_units n k sym c (hpos c hc), CNF.eval_append, h, (eval_unitsOf a c).mpr hl] at this
    exact absurd this (by decide)

/-- The same with a refutation of the cover formula (the formula with the negations of all cubes) as a hypothesis. -/
theorem unsat_of_cubes_cover {n k sym : Nat} (cubes : List (List (Literal Nat))) (hpos : ∀ c ∈ cubes, ∀ l ∈ c, l.1 ≠ 0)
    (cover : CNF.Unsat (readDimacs (textWith n k sym (cubes.map blocker))))
    (leaf : ∀ c ∈ cubes, CNF.Unsat (readDimacs (textWith n k sym (unitsOf c)))) :
    CNF.Unsat (readDimacs (text n k sym)) := by
  refine unsat_of_cubes cubes hpos (fun a ha => ?_) leaf
  have hp : ∀ c ∈ cubes.map blocker, ∀ l ∈ c, l.1 ≠ 0 := by
    intro c hc l hl
    obtain ⟨cube, hcube, rfl⟩ := List.mem_map.mp hc
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact hpos cube hcube m hm
  have h := cover a
  rw [readDimacs_textWith n k sym _ hp, CNF.eval_append, (eval_eq_true_iff a _).mpr ha, Bool.true_and] at h
  apply Classical.byContradiction
  intro hno
  have : CNF.eval a (cubes.map blocker) = true := by
    rw [eval_eq_true_iff]
    refine satAll_map fun c hc => (eval_blocker a c).mpr fun hl => hno ⟨c, hc, hl⟩
  rw [this] at h
  exact absurd h (by decide)

/-! ## Presence clauses -/

/-- The clause "if the orbit `d` is present then it has an offset". -/
def presence (n d : Nat) : Cls := neg (P n d) :: (List.range n).map fun g => pos (X n d g)

theorem presence_mem_orbitPart {n d : Nat} (ds : List Nat) : ∀ nv, d ∈ ds → presence n d ∈ (orbitPart n ds nv).1 := by
  induction ds with
  | nil => exact fun nv h => absurd h (by simp)
  | cons e ds ih =>
    intro nv h
    simp only [orbitPart]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (ih _ h)

theorem presence_mem {n k sym d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) : presence n d ∈ formula n k sym := by
  simp only [formula, build]
  exact List.mem_append_left _ (presence_mem_orbitPart _ _ (mem_orbitList.mpr ⟨h1, h2⟩))

theorem exists_offset {a : Nat → Bool} {n d : Nat} (h : CNF.Clause.eval a (presence n d) = true)
    (hp : a (P n d) = true) : ∃ g, g < n ∧ a (X n d g) = true := by
  rw [presence, eval_neg, hp, Bool.not_true, Bool.false_or] at h
  simp only [CNF.Clause.eval, List.any_map, List.any_eq_true, List.mem_range] at h
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, by simpa [pos] using h⟩

/-! ## The cubes for 43 vertices -/

/-- The cube that fixes the presence of the orbits 1, 2, 3, 4. -/
def cube4 (n : Nat) (b2 b3 b4 : Bool) : List (Literal Nat) := [(P n 1, true), (P n 2, b2), (P n 3, b3), (P n 4, b4)]

/-- The cubes with the orbits 1, 2, 3 present, orbit 4 as given, and fixed offsets of the orbits 2 and 3. -/
def cubes6 (n : Nat) (b4 : Bool) : List (List (Literal Nat)) :=
  (List.range n).flatMap fun g => (List.range n).map fun h => cube4 n true true b4 ++ [(X n 2 g, true), (X n 3 h, true)]

/-- The cubes of the two-level split; for `n = 43` the list of the 3,705 leaves in the order of the table of
certificates. -/
def splitCubes (n : Nat) : List (List (Literal Nat)) :=
  [(P n 1, false)] ::
  [cube4 n false false false, cube4 n false false true, cube4 n false true false, cube4 n false true true,
   cube4 n true false false, cube4 n true false true] ++ cubes6 n false ++ cubes6 n true

/-- The 3,705 cubes. -/
def cubes43 : List (List (Literal Nat)) := splitCubes 43

theorem cubes43_length : cubes43.length = 3705 := by decide +kernel

theorem X_ne_zero (n d g : Nat) : X n d g ≠ 0 := by unfold X; omega

theorem P_ne_zero {n d : Nat} (h : 1 ≤ d) : P n d ≠ 0 := by unfold P; omega

theorem cube4_pos {n : Nat} {b2 b3 b4 : Bool} : ∀ l ∈ cube4 n b2 b3 b4, l.1 ≠ 0 := by
  intro l hl
  simp only [cube4, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> exact P_ne_zero (by omega)

theorem cubes6_pos {n : Nat} {b4 : Bool} : ∀ c ∈ cubes6 n b4, ∀ l ∈ c, l.1 ≠ 0 := by
  intro c hc l hl
  simp only [cubes6, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨g, _, h, _, rfl⟩ := hc
  rcases List.mem_append.mp hl with hl | hl
  · exact cube4_pos l hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact X_ne_zero _ _ _

theorem splitCubes_pos (n : Nat) : ∀ c ∈ splitCubes n, ∀ l ∈ c, l.1 ≠ 0 := by
  intro c hc
  simp only [splitCubes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hc) | hc
  · intro l hl
    rw [List.mem_singleton.mp hl]
    exact P_ne_zero (by omega)
  all_goals first | exact cube4_pos | exact cubes6_pos c hc

theorem mem_cubes6 {n : Nat} (b4 : Bool) {g h : Nat} (hg : g < n) (hh : h < n) :
    cube4 n true true b4 ++ [(X n 2 g, true), (X n 3 h, true)] ∈ cubes6 n b4 := by
  simp only [cubes6, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨g, hg, h, hh, rfl⟩

/-- Every assignment that satisfies the formula satisfies one of the cubes. -/
theorem splitCubes_cover {n k sym : Nat} (hn : 3 ≤ orbs n) (a : Nat → Bool) (ha : SatAll a (formula n k sym)) :
    ∃ c ∈ splitCubes n, ∀ l ∈ c, a l.1 = l.2 := by
  have e4 : ∀ b2 b3 b4, a (P n 1) = true → a (P n 2) = b2 → a (P n 3) = b3 → a (P n 4) = b4 →
      ∀ l ∈ cube4 n b2 b3 b4, a l.1 = l.2 := by
    intro b2 b3 b4 q1 q2 q3 q4 l hl
    simp only [cube4, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact q1
    · exact q2
    · exact q3
    · exact q4
  cases q1 : a (P n 1) with
  | false =>
    refine ⟨[(P n 1, false)], by simp [splitCubes], fun l hl => ?_⟩
    rw [List.mem_singleton.mp hl]
    exact q1
  | true =>
    cases q2 : a (P n 2) with
    | false =>
      refine ⟨cube4 n false (a (P n 3)) (a (P n 4)), ?_, e4 _ _ _ q1 q2 rfl rfl⟩
      cases a (P n 3) <;> cases a (P n 4) <;> simp [splitCubes]
    | true =>
      cases q3 : a (P n 3) with
      | false =>
        refine ⟨cube4 n true false (a (P n 4)), ?_, e4 _ _ _ q1 q2 q3 rfl⟩
        cases a (P n 4) <;> simp [splitCubes]
      | true =>
        obtain ⟨g, hg, xg⟩ := exists_offset (ha _ (presence_mem (d := 2) (by omega) (by omega))) q2
        obtain ⟨h, hh, xh⟩ := exists_offset (ha _ (presence_mem (d := 3) (by omega) (by omega))) q3
        refine ⟨cube4 n true true (a (P n 4)) ++ [(X n 2 g, true), (X n 3 h, true)], ?_, fun l hl => ?_⟩
        · have m := mem_cubes6 (a (P n 4)) hg hh
          cases q4 : a (P n 4) with
          | false =>
            rw [q4] at m
            exact List.mem_append_left _ (List.mem_append_right _ m)
          | true =>
            rw [q4] at m
            exact List.mem_append_right _ m
        · rcases List.mem_append.mp hl with hl | hl
          · exact e4 true true (a (P n 4)) q1 q2 q3 rfl l hl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact xg
            · exact xh

/-- **The formula for 43 vertices and `k = 11` is unsatisfiable, given the 3,705 leaf verdicts.** -/
theorem unsat_43_of_leaves (leaf : ∀ c ∈ cubes43, CNF.Unsat (readDimacs (textWith 43 11 3 (unitsOf c)))) :
    CNF.Unsat (readDimacs (text 43 11 3)) :=
  unsat_of_cubes cubes43 (splitCubes_pos 43) (fun a ha => splitCubes_cover (by decide) a ha) leaf

end CycEnc

#print axioms CycEnc.textWith_data
#print axioms CycEnc.unsat_of_cubes
#print axioms CycEnc.unsat_of_cubes_cover
#print axioms CycEnc.cubes43_length
#print axioms CycEnc.splitCubes_cover
#print axioms CycEnc.unsat_43_of_leaves
