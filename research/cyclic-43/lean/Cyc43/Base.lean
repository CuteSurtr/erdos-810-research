import Cyc43.Compose
import Cyc43.Dimacs

/-!
# The 43-point base formula (k = 11): composition of the leaf refutations

The objects of this file are the exact DIMACS texts of the base formula (SHA-256 `67c8465b...`), of the 3,705 leaf
formulas and of the cover formula.  The text of the base formula is not computed here: it is included from the
files `data/partA.txt`, `data/partB.txt`, `data/partC.txt`; only its clause lines 170 and 339 and the header are
written by Lean (`src/check_texts.py` compares the SHA-256 of all 3,707 texts with the files that were certified).

* `cubes`: the 3,705 leaf cubes.
* `Verdicts`: the 3,706 verdicts (one for each leaf text, one for the cover text) as named hypotheses.
* `base_unsat`: the base formula is unsatisfiable, given `Verdicts`.
* `cover_unsat`: the cover formula is unsatisfiable (proved here, without any verdict).
* `base_unsat_of_leaves`: the base formula is unsatisfiable, given the 3,705 leaf verdicts only.

Nothing here speaks about graphs: that the base formula expresses the colouring problem is not proved in this file.
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat

/-! ## Variables and cubes -/

/-- Number of the variable "the orbit of difference `d` has offset `g`" (`1 ≤ d ≤ 21`, `0 ≤ g ≤ 42`). -/
def xVar (d g : Nat) : Nat := 1 + (d - 1) * 43 + g

/-- Number of the variable "the orbit of difference `d` is present". -/
def pVar (d : Nat) : Nat := 903 + d

/-- The clause "if the orbit of difference `d` is present then it has an offset". -/
def presence (d : Nat) : CNF.Clause Nat := (pVar d, false) :: (List.range 43).map fun g => (xVar d g, true)

/-- The cube that fixes the presence of the orbits 1, 2, 3, 4. -/
def cube4 (b2 b3 b4 : Bool) : List (Literal Nat) := [(pVar 1, true), (pVar 2, b2), (pVar 3, b3), (pVar 4, b4)]

/-- The cubes with the orbits 1, 2, 3 present, orbit 4 as given, and fixed offsets of the orbits 2 and 3. -/
def cubes6 (b4 : Bool) : List (List (Literal Nat)) :=
  (List.range 43).flatMap fun g => (List.range 43).map fun h =>
    cube4 true true b4 ++ [(xVar 2 g, true), (xVar 3 h, true)]

/-- The 3,705 leaf cubes, in the order of the table of certificates. -/
def cubes : List (List (Literal Nat)) :=
  [(pVar 1, false)] ::
  [cube4 false false false, cube4 false false true, cube4 false true false, cube4 false true true,
   cube4 true false false, cube4 true false true] ++ cubes6 false ++ cubes6 true

theorem cubes_length : cubes.length = 3705 := by decide +kernel

/-! ## Texts -/

def partA : String := include_str "../data/partA.txt"
def partB : String := include_str "../data/partB.txt"
def partC : String := include_str "../data/partC.txt"

/-- A line of text. -/
def line (cs : List Char) : String := String.mk (cs ++ ['\n'])

/-- The first three lines of a formula with `m` clauses. -/
def headText (m : Nat) : String :=
  line "c map 43 21".data ++ line "c keys 17115 subsumed 16821 lex 21".data ++ line ("p cnf 11446 ".data ++ showNat m)

/-- Three pieces of text with the clause lines `presence 2` and `presence 3` between them. -/
def assemble (A B C : String) : String :=
  A ++ "\n" ++ line (showClause (presence 2)) ++ B ++ "\n" ++ line (showClause (presence 3)) ++ C ++ "\n"

/-- The 410,616 clause lines of the base formula. -/
def bodyText : String := assemble partA partB partC

/-- The DIMACS text of the base formula. -/
def baseText : String := headText 410616 ++ bodyText

/-- The DIMACS text of a leaf: the base formula, one more clause in the header for every literal of the cube, and
the unit clauses of the cube at the end. -/
def leafText (cube : List (Literal Nat)) : String :=
  headText (410616 + cube.length) ++ bodyText ++ String.mk (showCNF (units cube))

/-- The DIMACS text of the cover formula: the base formula and the negations of all cubes. -/
def coverText : String :=
  headText (410616 + cubes.length) ++ bodyText ++ String.mk (showCNF (blockers cubes))

/-! ## The clauses of the texts -/

theorem readChars_line' (l b : List Char) (h : '\n' ∉ l) :
    readChars ((line l).data ++ b) = (readLine l).toList ++ readChars b := by
  have : (line l).data ++ b = l ++ '\n' :: b := by simp [line]
  rw [this, readChars_line l b h]

theorem readChars_headText (m : Nat) (b : List Char) : readChars ((headText m).data ++ b) = readChars b := by
  have h1 : readLine "c map 43 21".data = none := by decide
  have h2 : readLine "c keys 17115 subsumed 16821 lex 21".data = none := by decide
  have h3 : readLine ("p cnf 11446 ".data ++ showNat m) = none := by
    show readLine ('p' :: (" cnf 11446 ".data ++ showNat m)) = none
    simp [readLine]
  have n3 : '\n' ∉ "p cnf 11446 ".data ++ showNat m := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact absurd h (by decide)
    · exact not_mem_showNat (by decide) h
  simp only [headText, String.data_append, List.append_assoc]
  rw [readChars_line' _ _ (by decide), readChars_line' _ _ (by decide), readChars_line' _ _ n3, h1, h2, h3]
  rfl

theorem presence_vars (d : Nat) : ∀ l ∈ presence d, l.1 ≠ 0 := by
  intro l hl
  simp only [presence, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨g, _, rfl⟩
  · simp only [pVar]; omega
  · simp only [xVar]; omega

/-- The clauses of an assembled text. -/
def clausesOf (A B C : String) : CNF Nat :=
  readChars (A.data ++ ['\n']) ++ presence 2 :: (readChars (B.data ++ ['\n']) ++
    presence 3 :: readChars (C.data ++ ['\n']))

/-- The clauses of the base formula. -/
def base : CNF Nat := clausesOf partA partB partC

theorem readChars_assemble (A B C : String) (b : List Char) :
    readChars ((assemble A B C).data ++ b) = clausesOf A B C ++ readChars b := by
  simp only [assemble, String.data_append, List.append_assoc, List.cons_append, List.nil_append]
  rw [readChars_append A.data, readChars_line' _ _ (newline_not_mem_showClause _),
    readLine_showClause _ (presence_vars 2), readChars_append B.data,
    readChars_line' _ _ (newline_not_mem_showClause _), readLine_showClause _ (presence_vars 3),
    readChars_append C.data]
  simp [clausesOf]

theorem readChars_bodyText (b : List Char) : readChars (bodyText.data ++ b) = base ++ readChars b :=
  readChars_assemble partA partB partC b

theorem readDimacs_baseText : readDimacs baseText = base := by
  simp only [readDimacs, baseText, String.data_append]
  rw [readChars_headText]
  have h := readChars_bodyText []
  rw [List.append_nil] at h
  rw [h]
  have : readChars [] = [] := rfl
  rw [this, List.append_nil]

/-- Reading a text that consists of a head, the clause lines of the base formula and printed clauses. -/
theorem readDimacs_extended (m : Nat) (f : CNF Nat) (h : ∀ c ∈ f, ∀ l ∈ c, l.1 ≠ 0) :
    readDimacs (headText m ++ bodyText ++ String.mk (showCNF f)) = base ++ f := by
  simp only [readDimacs, String.data_append, List.append_assoc]
  rw [readChars_headText, readChars_bodyText, readChars_showCNF f h]

theorem cubes_vars : ∀ c ∈ cubes, ∀ l ∈ c, l.1 ≠ 0 := by
  have : (cubes.all fun c => c.all fun l => l.1 != 0) = true := by decide +kernel
  intro c hc l hl
  have h := List.all_eq_true.mp (List.all_eq_true.mp this c hc) l hl
  simpa using h

theorem readDimacs_leafText (cube : List (Literal Nat)) (h : cube ∈ cubes) :
    readDimacs (leafText cube) = base ++ units cube := by
  apply readDimacs_extended
  intro c hc l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp hl]
  exact cubes_vars cube h m hm

theorem readDimacs_coverText : readDimacs coverText = base ++ blockers cubes := by
  apply readDimacs_extended
  intro c hc l hl
  obtain ⟨cube, hcube, rfl⟩ := List.mem_map.mp hc
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact cubes_vars cube hcube m hm

/-! ## The base formula is unsatisfiable, given the verdicts -/

/-- The 3,706 verdicts: every leaf text and the cover text are unsatisfiable formulas. -/
structure Verdicts : Prop where
  leaf : ∀ cube ∈ cubes, CNF.Unsat (readDimacs (leafText cube))
  cover : CNF.Unsat (readDimacs coverText)

/-- **The base formula is unsatisfiable, given the 3,706 verdicts.** -/
theorem base_unsat (v : Verdicts) : CNF.Unsat (readDimacs baseText) := by
  rw [readDimacs_baseText]
  apply unsat_of_leaves_of_cover base cubes
  · intro c hc
    rw [← readDimacs_leafText c hc]
    exact v.leaf c hc
  · rw [← readDimacs_coverText]
    exact v.cover

/-! ## The cover formula, proved in Lean -/

theorem presence2_mem' (A B C : String) : presence 2 ∈ clausesOf A B C := by simp [clausesOf]
theorem presence3_mem' (A B C : String) : presence 3 ∈ clausesOf A B C := by simp [clausesOf]
theorem presence2_mem : presence 2 ∈ base := presence2_mem' _ _ _
theorem presence3_mem : presence 3 ∈ base := presence3_mem' _ _ _

theorem exists_offset (a : Nat → Bool) (d : Nat) (h : CNF.Clause.eval a (presence d) = true)
    (hp : a (pVar d) = true) : ∃ g, g < 43 ∧ a (xVar d g) = true := by
  simp only [CNF.Clause.eval, presence, List.any_cons, List.any_map, hp, Bool.or_eq_true, List.any_eq_true,
    List.mem_range] at h
  rcases h with h | ⟨g, hg, h⟩
  · exact absurd h (by decide)
  · exact ⟨g, hg, by simpa using h⟩

theorem mem_cubes6 (b4 : Bool) (g h : Nat) (hg : g < 43) (hh : h < 43) :
    cube4 true true b4 ++ [(xVar 2 g, true), (xVar 3 h, true)] ∈ cubes6 b4 := by
  simp only [cubes6, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨g, hg, h, hh, rfl⟩

/-- Every assignment that satisfies the two presence clauses satisfies one of the cubes. -/
theorem covered (a : Nat → Bool) (h2 : CNF.Clause.eval a (presence 2) = true)
    (h3 : CNF.Clause.eval a (presence 3) = true) : ∃ c ∈ cubes, CNF.eval a (units c) = true := by
  have e : ∀ v b, a v = b → (a v == b) = true := by
    intro v b h
    rw [h]
    simp
  have eval4 : ∀ b2 b3 b4, a (pVar 1) = true → a (pVar 2) = b2 → a (pVar 3) = b3 → a (pVar 4) = b4 →
      CNF.eval a (units (cube4 b2 b3 b4)) = true := by
    intro b2 b3 b4 q1 q2 q3 q4
    simp [units, cube4, CNF.eval, CNF.Clause.eval, q1, q2, q3, q4]
  cases q1 : a (pVar 1) with
  | false =>
    refine ⟨[(pVar 1, false)], by simp [cubes], ?_⟩
    simp [units, CNF.eval, CNF.Clause.eval, q1]
  | true =>
    cases q2 : a (pVar 2) with
    | false =>
      refine ⟨cube4 false (a (pVar 3)) (a (pVar 4)), ?_, eval4 _ _ _ q1 q2 rfl rfl⟩
      cases a (pVar 3) <;> cases a (pVar 4) <;> simp [cubes]
    | true =>
      cases q3 : a (pVar 3) with
      | false =>
        refine ⟨cube4 true false (a (pVar 4)), ?_, eval4 _ _ _ q1 q2 q3 rfl⟩
        cases a (pVar 4) <;> simp [cubes]
      | true =>
        obtain ⟨g, hg, xg⟩ := exists_offset a 2 h2 q2
        obtain ⟨h, hh, xh⟩ := exists_offset a 3 h3 q3
        refine ⟨cube4 true true (a (pVar 4)) ++ [(xVar 2 g, true), (xVar 3 h, true)], ?_, ?_⟩
        · have m := mem_cubes6 (a (pVar 4)) g h hg hh
          generalize cube4 true true (a (pVar 4)) ++ [(xVar 2 g, true), (xVar 3 h, true)] = c at m ⊢
          cases q4 : a (pVar 4) with
          | false =>
            rw [q4] at m
            exact List.mem_append_left _ (List.mem_append_right _ m)
          | true =>
            rw [q4] at m
            exact List.mem_append_right _ m
        · have h4 := eval4 true true (a (pVar 4)) q1 q2 q3 rfl
          have : units (cube4 true true (a (pVar 4)) ++ [(xVar 2 g, true), (xVar 3 h, true)])
              = units (cube4 true true (a (pVar 4))) ++ [[(xVar 2 g, true)], [(xVar 3 h, true)]] := by
            simp [units]
          rw [this, CNF.eval_append, h4]
          simp [CNF.eval, CNF.Clause.eval, xg, xh]

/-- **The cover formula is unsatisfiable** (no verdict is used). -/
theorem cover_unsat : CNF.Unsat (readDimacs coverText) := by
  rw [readDimacs_coverText]
  intro a
  cases h : CNF.eval a (base ++ blockers cubes) with
  | false => rfl
  | true =>
    exfalso
    rw [CNF.eval_append, Bool.and_eq_true] at h
    have hbase := (eval_eq_true_iff a base).mp h.1
    obtain ⟨c, hc, he⟩ := covered a (hbase _ presence2_mem) (hbase _ presence3_mem)
    have hb := (eval_eq_true_iff a _).mp h.2 (blocker c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [eval_blocker, he] at hb
    exact absurd hb (by decide)

/-- **The base formula is unsatisfiable, given the 3,705 leaf verdicts.** -/
theorem base_unsat_of_leaves (leaf : ∀ cube ∈ cubes, CNF.Unsat (readDimacs (leafText cube))) :
    CNF.Unsat (readDimacs baseText) :=
  base_unsat ⟨leaf, cover_unsat⟩

end Cyc43

#print axioms Cyc43.unsat_of_leaves_of_cover
#print axioms Cyc43.readDimacs_baseText
#print axioms Cyc43.readDimacs_leafText
#print axioms Cyc43.readDimacs_coverText
#print axioms Cyc43.cubes_length
#print axioms Cyc43.base_unsat
#print axioms Cyc43.cover_unsat
#print axioms Cyc43.base_unsat_of_leaves
