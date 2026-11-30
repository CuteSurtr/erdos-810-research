import Cyc43.Generator

/-!
# The generated base formula: texts and composition

`gen_unsat`: the generated base formula is unsatisfiable, given the 3,705 leaf verdicts (about the texts
`genLeafText cube`).
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat

/-! ## All variable numbers are positive -/

/-- No variable number of the clause is 0. -/
def PosC (c : CNF.Clause Nat) : Prop := ∀ l ∈ c, l.1 ≠ 0

/-- No variable number of the formula is 0. -/
def PosF (f : CNF Nat) : Prop := ∀ c ∈ f, PosC c

theorem posC_nil : PosC [] := fun _ h => absurd h (by simp)

theorem posC_pos {v : Nat} {c : CNF.Clause Nat} : PosC (pos v :: c) ↔ v ≠ 0 ∧ PosC c := by
  simp [PosC, pos]

theorem posC_neg {v : Nat} {c : CNF.Clause Nat} : PosC (neg v :: c) ↔ v ≠ 0 ∧ PosC c := by
  simp [PosC, neg]

theorem posC_append {c d : CNF.Clause Nat} : PosC (c ++ d) ↔ PosC c ∧ PosC d := by
  simp only [PosC, List.mem_append]
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    · exact h1 l hl
    · exact h2 l hl

theorem posF_nil : PosF [] := fun _ h => absurd h (by simp)

theorem posF_cons {c : CNF.Clause Nat} {f : CNF Nat} : PosF (c :: f) ↔ PosC c ∧ PosF f := by
  simp [PosF]

theorem posF_append {f g : CNF Nat} : PosF (f ++ g) ↔ PosF f ∧ PosF g := by
  simp only [PosF, List.mem_append]
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    · exact h1 l hl
    · exact h2 l hl

theorem posF_flatMap {β : Type} {l : List β} {f : β → CNF Nat} (h : ∀ x ∈ l, PosF (f x)) : PosF (l.flatMap f) := by
  intro c hc
  obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
  exact h x hx c hcx

theorem posF_map {β : Type} {l : List β} {f : β → CNF.Clause Nat} (h : ∀ x ∈ l, PosC (f x)) : PosF (l.map f) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact h x hx

theorem posC_map {β : Type} {l : List β} {f : β → Nat} (h : ∀ x, f x ≠ 0) : PosC (l.map fun x => pos (f x)) := by
  intro m hm
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  exact h x

theorem xVar_ne (d g : Nat) : xVar d g ≠ 0 := by simp only [xVar]; omega
theorem pVar_ne (d : Nat) : pVar d ≠ 0 := by simp only [pVar]; omega
theorem amoVar_ne (d g : Nat) : amoVar d g ≠ 0 := by simp only [amoVar]; omega
theorem yVar_ne (i : Nat) : yVar i ≠ 0 := by simp only [yVar]; omega
theorem cntVar_ne (i j : Nat) : cntVar i j ≠ 0 := by simp only [cntVar]; omega
theorem lexVar_ne (b e : Nat) : lexVar b e ≠ 0 := by simp only [lexVar]; omega

theorem posC_presence (d : Nat) : PosC (presence d) := presence_vars d

theorem posF_amo (d g : Nat) : PosF (amoClauses d g) := by
  unfold amoClauses
  split
  · simp [posF_cons, posF_nil, posC_pos, posC_neg, posC_nil, xVar_ne, amoVar_ne]
  · split <;> simp [posF_cons, posF_nil, posC_pos, posC_neg, posC_nil, xVar_ne, amoVar_ne]

theorem posF_orbit (d : Nat) : PosF (orbitClauses d) := by
  rw [orbitClauses, posF_cons, posF_append]
  refine ⟨posC_presence d, posF_map fun g _ => ?_, posF_flatMap fun g _ => posF_amo d g⟩
  simp [posC_pos, posC_neg, posC_nil, xVar_ne, pVar_ne]

theorem posF_key (k : Key) : PosF (keyClauses k) := by
  rw [keyClauses, posF_append]
  constructor
  · split
    · exact posF_map fun g _ => by simp [posC_pos, posC_neg, posC_nil, xVar_ne, yVar_ne]
    · exact posF_nil
  · rw [posF_cons, forbid, posC_neg, posC_append]
    refine ⟨⟨yVar_ne _, ?_, ?_⟩, posF_nil⟩
    · split
      · exact posC_nil
      · simp [posC_neg, posC_nil, pVar_ne]
    · split
      · exact posC_nil
      · simp [posC_neg, posC_nil, pVar_ne]

theorem posF_count (i : Nat) : PosF (countClauses i) := by
  rw [countClauses, posF_cons]
  constructor
  · simp [posC_pos, posC_nil, pVar_ne, cntVar_ne]
  · split
    · exact posF_nil
    · rw [posF_append, posF_append]
      refine ⟨posF_map fun j _ => ?_, posF_map fun j _ => ?_, ?_⟩
      · simp [posC_pos, posC_neg, posC_nil, cntVar_ne]
      · simp [posC_pos, posC_neg, posC_nil, pVar_ne, cntVar_ne]
      · simp [posF_cons, posF_nil, posC_pos, posC_neg, posC_nil, pVar_ne, cntVar_ne]

theorem posC_first (d : Nat) : PosC (firstClause d) := by
  rw [firstClause, posC_neg, posC_append]
  refine ⟨pVar_ne d, posC_map fun e => pVar_ne _, ?_⟩
  simp [posC_pos, posC_nil, xVar_ne]

theorem posF_lex (b e : Nat) : PosF (lexClauses b e) := by
  have hpre : PosC (if e = 1 then [] else [neg (lexVar b (e - 1))]) := by
    split
    · exact posC_nil
    · simp [posC_neg, posC_nil, lexVar_ne]
  simp only [lexClauses, posF_cons, posC_append]
  refine ⟨⟨hpre, ?_⟩, ?_⟩
  · simp [posC_pos, posC_neg, posC_nil, pVar_ne]
  · split
    · exact posF_nil
    · simp only [posF_cons, posC_append]
      refine ⟨⟨hpre, ?_⟩, ⟨hpre, ?_⟩, posF_nil⟩
      · simp [posC_pos, posC_neg, posC_nil, pVar_ne, lexVar_ne]
      · simp [posC_pos, posC_nil, pVar_ne, lexVar_ne]

theorem gen_vars : PosF gen := by
  rw [gen, posF_append, posF_append, posF_append, posF_append]
  exact ⟨posF_flatMap fun i _ => posF_orbit _, posF_flatMap fun n _ => posF_key _, posF_flatMap fun i _ => posF_count _,
    posF_map fun i _ => posC_first _, posF_flatMap fun b _ => posF_flatMap fun i _ => posF_lex _ _⟩

/-! ## The clauses of the texts -/

theorem readDimacs_genBody (m : Nat) (f : CNF Nat) (h : PosF f) :
    readDimacs (headText m ++ genBody ++ String.mk (showCNF f)) = gen ++ f := by
  simp only [readDimacs, genBody, String.data_append, List.append_assoc]
  rw [readChars_headText, ← showCNF_append, readChars_showCNF]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact gen_vars c hc
  · exact h c hc

theorem readDimacs_genText : readDimacs genText = gen := by
  have h := readDimacs_genBody 410616 [] posF_nil
  have e : headText 410616 ++ genBody ++ String.mk (showCNF []) = genText := by
    apply String.ext
    simp [genText, showCNF]
  rw [e] at h
  rw [h, List.append_nil]

theorem readDimacs_genLeafText (cube : List (Literal Nat)) (h : cube ∈ cubes) :
    readDimacs (genLeafText cube) = gen ++ units cube := by
  apply readDimacs_genBody
  intro c hc l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp hl]
  exact cubes_vars cube h m hm

theorem readDimacs_genCoverText : readDimacs genCoverText = gen ++ blockers cubes := by
  apply readDimacs_genBody
  intro c hc l hl
  obtain ⟨cube, hcube, rfl⟩ := List.mem_map.mp hc
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact cubes_vars cube hcube m hm

/-! ## Composition -/

theorem presence_mem_gen (d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ 21) : presence d ∈ gen := by
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show d - 1 + 1 = d by omega, orbitClauses]
  exact List.mem_cons_self

/-- The cover formula of the generated base formula is unsatisfiable (no verdict is used). -/
theorem gen_cover_unsat : CNF.Unsat (readDimacs genCoverText) := by
  rw [readDimacs_genCoverText]
  intro a
  cases h : CNF.eval a (gen ++ blockers cubes) with
  | false => rfl
  | true =>
    exfalso
    rw [CNF.eval_append, Bool.and_eq_true] at h
    have hgen := (eval_eq_true_iff a gen).mp h.1
    obtain ⟨c, hc, he⟩ := covered a (hgen _ (presence_mem_gen 2 (by decide) (by decide)))
      (hgen _ (presence_mem_gen 3 (by decide) (by decide)))
    have hb := (eval_eq_true_iff a _).mp h.2 (blocker c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [eval_blocker, he] at hb
    exact absurd hb (by decide)

/-- **The generated base formula is unsatisfiable, given the 3,705 leaf verdicts.** -/
theorem gen_unsat (leaf : ∀ cube ∈ cubes, CNF.Unsat (readDimacs (genLeafText cube))) :
    CNF.Unsat (readDimacs genText) := by
  rw [readDimacs_genText]
  apply unsat_of_leaves_of_cover gen cubes
  · intro c hc
    rw [← readDimacs_genLeafText c hc]
    exact leaf c hc
  · rw [← readDimacs_genCoverText]
    exact gen_cover_unsat

end Cyc43

#print axioms Cyc43.readDimacs_genText
#print axioms Cyc43.readDimacs_genLeafText
#print axioms Cyc43.gen_cover_unsat
#print axioms Cyc43.gen_unsat
