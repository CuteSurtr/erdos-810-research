import CycEnc.Cubes

/-!
# Refutations by a tree of cubes

A tree of splits is given by a list of numbers in preorder: `0` is a leaf, `2 d - 1` splits on the presence of the orbit `d`
(first the subtree "absent", then the subtree "present"), and `2 d` splits on the offset of the orbit `d` (`n` subtrees, in
the order of the offsets; the presence of `d` must already be on the path).  `expand` gives the list of the cubes of the
leaves, and `expand_cover` says that these cubes cover every assignment that satisfies the formula.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- A cube. -/
abbrev Cube := List (Literal Nat)

/-- One step through the subtrees of an offset split. -/
def offsetStep (n d : Nat) (path : Cube) (rec : List Nat → Cube → Option (List Cube × List Nat))
    (acc : Option (List Cube × List Nat)) (g : Nat) : Option (List Cube × List Nat) :=
  match acc with
  | none => none
  | some (cs, ts) =>
    match rec ts (path ++ [(X n d g, true)]) with
    | none => none
    | some (c, ts') => some (cs ++ c, ts')

/-- Is the literal `P n d` on the path? -/
def onPath (n d : Nat) (path : Cube) : Bool := path.any fun l => l.2 && Nat.beq l.1 (P n d)

/-- The cubes of the leaves of a tree, and the rest of the list. -/
def expand (n : Nat) : Nat → List Nat → Cube → Option (List Cube × List Nat)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, t :: ts, path =>
    if Nat.beq t 0 then some ([path], ts)
    else if Nat.ble ((t + 1) / 2) (orbs n) then
      if Nat.beq (t % 2) 1 then
        match expand n f ts (path ++ [(P n ((t + 1) / 2), false)]) with
        | none => none
        | some (c1, ts1) =>
          match expand n f ts1 (path ++ [(P n ((t + 1) / 2), true)]) with
          | none => none
          | some (c2, ts2) => some (c1 ++ c2, ts2)
      else if onPath n ((t + 1) / 2) path then
        (List.range n).foldl (offsetStep n ((t + 1) / 2) path (expand n f)) (some ([], ts))
      else none
    else none

/-- What an offset split collects. -/
theorem foldl_offsetStep {n d : Nat} {path : Cube} {rec : List Nat → Cube → Option (List Cube × List Nat)} (gs : List Nat) :
    ∀ cs ts r, gs.foldl (offsetStep n d path rec) (some (cs, ts)) = some r →
      (∀ c ∈ cs, c ∈ r.1) ∧ (∀ g ∈ gs, ∃ ts' c ts'', rec ts' (path ++ [(X n d g, true)]) = some (c, ts'') ∧ ∀ x ∈ c, x ∈ r.1) ∧
      (∀ x ∈ r.1, x ∈ cs ∨ ∃ g ∈ gs, ∃ ts' c ts'', rec ts' (path ++ [(X n d g, true)]) = some (c, ts'') ∧ x ∈ c) := by
  induction gs with
  | nil =>
    intro cs ts r h
    obtain rfl := Option.some.inj h
    exact ⟨fun c hc => hc, fun g hg => absurd hg (by simp), fun x hx => Or.inl hx⟩
  | cons g gs ih =>
    intro cs ts r h
    rw [List.foldl_cons] at h
    cases hrec : rec ts (path ++ [(X n d g, true)]) with
    | none =>
      have hstep : offsetStep n d path rec (some (cs, ts)) g = none := by simp only [offsetStep, hrec]
      rw [hstep] at h
      have hnone : ∀ l : List Nat, l.foldl (offsetStep n d path rec) none = none := by
        intro l
        induction l with
        | nil => rfl
        | cons x l ih => rw [List.foldl_cons]; exact ih
      rw [hnone] at h
      exact absurd h (by simp)
    | some q =>
      obtain ⟨c, ts'⟩ := q
      have hstep : offsetStep n d path rec (some (cs, ts)) g = some (cs ++ c, ts') := by simp only [offsetStep, hrec]
      rw [hstep] at h
      obtain ⟨i1, i2, i3⟩ := ih _ _ r h
      refine ⟨fun x hx => i1 x (List.mem_append_left _ hx), fun g' hg' => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨ts, c, ts', hrec, fun x hx => i1 x (List.mem_append_right _ hx)⟩
        · exact i2 g' hg'
      · rcases i3 x hx with h3 | ⟨g', hg', t3⟩
        · rcases List.mem_append.mp h3 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr ⟨g, List.mem_cons_self, ts, c, ts', hrec, h3⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', t3⟩

theorem onPath_spec {n d : Nat} {path : Cube} {a : Nat → Bool} (h : onPath n d path = true)
    (hp : ∀ l ∈ path, a l.1 = l.2) : a (P n d) = true := by
  simp only [onPath, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨l, hl, h1, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true h2, hp l hl, h1]

theorem path_snoc {a : Nat → Bool} {path : Cube} {l : Literal Nat} (hp : ∀ m ∈ path, a m.1 = m.2) (hl : a l.1 = l.2) :
    ∀ m ∈ path ++ [l], a m.1 = m.2 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hp m hm
  · rw [List.mem_singleton.mp hm]
    exact hl

/-- **The cubes of the leaves cover.** -/
theorem expand_cover {n k sym : Nat} {a : Nat → Bool} (ha : SatAll a (formula n k sym)) (f : Nat) :
    ∀ ts path cubes rest, expand n f ts path = some (cubes, rest) → (∀ l ∈ path, a l.1 = l.2) →
      ∃ c ∈ cubes, ∀ l ∈ c, a l.1 = l.2 := by
  induction f with
  | zero => intro ts path cubes rest h; exact absurd h (by simp [expand])
  | succ f ih =>
    intro ts path cubes rest h hp
    cases ts with
    | nil => exact absurd h (by simp [expand])
    | cons t ts =>
      rw [expand] at h
      split at h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨path, List.mem_singleton.mpr rfl, hp⟩
      · next ht =>
        split at h
        · next hd =>
          have hd2 : (t + 1) / 2 ≤ orbs n := Nat.le_of_ble_eq_true hd
          have ht0 : t ≠ 0 := fun e => ht (by rw [e]; rfl)
          have hd1 : 1 ≤ (t + 1) / 2 := by omega
          split at h
          · cases h1 : expand n f ts (path ++ [(P n ((t + 1) / 2), false)]) with
            | none => rw [h1] at h; exact absurd h (by simp)
            | some q1 =>
              obtain ⟨c1, ts1⟩ := q1
              rw [h1] at h
              simp only at h
              cases h2 : expand n f ts1 (path ++ [(P n ((t + 1) / 2), true)]) with
              | none => rw [h2] at h; exact absurd h (by simp)
              | some q2 =>
                obtain ⟨c2, ts2⟩ := q2
                rw [h2] at h
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
                cases hv : a (P n ((t + 1) / 2)) with
                | false =>
                  obtain ⟨c, hc, hl⟩ := ih _ _ _ _ h1 (path_snoc hp hv)
                  exact ⟨c, List.mem_append_left _ hc, hl⟩
                | true =>
                  obtain ⟨c, hc, hl⟩ := ih _ _ _ _ h2 (path_snoc hp hv)
                  exact ⟨c, List.mem_append_right _ hc, hl⟩
          · split at h
            · next hon =>
              obtain ⟨g, hg, hx⟩ := exists_offset (ha _ (presence_mem hd1 hd2)) (onPath_spec hon hp)
              obtain ⟨_, h2, _⟩ := foldl_offsetStep (List.range n) [] ts (cubes, rest) h
              obtain ⟨ts', c, ts'', hrec, hsub⟩ := h2 g (List.mem_range.mpr hg)
              obtain ⟨x, hx', hl⟩ := ih _ _ _ _ hrec (path_snoc hp hx)
              exact ⟨x, hsub x hx', hl⟩
            · exact absurd h (by simp)
        · exact absurd h (by simp)

/-- The cubes contain no variable 0. -/
theorem expand_pos {n : Nat} (f : Nat) : ∀ ts path cubes rest, expand n f ts path = some (cubes, rest) →
    (∀ l ∈ path, l.1 ≠ 0) → ∀ c ∈ cubes, ∀ l ∈ c, l.1 ≠ 0 := by
  have snoc : ∀ (path : Cube) (l : Literal Nat), (∀ m ∈ path, m.1 ≠ 0) → l.1 ≠ 0 → ∀ m ∈ path ++ [l], m.1 ≠ 0 := by
    intro path l hp hl m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hp m hm
    · rw [List.mem_singleton.mp hm]
      exact hl
  induction f with
  | zero => intro ts path cubes rest h; exact absurd h (by simp [expand])
  | succ f ih =>
    intro ts path cubes rest h hp
    cases ts with
    | nil => exact absurd h (by simp [expand])
    | cons t ts =>
      rw [expand] at h
      split at h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact hp
      · next ht =>
        split at h
        · have ht0 : t ≠ 0 := fun e => ht (by rw [e]; rfl)
          have hd1 : 1 ≤ (t + 1) / 2 := by omega
          have hP := P_ne_zero (n := n) hd1
          split at h
          · cases h1 : expand n f ts (path ++ [(P n ((t + 1) / 2), false)]) with
            | none => rw [h1] at h; exact absurd h (by simp)
            | some q1 =>
              obtain ⟨c1, ts1⟩ := q1
              rw [h1] at h
              simp only at h
              cases h2 : expand n f ts1 (path ++ [(P n ((t + 1) / 2), true)]) with
              | none => rw [h2] at h; exact absurd h (by simp)
              | some q2 =>
                obtain ⟨c2, ts2⟩ := q2
                rw [h2] at h
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
                intro c hc
                rcases List.mem_append.mp hc with hc | hc
                · exact ih _ _ _ _ h1 (snoc _ _ hp hP) c hc
                · exact ih _ _ _ _ h2 (snoc _ _ hp hP) c hc
          · split at h
            · obtain ⟨_, _, h3⟩ := foldl_offsetStep (List.range n) [] ts (cubes, rest) h
              intro c hc
              rcases h3 c hc with h3 | ⟨g, _, ts', cs, ts'', hrec, hmem⟩
              · exact absurd h3 (by simp)
              · exact ih _ _ _ _ hrec (snoc _ _ hp (X_ne_zero _ _ _)) c hmem
            · exact absurd h (by simp)
        · exact absurd h (by simp)

/-- The cubes of a tree. -/
def treeCubes (n fuel : Nat) (tokens : List Nat) : List Cube :=
  match expand n fuel tokens [] with
  | some (cubes, _) => cubes
  | none => []

/-- The tree is well formed and the whole list is used. -/
def treeOK (n fuel : Nat) (tokens : List Nat) : Bool :=
  match expand n fuel tokens [] with
  | some (_, []) => true
  | _ => false

/-- **A refutation of every leaf of a well formed tree is a refutation of the formula.** -/
theorem unsat_of_tree {n k sym fuel : Nat} {tokens : List Nat} (hok : treeOK n fuel tokens = true)
    (leaf : ∀ c ∈ treeCubes n fuel tokens, CNF.Unsat (readDimacs (textWith n k sym (unitsOf c)))) :
    CNF.Unsat (readDimacs (text n k sym)) := by
  cases h : expand n fuel tokens [] with
  | none => rw [treeOK, h] at hok; exact absurd hok (by simp)
  | some q =>
    obtain ⟨cubes, rest⟩ := q
    have hc : treeCubes n fuel tokens = cubes := by rw [treeCubes, h]
    rw [hc] at leaf
    exact unsat_of_cubes cubes (expand_pos fuel _ _ _ _ h fun l hl => absurd hl (by simp))
      (fun a ha => expand_cover ha fuel _ _ _ _ h fun l hl => absurd hl (by simp)) leaf

end CycEnc

#print axioms CycEnc.expand_cover
#print axioms CycEnc.unsat_of_tree
