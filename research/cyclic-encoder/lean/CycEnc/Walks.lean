import CycEnc.Sound

/-!
# What a key says about its four-cycle

The orbits that are named in a key are exactly the orbits of its four-cycle (one direction is needed and proved).
-/

set_option autoImplicit false

namespace CycEnc

theorem others_mem (da db x y : Nat) :
    (x = da ∨ x = db ∨ x = (others da db x y).1 ∨ x = (others da db x y).2) ∧
    (y = da ∨ y = db ∨ y = (others da db x y).1 ∨ y = (others da db x y).2) := by
  simp only [others]
  constructor
  · split <;> split <;> omega
  · split <;> split <;> omega

/-- If the orbits named in the key are present, then all four orbits of the four-cycle are present. -/
theorem mkKey_present {n : Nat} {p : Nat → Bool} {s t : Nat × Nat} {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha : p (mkKey n s t x y).da = true) (hb : p (mkKey n s t x y).db = true)
    (h1 : (mkKey n s t x y).o1 ≠ 0 → p (mkKey n s t x y).o1 = true)
    (h2 : (mkKey n s t x y).o2 ≠ 0 → p (mkKey n s t x y).o2 = true) :
    p s.1 = true ∧ p t.1 = true ∧ p x = true ∧ p y = true := by
  obtain ⟨mx, my⟩ := others_mem s.1 t.1 x y
  have key : ∀ z, 1 ≤ z → (z = s.1 ∨ z = t.1 ∨ z = (others s.1 t.1 x y).1 ∨ z = (others s.1 t.1 x y).2) → p z = true := by
    intro z hz hm
    rcases hm with e | e | e | e
    · rw [e]; exact ha
    · rw [e]; exact hb
    · rw [e]; exact h1 (by show (others s.1 t.1 x y).1 ≠ 0; omega)
    · rw [e]; exact h2 (by show (others s.1 t.1 x y).2 ≠ 0; omega)
  exact ⟨ha, hb, key x hx mx, key y hy my⟩

theorem pairKey_spec {n : Nat} {s t : Nat × Nat} {x y : Nat} {q : Key} (h : q ∈ pairKey n s t x y) :
    q = mkKey n s t x y ∨ q = mkKey n t s x y := by
  simp only [pairKey] at h
  split at h
  · exact Or.inl (List.mem_singleton.mp h)
  · split at h
    · exact Or.inr (List.mem_singleton.mp h)
    · exact absurd h (by simp)

/-- The other orbits of a key are orbits of the four-cycle. -/
theorem others_sub (da db x y : Nat) :
    ((others da db x y).1 ≠ 0 → (others da db x y).1 = x ∨ (others da db x y).1 = y) ∧
    ((others da db x y).2 ≠ 0 → (others da db x y).2 = x ∨ (others da db x y).2 = y) := by
  simp only [others]
  constructor
  · split <;> split <;> omega
  · split <;> split <;> omega

theorem mkKey_mem_left {n : Nat} {s t : Nat × Nat} {x y : Nat} (h : s.1 < t.1) : mkKey n s t x y ∈ pairKey n s t x y := by
  rw [pairKey, if_pos h]
  exact List.mem_singleton.mpr rfl

theorem mkKey_mem_right {n : Nat} {s t : Nat × Nat} {x y : Nat} (h : t.1 < s.1) : mkKey n t s x y ∈ pairKey n s t x y := by
  rw [pairKey, if_neg (by omega), if_pos h]
  exact List.mem_singleton.mpr rfl

/-- The keys of every four-cycle through 0 are in the list. -/
theorem mem_rawKeys_of {n v1 v2 v3 : Nat} {s0 s1 s2 s3 : Nat × Nat} (l1 : v1 < n) (l2 : v2 < n) (l3 : v3 < n)
    (z1 : v1 ≠ 0) (z2 : v2 ≠ 0) (z3 : v3 ≠ 0) (n21 : v2 ≠ v1) (n31 : v3 ≠ v1) (n32 : v3 ≠ v2)
    (e0 : step n 0 v1 = some s0) (e1 : step n v1 v2 = some s1) (e2 : step n v2 v3 = some s2)
    (e3 : step n v3 0 = some s3) {q : Key} (hq : q ∈ walkKeys n s0 s1 s2 s3) : q ∈ rawKeys n := by
  simp only [rawKeys, List.mem_flatMap, List.mem_range]
  refine ⟨v1, l1, ?_⟩
  rw [if_neg (by simp [z1, e0])]
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨v2, l2, ?_⟩
  rw [if_neg (by simp [z2, n21, e1])]
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨v3, l3, ?_⟩
  rw [if_neg (by simp [z3, n31, n32])]
  simp only [closedKeys, e0, e1, e2, e3]
  exact hq

end CycEnc
