import Cyc43.KeyCheck

set_option autoImplicit false

namespace Cyc43

/-! ## What the test means -/

/-- The meaning of the test. -/
structure Valid (k : Key) : Prop where
  da_pos : 1 ≤ k.da
  da_lt_db : k.da < k.db
  db_le : k.db ≤ 21
  dl_lt : k.dl < 43
  o1_le : k.o1 ≤ 21
  o2_le : k.o2 ≤ 21
  idx_lt : k.idx < 9030
  triple : tripleAt k.idx = k.da + 32 * k.db + 1024 * k.dl
  v1_pos : 1 ≤ k.v1
  v2_pos : 1 ≤ k.v2
  v3_pos : 1 ≤ k.v3
  v1_lt : k.v1 < 43
  v2_lt : k.v2 < 43
  v3_lt : k.v3 < 43
  v12 : k.v1 ≠ k.v2
  v23 : k.v2 ≠ k.v3
  v13 : k.v1 ≠ k.v3
  ea_lt : k.ea < 4
  eb_lt : k.eb < 4
  e_ne : k.ea ≠ k.eb
  orb_a : edgeOrb k k.ea = k.da
  orb_b : edgeOrb k k.eb = k.db
  bas_eq : (edgeBas k k.ea + k.dl) % 43 = edgeBas k k.eb
  edges : ∀ i, i < 4 → named k (edgeOrb k i) = true

theorem natBeq_false {x y : Nat} : (Nat.beq x y = false) ↔ x ≠ y := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro h
    cases e : Nat.beq x y with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem valid_of_checkKey (k : Key) (h : checkKey k = true) : Valid k := by
  simp only [checkKey, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true', natBeq_false] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩,
    h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, e0⟩, e1⟩, e2⟩, e3⟩ := h
  refine ⟨h1, h2, h3, by omega, h5, h6, by omega, h8, h9, h10, h11, by omega, by omega, by omega, h15, h16, h17,
    by omega, by omega, h20, h21, h22, h23, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ => exact e0
  | 1, _ => exact e1
  | 2, _ => exact e2
  | 3, _ => exact e3

/-- Every key is valid. -/
theorem keys_valid : ∀ n ∈ keys, Valid (unpack n) := fun n hn => valid_of_checkKey _ (keys_checked n hn)

end Cyc43
