import CycEnc.Sound

/-!
# Every normalised colouring satisfies the formula

The assignment is built block by block in the order in which the encoder takes its variables.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- The number of absent orbits among `1 .. i`. -/
def absent (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => absent p i + (if p (i + 1) = true then 0 else 1)

/-- A colouring in orbit form, normalised as far as `sym` asks for it (`sym % 2 = 1`: the first present orbit has the
offset 0; `sym / 2 % 2 = 1`: the presence vector is lexicographically at least all its images under multipliers). -/
structure Model (n k sym : Nat) where
  /-- presence of the orbits `1 .. orbs n` -/
  p : Nat → Bool
  /-- offsets -/
  off : Nat → Nat
  off_lt : ∀ d, off d < n
  cycles : ∀ K ∈ rawKeys n, p K.da = true → p K.db = true → (K.o1 ≠ 0 → p K.o1 = true) → (K.o2 ≠ 0 → p K.o2 = true) →
    off K.da ≠ (off K.db + K.dl) % n
  count : absent p (orbs n) + k ≤ orbs n
  first : sym % 2 = 1 → ∀ d, 1 ≤ d → d ≤ orbs n → p d = true → (∀ e, 1 ≤ e → e < d → p e = false) → off d = 0
  lex : sym / 2 % 2 = 1 → ∀ u ∈ units n, ∀ e, 1 ≤ e → e ≤ orbs n →
    (∀ e', 1 ≤ e' → e' < e → p e' = p (orbitOf n (inverse n u * e'))) →
    p (orbitOf n (inverse n u * e)) = true → p e = true

theorem Model.n_pos {n k sym : Nat} (M : Model n k sym) : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.off_lt 0)

variable {n k sym : Nat} (M : Model n k sym)

/-! ## The values of the variables of the orbits -/

/-- What an assignment has to say about the orbits. -/
structure Base (a : Nat → Bool) : Prop where
  x : ∀ d g, 1 ≤ d → d ≤ orbs n → a (X n d g) = (M.p d && decide (M.off d = g % n))
  p : ∀ d, 1 ≤ d → d ≤ orbs n → a (P n d) = M.p d

/-- The values of the variables of the orbits. -/
def Model.val (v : Nat) : Bool :=
  if v ≤ orbs n * n then M.p ((v - 1) / n + 1) && decide (M.off ((v - 1) / n + 1) = (v - 1) % n)
  else M.p (v - orbs n * n)

theorem Model.base_val : Base M M.val where
  x d g h1 h2 := by
    have hn := M.n_pos
    have hm := Nat.mod_lt g hn
    have hr := X_range g h1 h2
    have e0 : X n d g - 1 = g % n + (d - 1) * n := by unfold X; omega
    have e1 : (X n d g - 1) / n + 1 = d := by
      rw [e0, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hm]
      omega
    have e2 : (X n d g - 1) % n = g % n := by
      rw [e0, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [Model.val, if_pos hr.2, e1, e2]
  p d h1 h2 := by
    have e1 : ¬ P n d ≤ orbs n * n := by unfold P; omega
    have e2 : P n d - orbs n * n = d := by unfold P; omega
    rw [Model.val, if_neg e1, e2]

variable {M}

theorem Base.congr {a a' : Nat → Bool} {nv : Nat} (h : Base M a) (hv : baseVars n ≤ nv) (ha : Agree a a' nv) : Base M a' where
  x d g h1 h2 := by rw [ha _ (X_rng g h1 h2 hv).2, h.x d g h1 h2]
  p d h1 h2 := by rw [ha _ (P_rng h1 h2 hv).2, h.p d h1 h2]

/-! ## Extension -/

variable (M)

/-- Every assignment that is right about the orbits can be changed above `nv` so that it satisfies the clauses. -/
def Ext (nv : Nat) (cs : List Cls) : Prop :=
  ∀ a, Base M a → ∃ a', Agree a a' nv ∧ SatAll a' cs

variable {M}

theorem Ext.nil (nv : Nat) : Ext M nv [] := fun a _ => ⟨a, Agree.refl a nv, satAll_nil a⟩

theorem Ext.append {nv nv1 : Nat} {cs ds : List Cls} (hv : baseVars n ≤ nv) (h1 : Ext M nv cs) (hr : Rng cs nv1)
    (hle : nv ≤ nv1) (h2 : Ext M nv1 ds) : Ext M nv (cs ++ ds) := by
  intro a ha
  obtain ⟨b, hab, hb⟩ := h1 a ha
  obtain ⟨c, hbc, hc⟩ := h2 b (ha.congr hv hab)
  exact ⟨c, hab.trans hbc hle, satAll_append.mpr ⟨hb.congr hr hbc, hc⟩⟩

/-! ## Orbits -/

theorem amo_rng {d nv g : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) (hv : baseVars n ≤ nv) (hg : g < n) :
    Rng (amo n d nv g) (nv + (n - 1)) := by
  have hX := X_rng g h1 h2 (show baseVars n ≤ nv + (n - 1) by omega)
  unfold amo
  split
  · split
    · simp only [rng_cons, rngC_pos, rngC_neg, rngC_nil, rng_nil, and_true]
      omega
    · simp only [rng_cons, rngC_pos, rngC_neg, rngC_nil, rng_nil, and_true]
      omega
  · split
    · simp only [rng_cons, rngC_neg, rngC_nil, rng_nil, and_true]
      omega
    · exact rng_nil _

theorem orbitBlock_rng {d nv : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) (hv : baseVars n ≤ nv) :
    Rng (orbitBlock n d nv) (nv + (n - 1)) := by
  have hv' : baseVars n ≤ nv + (n - 1) := by omega
  rw [orbitBlock, rng_cons, rng_append, rngC_neg]
  refine ⟨⟨P_rng h1 h2 hv', rngC_map_pos fun g _ => X_rng g h1 h2 hv'⟩, rng_map fun g _ => ?_,
    rng_flatMap fun g hg => amo_rng h1 h2 hv (List.mem_range.mp hg)⟩
  rw [rngC_neg, rngC_pos]
  exact ⟨X_rng g h1 h2 hv', P_rng h1 h2 hv', rngC_nil _⟩

theorem orbitBlock_ext {d nv : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) (hv : baseVars n ≤ nv) :
    Ext M nv (orbitBlock n d nv) := by
  intro a ha
  let b : Nat → Bool := fun v => if nv < v then M.p d && decide (M.off d ≤ v - nv - 1) else a v
  have hab : Agree a b nv := fun v hle => by
    show (if nv < v then _ else a v) = a v
    rw [if_neg (by omega)]
  have hb := ha.congr hv hab
  have hS : ∀ g, b (nv + 1 + g) = (M.p d && decide (M.off d ≤ g)) := fun g => by
    show (if nv < nv + 1 + g then _ else _) = _
    rw [if_pos (by omega), show nv + 1 + g - nv - 1 = g by omega]
  have hS' : ∀ g, 0 < g → b (nv + g) = (M.p d && decide (M.off d ≤ g - 1)) := fun g hg => by
    have := hS (g - 1)
    rwa [show nv + 1 + (g - 1) = nv + g by omega] at this
  refine ⟨b, hab, ?_⟩
  rw [orbitBlock, satAll_cons, satAll_append]
  refine ⟨?_, satAll_map fun g _ => ?_, satAll_flatMap fun g hg => ?_⟩
  · rw [eval_neg, hb.p d h1 h2]
    cases hp : M.p d with
    | false => rfl
    | true =>
      rw [eval_map_pos b _ _ (M.off d) (List.mem_range.mpr (M.off_lt d))]
      · rfl
      · rw [hb.x d _ h1 h2, hp, Nat.mod_eq_of_lt (M.off_lt d)]
        simp
  · rw [eval_neg, eval_pos, hb.x d g h1 h2, hb.p d h1 h2]
    cases M.p d <;> simp
  · have hg := List.mem_range.mp hg
    have hx := hb.x d g h1 h2
    rw [Nat.mod_eq_of_lt hg] at hx
    unfold amo
    split
    · rw [satAll_cons, eval_neg, eval_pos, hx, hS]
      constructor
      · cases M.p d with
        | false => simp
        | true =>
          simp only [Bool.true_and, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq]
          omega
      · split
        · next h0 =>
          rw [satAll_cons, satAll_cons, eval_neg, eval_pos, eval_neg, eval_neg, hx, hS, hS' g h0]
          refine ⟨?_, ?_, satAll_nil _⟩
          · cases M.p d with
            | false => simp
            | true =>
              simp only [Bool.true_and, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, decide_eq_true_eq]
              omega
          · cases M.p d with
            | false => simp
            | true =>
              simp only [Bool.true_and, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not]
              omega
        · exact satAll_nil _
    · split
      · next h0 =>
        rw [satAll_cons, eval_neg, eval_neg, hx, hS' g h0]
        refine ⟨?_, satAll_nil _⟩
        cases M.p d with
        | false => simp
        | true =>
          simp only [Bool.true_and, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          omega
      · exact satAll_nil _

theorem orbitPart_rng (ds : List Nat) : ∀ nv, (∀ d ∈ ds, 1 ≤ d ∧ d ≤ orbs n) → baseVars n ≤ nv →
    nv ≤ (orbitPart n ds nv).2 ∧ Rng (orbitPart n ds nv).1 (orbitPart n ds nv).2 := by
  induction ds with
  | nil => exact fun nv _ _ => ⟨Nat.le_refl _, rng_nil _⟩
  | cons d ds ih =>
    intro nv hd hv
    obtain ⟨i1, i2⟩ := ih (nv + (n - 1)) (fun e he => hd e (by simp [he])) (by omega)
    have hd0 := hd d (by simp)
    simp only [orbitPart]
    refine ⟨by omega, rng_append.mpr ⟨(orbitBlock_rng hd0.1 hd0.2 hv).mono i1, i2⟩⟩

theorem orbitPart_ext (ds : List Nat) : ∀ nv, (∀ d ∈ ds, 1 ≤ d ∧ d ≤ orbs n) → baseVars n ≤ nv →
    Ext M nv (orbitPart n ds nv).1 := by
  induction ds with
  | nil => exact fun nv _ _ => Ext.nil nv
  | cons d ds ih =>
    intro nv hd hv
    have hd0 := hd d (by simp)
    simp only [orbitPart]
    exact Ext.append hv (orbitBlock_ext hd0.1 hd0.2 hv) (orbitBlock_rng hd0.1 hd0.2 hv) (by omega)
      (ih (nv + (n - 1)) (fun e he => hd e (by simp [he])) (by omega))

/-! ## Forbidden differences -/

/-- All numbers of variables of a state of the key part are in range. -/
structure KeyRng (nv0 : Nat) (st : KeyState) : Prop where
  le : nv0 ≤ st.nv
  yv : ∀ (t : Nat × Nat × Nat) (v : Nat), st.yv[t]? = some v → 1 ≤ v ∧ v ≤ st.nv
  out : ∀ b ∈ st.out, Rng b st.nv

theorem forbid_rng {y nv : Nat} {q : Key} (hq : q.InRange n) (hv : baseVars n ≤ nv) (hy : 1 ≤ y ∧ y ≤ nv) :
    RngC (forbid n y q) nv := by
  have h1 := hq.o1_le
  have h2 := hq.o2_le
  rw [forbid, rngC_neg, rngC_append]
  refine ⟨hy, ?_, ?_⟩
  · split
    · exact rngC_nil _
    · exact rngC_neg.mpr ⟨P_rng (by omega) h1 hv, rngC_nil _⟩
  · split
    · exact rngC_nil _
    · exact rngC_neg.mpr ⟨P_rng (by omega) h2 hv, rngC_nil _⟩

theorem defY_rng {y nv : Nat} {q : Key} (hq : q.InRange n) (hv : baseVars n ≤ nv) (hy : 1 ≤ y ∧ y ≤ nv) :
    Rng (defY n y q) nv := by
  refine rng_map fun g _ => ?_
  rw [rngC_neg, rngC_neg, rngC_pos]
  exact ⟨X_rng _ hq.da_pos hq.da_le hv, X_rng _ hq.db_pos hq.db_le hv, hy, rngC_nil _⟩

theorem keyStep_rng {nv0 : Nat} {st : KeyState} {q : Key} (h : KeyRng nv0 st) (hq : q.InRange n)
    (hv : baseVars n ≤ nv0) : KeyRng nv0 (keyStep n st q) := by
  have hle := h.le
  have hv1 : baseVars n ≤ st.nv := by omega
  have hv2 : baseVars n ≤ st.nv + 1 := by omega
  unfold keyStep
  split
  · next y hy =>
    have hy' := h.yv _ _ hy
    refine ⟨h.le, h.yv, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact rng_cons.mpr ⟨forbid_rng hq hv1 hy', rng_nil _⟩
    · exact h.out b hb
  · refine ⟨by show nv0 ≤ st.nv + 1; omega, fun t v hv' => ?_, fun b hb => ?_⟩
    · rw [Std.HashMap.getElem?_insert] at hv'
      split at hv'
      · obtain rfl := Option.some.inj hv'
        exact ⟨by omega, Nat.le_refl _⟩
      · have := h.yv t v hv'
        exact ⟨this.1, by show v ≤ st.nv + 1; omega⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · rw [rng_append, rng_cons]
        have hy : 1 ≤ st.nv + 1 ∧ st.nv + 1 ≤ st.nv + 1 := ⟨by omega, Nat.le_refl _⟩
        exact ⟨defY_rng hq hv2 hy, forbid_rng hq hv2 hy, rng_nil _⟩
      · exact (h.out b hb).mono (by show st.nv ≤ st.nv + 1; omega)

theorem keyFold_rng {nv0 : Nat} (ks : List Key) : ∀ st, KeyRng nv0 st → (∀ q ∈ ks, Key.InRange n q) → baseVars n ≤ nv0 →
    KeyRng nv0 (ks.foldl (keyStep n) st) := by
  induction ks with
  | nil => exact fun st h _ _ => h
  | cons q ks ih =>
    intro st h hq hv
    exact ih _ (keyStep_rng h (hq q (by simp)) hv) (fun r hr => hq r (by simp [hr])) hv

theorem keyInit_rng (nv0 : Nat) : KeyRng nv0 ⟨nv0, ∅, []⟩ where
  le := Nat.le_refl _
  yv t v h := by simp at h
  out b hb := absurd hb (by simp)

variable (M)

/-- The meaning of the auxiliary variable of a triple. -/
def Model.sem (t : Nat × Nat × Nat) : Bool :=
  M.p t.1 && (M.p t.2.1 && decide (M.off t.1 = (M.off t.2.1 + t.2.2) % n))

/-- What an assignment has to say about a state of the key part. -/
structure KeySat (nv0 : Nat) (a0 : Nat → Bool) (st : KeyState) (a : Nat → Bool) : Prop where
  agree : Agree a0 a nv0
  yv : ∀ (t : Nat × Nat × Nat) (v : Nat), st.yv[t]? = some v → a v = M.sem t
  out : ∀ b ∈ st.out, SatAll a b

variable {M}

theorem forbid_sat {a : Nat → Bool} {y : Nat} {q : Key} (hb : Base M a) (hq : q ∈ rawKeys n)
    (hy : a y = M.sem (q.da, q.db, q.dl)) : CNF.Clause.eval a (forbid n y q) = true := by
  have hr := rawKeys_range hq
  have hc := M.cycles q hq
  rw [forbid, eval_neg, eval_clause_append, hy, Model.sem]
  cases h1 : M.p q.da with
  | false => rfl
  | true =>
    cases h2 : M.p q.db with
    | false => rfl
    | true =>
      by_cases g1 : q.o1 ≠ 0 ∧ M.p q.o1 = false
      · have : CNF.Clause.eval a (if q.o1 = 0 then [] else [neg (P n q.o1)]) = true := by
          rw [if_neg g1.1, eval_neg, hb.p _ (by omega) hr.o1_le, g1.2]
          rfl
        simp [this]
      · by_cases g2 : q.o2 ≠ 0 ∧ M.p q.o2 = false
        · have : CNF.Clause.eval a (if q.o2 = 0 then [] else [neg (P n q.o2)]) = true := by
            rw [if_neg g2.1, eval_neg, hb.p _ (by omega) hr.o2_le, g2.2]
            rfl
          simp [this]
        · have r1 : q.o1 ≠ 0 → M.p q.o1 = true := fun h => by
            cases hp : M.p q.o1 with
            | true => rfl
            | false => exact absurd ⟨h, hp⟩ g1
          have r2 : q.o2 ≠ 0 → M.p q.o2 = true := fun h => by
            cases hp : M.p q.o2 with
            | true => rfl
            | false => exact absurd ⟨h, hp⟩ g2
          have := hc h1 h2 r1 r2
          simp [this]

theorem defY_sat {a : Nat → Bool} {y : Nat} {q : Key} (hb : Base M a) (hq : q ∈ rawKeys n)
    (hy : a y = M.sem (q.da, q.db, q.dl)) : SatAll a (defY n y q) := by
  have hr := rawKeys_range hq
  refine satAll_map fun g hg => ?_
  have hg := List.mem_range.mp hg
  have hdl := hr.dl_lt
  have e : ((g + n - q.dl) % n + q.dl) % n = g := by
    rw [Nat.mod_add_mod, show g + n - q.dl + q.dl = g + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hg]
  rw [eval_neg, eval_neg, eval_pos, hb.x _ _ hr.da_pos hr.da_le, hb.x _ _ hr.db_pos hr.db_le, hy, Model.sem,
    Nat.mod_eq_of_lt hg]
  cases M.p q.da <;> cases M.p q.db <;> simp
  by_cases h1 : M.off q.da = g
  · by_cases h2 : M.off q.db = (g + n - q.dl) % n
    · right; right
      rw [h1, h2, e]
    · right; left; exact h2
  · left; exact h1

theorem keyStep_sat {nv0 : Nat} {a0 a : Nat → Bool} {st : KeyState} {q : Key} (hv : baseVars n ≤ nv0) (h0 : Base M a0)
    (hr : KeyRng nv0 st) (h : KeySat M nv0 a0 st a) (hq : q ∈ rawKeys n) :
    ∃ a', KeySat M nv0 a0 (keyStep n st q) a' := by
  have hle := hr.le
  unfold keyStep
  split
  · next y hy =>
    refine ⟨a, h.agree, h.yv, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact satAll_cons.mpr ⟨forbid_sat (h0.congr hv h.agree) hq (h.yv _ _ hy), satAll_nil _⟩
    · exact h.out b hb
  · let a' : Nat → Bool := fun v => if v = st.nv + 1 then M.sem (q.da, q.db, q.dl) else a v
    have hab : Agree a a' st.nv := fun v hv' => by
      show (if v = st.nv + 1 then _ else a v) = a v
      rw [if_neg (by omega)]
    have hy : a' (st.nv + 1) = M.sem (q.da, q.db, q.dl) := by
      show (if st.nv + 1 = st.nv + 1 then _ else _) = _
      rw [if_pos rfl]
    have hagree : Agree a0 a' nv0 := h.agree.trans hab hle
    have hb' : Base M a' := h0.congr hv hagree
    refine ⟨a', hagree, fun t v ht => ?_, fun b hb => ?_⟩
    · rw [Std.HashMap.getElem?_insert] at ht
      split at ht
      · next e =>
        obtain rfl := Option.some.inj ht
        rw [hy, ← eq_of_beq e]
      · rw [hab v (hr.yv t v ht).2, h.yv t v ht]
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact satAll_append.mpr ⟨defY_sat hb' hq hy, satAll_cons.mpr ⟨forbid_sat hb' hq hy, satAll_nil _⟩⟩
      · exact (h.out b hb).congr (hr.out b hb) hab

theorem keyFold_sat {nv0 : Nat} {a0 : Nat → Bool} (hv : baseVars n ≤ nv0) (h0 : Base M a0) (ks : List Key) :
    ∀ st a, KeyRng nv0 st → KeySat M nv0 a0 st a → (∀ q ∈ ks, q ∈ rawKeys n) →
      ∃ a', KeySat M nv0 a0 (ks.foldl (keyStep n) st) a' := by
  induction ks with
  | nil => exact fun st a _ h _ => ⟨a, h⟩
  | cons q ks ih =>
    intro st a hr h hq
    have hq0 := hq q (by simp)
    obtain ⟨a', h'⟩ := keyStep_sat hv h0 hr h hq0
    exact ih _ a' (keyStep_rng hr (rawKeys_range hq0) hv) h' fun r hr' => hq r (by simp [hr'])

theorem flatten_rng {bs : List (List Cls)} {nv : Nat} (h : ∀ b ∈ bs, Rng b nv) : Rng bs.reverse.flatten nv := by
  intro c hc
  obtain ⟨b, hb, hcb⟩ := List.mem_flatten.mp hc
  exact h b (List.mem_reverse.mp hb) c hcb

theorem keyPart_rng {nv : Nat} {ks : List Key} (hv : baseVars n ≤ nv) (hq : ∀ q ∈ ks, q ∈ rawKeys n) :
    nv ≤ (keyPart n ks nv).nv ∧ Rng (keyPart n ks nv).out.reverse.flatten (keyPart n ks nv).nv := by
  have h := keyFold_rng ks ⟨nv, ∅, []⟩ (keyInit_rng nv) (fun q h => rawKeys_range (hq q h)) hv
  exact ⟨h.le, flatten_rng h.out⟩

theorem keyPart_ext {nv : Nat} {ks : List Key} (hv : baseVars n ≤ nv) (hq : ∀ q ∈ ks, q ∈ rawKeys n) :
    Ext M nv (keyPart n ks nv).out.reverse.flatten := by
  intro a ha
  obtain ⟨a', h⟩ := keyFold_sat hv ha ks ⟨nv, ∅, []⟩ a (keyInit_rng nv)
    ⟨Agree.refl a nv, fun t v h => by simp at h, fun b hb => absurd hb (by simp)⟩ hq
  refine ⟨a', h.agree, fun c hc => ?_⟩
  obtain ⟨b, hb, hcb⟩ := List.mem_flatten.mp hc
  exact h.out b (List.mem_reverse.mp hb) c hcb

end CycEnc
