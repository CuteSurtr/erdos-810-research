import F6LU3

/-! # (M1) with the literal unordered counts (§3)

For every proper all-C4-rainbow colouring with a finite palette (over ℝ, all counts are casts of natural numbers):
  24·K₂ = n³ + 24e + 48·W_E − 48·P₀ − 48·t₀ − 48·t₃ − E1 − 6·E2      (this is (M1) × 24).
Literal counts:
* `kc C c` = number of edges of colour c, `K2 C = Σ_c kc²`;
* `P0 C` = number of unordered pairs {e, f} of distinct edges of the same colour with no G-edge between V(e) and V(f);
* `apex C u T` (u ∈ T is an apex of the triangle T: u ∈ S_χ(T∖u)); `tri0 C`, `tri3 C` = number of triangles
  (3-cliques) with no apex / with three apexes;
* `WE C` (F6LU3).
Proof: `M1_ordered` (F6Count) and the multiplicities S2c = 4K₂, Q0 = 8P₀, T0 = 6t₀, T3 = 6t₃, W2 = 2W_E.
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F6

open Erdos810.F3 Erdos810.F1 RowAverage

/-! ### 2 : 1 over `Sym2` -/

section TwoOne

variable {α : Type*} [DecidableEq α]

theorem fibre_pair (S : Finset (α × α)) (hsw : ∀ q ∈ S, q.swap ∈ S) {q₀ : α × α} (h0 : q₀ ∈ S) :
    S.filter (fun q ↦ s(q.1, q.2) = s(q₀.1, q₀.2)) = {q₀, q₀.swap} := by
  ext q
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  · rintro (rfl | rfl)
    · exact ⟨h0, rfl⟩
    · exact ⟨hsw _ h0, Sym2.eq_swap⟩

/-- A swap-closed off-diagonal finset of pairs is 2 : 1 over its image in `Sym2` (sums). -/
theorem sum_two_one (S : Finset (α × α)) (hsw : ∀ q ∈ S, q.swap ∈ S) (hne : ∀ q ∈ S, q.1 ≠ q.2)
    (g : Sym2 α → ℝ) :
    ∑ q ∈ S, g s(q.1, q.2) = 2 * ∑ z ∈ S.image (fun q ↦ s(q.1, q.2)), g z := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image (fun q : α × α ↦ s(q.1, q.2)))
    (g := fun q : α × α ↦ s(q.1, q.2)) (fun q hq ↦ Finset.mem_image_of_mem _ hq)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
  have hfib := fibre_pair S hsw hq
  have hqne : q ≠ q.swap := fun h ↦ hne q hq (congrArg Prod.fst h)
  calc ∑ i ∈ S with s(i.1, i.2) = s(q.1, q.2), g s(i.1, i.2)
      = ∑ i ∈ ({q, q.swap} : Finset (α × α)), g s(i.1, i.2) := by rw [← hfib]
    _ = 2 * g s(q.1, q.2) := by
        rw [Finset.sum_pair hqne]
        show g s(q.1, q.2) + g s(q.2, q.1) = 2 * g s(q.1, q.2)
        rw [Sym2.eq_swap (a := q.2)]
        ring

/-- The same, for cardinalities. -/
theorem card_two_one (S : Finset (α × α)) (hsw : ∀ q ∈ S, q.swap ∈ S) (hne : ∀ q ∈ S, q.1 ≠ q.2) :
    (S.card : ℝ) = 2 * ((S.image (fun q ↦ s(q.1, q.2))).card : ℝ) := by
  have h := sum_two_one S hsw hne (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

end TwoOne

/-! ### Ordered adjacent pairs and edges -/

section Edges

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj] {C : G.EdgeLabeling K}

/-- Ordered adjacent pairs. -/
noncomputable def adjPairs (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun q ↦ G.Adj q.1 q.2)

omit [DecidableEq V] in
theorem mem_adjPairs {q : V × V} : q ∈ adjPairs G ↔ G.Adj q.1 q.2 := by
  rw [adjPairs, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem image_adjPairs : (adjPairs G).image (fun q ↦ s(q.1, q.2)) = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨q, hq, he⟩
      rw [← SimpleGraph.mem_edgeSet, ← he]
      exact (SimpleGraph.mem_edgeSet G).2 (mem_adjPairs.1 hq)
    · intro h
      exact ⟨(a, b), mem_adjPairs.2 h, rfl⟩

/-- Σ over ordered pairs of a function of the unordered pair supported on edges = 2 · Σ over edges. -/
theorem sum_edges (g : Sym2 V → ℝ) (hg : ∀ e, e ∉ G.edgeSet → g e = 0) :
    ∑ x, ∑ y, g s(x, y) = 2 * ∑ e ∈ G.edgeFinset, g e := by
  have h1 : ∑ x, ∑ y, g s(x, y) = ∑ q ∈ adjPairs G, g s(q.1, q.2) := by
    rw [adjPairs, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
    split_ifs with h
    · rfl
    · exact hg _ (fun h' ↦ h ((SimpleGraph.mem_edgeSet G).1 h'))
  rw [h1, sum_two_one (adjPairs G) (fun q hq ↦ mem_adjPairs.2 (mem_adjPairs.1 hq).symm)
    (fun q hq ↦ (mem_adjPairs.1 hq).ne) g, image_adjPairs]

/-- `[e is an edge of colour c]`. -/
noncomputable def colInd (C : G.EdgeLabeling K) (c : K) (e : Sym2 V) : ℝ := by
  classical exact if ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ = c then 1 else 0

theorem dI_eq_colInd (c : K) (x y : V) : dI C c x y = colInd C c s(x, y) := by
  unfold colInd
  split_ifs with h
  · exact dI_of h
  · exact dI_of_not h

theorem colInd_off {c : K} {e : Sym2 V} (he : e ∉ G.edgeSet) : colInd C c e = 0 := by
  unfold colInd
  split_ifs with h
  · obtain ⟨h1, -⟩ := h
    exact absurd h1 he
  · rfl

theorem colInd_nonneg (c : K) (e : Sym2 V) : 0 ≤ colInd C c e := by
  unfold colInd; split_ifs <;> norm_num

/-- Number of edges of colour `c` (literal). -/
noncomputable def kc (C : G.EdgeLabeling K) (c : K) : ℕ := by
  classical exact (G.edgeFinset.filter (fun e ↦ ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ = c)).card

/-- `K₂ = Σ_c k_c²` (literal). -/
noncomputable def K2 (C : G.EdgeLabeling K) : ℕ := ∑ c, kc C c ^ 2

theorem kc_eq (c : K) : (kc C c : ℝ) = ∑ e ∈ G.edgeFinset, colInd C c e := by
  classical
  unfold kc colInd
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  split_ifs <;> simp

/-- Proper: |S_c| = 2k_c. -/
theorem sc_eq (hp : ProperAtVertices C) (c : K) : sc C c = 2 * (kc C c : ℝ) := by
  unfold sc
  simp only [← sum_dI hp c, dI_eq_colInd]
  rw [sum_edges (colInd C c) (fun e he ↦ colInd_off he), kc_eq]

/-- **S2c = 4K₂.** -/
theorem S2c_eq (hp : ProperAtVertices C) : S2c C = 4 * (K2 C : ℝ) := by
  unfold S2c K2
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ ↦ by rw [sc_eq hp]; ring)

/-! ### Q0 = 8P₀ -/

/-- `e`, `f` are edges of the same colour. -/
def SameCol (C : G.EdgeLabeling K) (e f : Sym2 V) : Prop :=
  ∃ (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet), C ⟨e, he⟩ = C ⟨f, hf⟩

/-- No G-edge between V(e) and V(f). -/
def NoCross (G : SimpleGraph V) (e f : Sym2 V) : Prop := ∀ u ∈ e, ∀ w ∈ f, ¬ G.Adj u w

/-- Ordered pairs (e, f) of distinct same-coloured edges with no G-edge between them. -/
noncomputable def P0pairs (C : G.EdgeLabeling K) : Finset (Sym2 V × Sym2 V) := by
  classical
  exact Finset.filter (fun p : Sym2 V × Sym2 V ↦ p.1 ≠ p.2 ∧ SameCol C p.1 p.2 ∧ NoCross G p.1 p.2)
    (G.edgeFinset ×ˢ G.edgeFinset)

/-- **P₀ (literal)**: the number of unordered pairs {e, f} of distinct edges of the same colour with no G-edge
between them. -/
noncomputable def P0 (C : G.EdgeLabeling K) : ℕ := by
  classical exact ((P0pairs C).image (fun p ↦ s(p.1, p.2))).card

theorem mem_P0pairs {p : Sym2 V × Sym2 V} :
    p ∈ P0pairs C ↔ (p.1 ∈ G.edgeFinset ∧ p.2 ∈ G.edgeFinset) ∧
      (p.1 ≠ p.2 ∧ SameCol C p.1 p.2 ∧ NoCross G p.1 p.2) := by
  classical
  unfold P0pairs
  rw [Finset.mem_filter, Finset.mem_product]

/-- `[no G-edge between V(e) and V(f)]`. -/
noncomputable def Nsym (G : SimpleGraph V) (e f : Sym2 V) : ℝ := by
  classical exact if NoCross G e f then 1 else 0

theorem N_eq (x x' y y' : V) :
    (1 - board G x y) * (1 - board G x' y') * (1 - board G x y') * (1 - board G x' y) =
      Nsym G s(x, x') s(y, y') := by
  unfold Nsym
  split_ifs with h
  · rw [board_of_not (h x (Sym2.mem_mk_left x x') y (Sym2.mem_mk_left y y')),
      board_of_not (h x' (Sym2.mem_mk_right x x') y' (Sym2.mem_mk_right y y')),
      board_of_not (h x (Sym2.mem_mk_left x x') y' (Sym2.mem_mk_right y y')),
      board_of_not (h x' (Sym2.mem_mk_right x x') y (Sym2.mem_mk_left y y'))]
    norm_num
  · unfold NoCross at h
    push Not at h
    obtain ⟨u, hu, w, hw, huw⟩ := h
    rw [Sym2.mem_iff] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> rw [board_of huw] <;> ring

open Classical in
theorem sum_colInd_mul (e f : Sym2 V) :
    ∑ c, colInd C c e * colInd C c f = if SameCol C e f then 1 else 0 := by
  by_cases he : e ∈ G.edgeSet
  · by_cases hf : f ∈ G.edgeSet
    · have h1 : ∀ c, colInd C c e * colInd C c f =
          if C ⟨e, he⟩ = c then (if C ⟨f, hf⟩ = c then 1 else 0) else 0 := by
        intro c
        unfold colInd
        by_cases ha : C ⟨e, he⟩ = c
        · rw [if_pos (⟨he, ha⟩ : ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ = c), if_pos ha, one_mul]
          by_cases hb : C ⟨f, hf⟩ = c
          · rw [if_pos (⟨hf, hb⟩ : ∃ h : f ∈ G.edgeSet, C ⟨f, h⟩ = c), if_pos hb]
          · rw [if_neg (fun ⟨_, hb'⟩ ↦ hb hb' : ¬ ∃ h : f ∈ G.edgeSet, C ⟨f, h⟩ = c), if_neg hb]
        · rw [if_neg (fun ⟨_, ha'⟩ ↦ ha ha' : ¬ ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ = c), if_neg ha,
            zero_mul]
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases hs : C ⟨f, hf⟩ = C ⟨e, he⟩
      · have hs' : SameCol C e f := ⟨he, hf, hs.symm⟩
        rw [if_pos hs, if_pos hs']
      · have hs' : ¬ SameCol C e f := fun ⟨_, _, h3⟩ ↦ hs h3.symm
        rw [if_neg hs, if_neg hs']
    · have hs' : ¬ SameCol C e f := fun ⟨_, h2, _⟩ ↦ hf h2
      rw [if_neg hs']
      exact Finset.sum_eq_zero (fun c _ ↦ by rw [colInd_off hf, mul_zero])
  · have hs' : ¬ SameCol C e f := fun ⟨h1, _, _⟩ ↦ he h1
    rw [if_neg hs']
    exact Finset.sum_eq_zero (fun c _ ↦ by rw [colInd_off he, zero_mul])

theorem nocross_self {e : Sym2 V} (he : e ∈ G.edgeSet) : ¬ NoCross G e e := by
  induction e using Sym2.ind with
  | h a b =>
    intro h
    exact h a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) ((SimpleGraph.mem_edgeSet G).1 he)

/-- Q0 as a double sum over (ordered pairs of) edges. -/
theorem Q0_edges : Q0 C = 4 * ∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset,
    (∑ c, colInd C c e * colInd C c f) * Nsym G e f := by
  have hA : Q0 C = ∑ c, ∑ x, ∑ x', ∑ y, ∑ y',
      colInd C c s(x, x') * (colInd C c s(y, y') * Nsym G s(x, x') s(y, y')) := by
    unfold Q0 Qs
    refine Finset.sum_congr rfl (fun c _ ↦ Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl
      (fun x' _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ ?_)))))
    show dI C c x x' * dI C c y y' * ((1 - board G x y) * (1 - board G x' y') *
      (1 - board G x y') * (1 - board G x' y)) = _
    rw [dI_eq_colInd, dI_eq_colInd, N_eq, mul_assoc]
  have hB : ∀ (c : K) (x x' : V), ∑ y, ∑ y',
      colInd C c s(x, x') * (colInd C c s(y, y') * Nsym G s(x, x') s(y, y')) =
      colInd C c s(x, x') * (2 * ∑ f ∈ G.edgeFinset, colInd C c f * Nsym G s(x, x') f) := by
    intro c x x'
    rw [← sum_edges (fun f ↦ colInd C c f * Nsym G s(x, x') f)
      (fun f hf ↦ by simp only [colInd_off hf, zero_mul])]
    simp only [Finset.mul_sum]
  have hC : ∀ c : K, ∑ x, ∑ x', colInd C c s(x, x') *
      (2 * ∑ f ∈ G.edgeFinset, colInd C c f * Nsym G s(x, x') f) =
      2 * ∑ e ∈ G.edgeFinset, colInd C c e * (2 * ∑ f ∈ G.edgeFinset, colInd C c f * Nsym G e f) :=
    fun c ↦ sum_edges (fun e ↦ colInd C c e * (2 * ∑ f ∈ G.edgeFinset, colInd C c f * Nsym G e f))
      (fun e he ↦ by simp only [colInd_off he, zero_mul])
  have hD : ∀ c : K,
      2 * ∑ e ∈ G.edgeFinset, colInd C c e * (2 * ∑ f ∈ G.edgeFinset, colInd C c f * Nsym G e f) =
      ∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset, 4 * (colInd C c e * colInd C c f * Nsym G e f) := by
    intro c
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ ↦ Finset.sum_congr rfl (fun f _ ↦ by ring))
  rw [hA]
  simp only [hB, hC, hD]
  have hR : ∀ e f : Sym2 V, (∑ c, colInd C c e * colInd C c f) * Nsym G e f =
      ∑ c, colInd C c e * colInd C c f * Nsym G e f := fun e f ↦ Finset.sum_mul _ _ _
  simp only [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  rw [Finset.sum_comm]

open Classical in
/-- Σ over ordered edge pairs of [same colour]·[no cross edge] = #P0pairs. -/
theorem sum_P0pairs : ∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset,
    (if SameCol C e f then (1 : ℝ) else 0) * Nsym G e f = ((P0pairs C).card : ℝ) := by
  unfold P0pairs
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun e he ↦ Finset.sum_congr rfl (fun f _ ↦ ?_))
  unfold Nsym
  have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 he
  by_cases h1 : SameCol C e f
  · by_cases h2 : NoCross G e f
    · have hne : e ≠ f := fun h ↦ nocross_self he' (by rw [← h] at h2; exact h2)
      simp [h1, h2, hne]
    · simp [h1, h2]
  · simp [h1]

/-- **Q0 = 8P₀.** -/
theorem Q0_eq : Q0 C = 8 * (P0 C : ℝ) := by
  classical
  have hsw : ∀ q ∈ P0pairs C, q.swap ∈ P0pairs C := by
    intro q hq
    rw [mem_P0pairs] at hq ⊢
    obtain ⟨⟨h1, h2⟩, h3, ⟨ha, hb, hc⟩, h5⟩ := hq
    exact ⟨⟨h2, h1⟩, h3.symm, ⟨hb, ha, hc.symm⟩, fun u hu w hw hadj ↦ h5 w hw u hu hadj.symm⟩
  have hne : ∀ q ∈ P0pairs C, q.1 ≠ q.2 := fun q hq ↦ (mem_P0pairs.1 hq).2.1
  rw [Q0_edges]
  simp only [sum_colInd_mul]
  rw [sum_P0pairs, card_two_one (P0pairs C) hsw hne]
  unfold P0
  ring

/-! ### T0 = 6t₀, T3 = 6t₃ -/

/-- `u` is an apex of the vertex set `T`: `u ∈ S_χ(vw)` for the other two vertices v ≠ w of `T`. -/
def apex (C : G.EdgeLabeling K) (u : V) (T : Finset V) : Prop :=
  ∃ v w, v ∈ T ∧ w ∈ T ∧ v ≠ u ∧ w ≠ u ∧ v ≠ w ∧ Meets C v w u

/-- **t₀ (literal)**: triangles with no apex. -/
noncomputable def tri0 (C : G.EdgeLabeling K) : ℕ := by
  classical exact ((G.cliqueFinset 3).filter (fun T ↦ ∀ u ∈ T, ¬ apex C u T)).card

/-- **t₃ (literal)**: triangles all of whose three vertices are apexes. -/
noncomputable def tri3 (C : G.EdgeLabeling K) : ℕ := by
  classical exact ((G.cliqueFinset 3).filter (fun T ↦ ∀ u ∈ T, apex C u T)).card

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [DecidableRel G.Adj] in
theorem meets_symm {v w u : V} (h : Meets C v w u) : Meets C w v u := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1.symm, h2⟩

omit [Fintype V] [Fintype K] [DecidableEq K] [DecidableRel G.Adj] in
theorem apex_iff {u v w : V} {T : Finset V} (hT : T = {u, v, w}) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : apex C u T ↔ Meets C v w u := by
  subst hT
  constructor
  · rintro ⟨a, b, ha, hb, hau, hbu, hab, hm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl
    · exact absurd rfl hau
    · rcases hb with rfl | rfl | rfl
      · exact absurd rfl hbu
      · exact absurd rfl hab
      · exact hm
    · rcases hb with rfl | rfl | rfl
      · exact absurd rfl hbu
      · exact meets_symm hm
      · exact absurd rfl hab
  · intro h
    exact ⟨v, w, by simp, by simp, huv.symm, huw.symm, hvw, h⟩

theorem Mf_ind (y z x : V) [Decidable (Meets C y z x)] : Mf C y z x = if Meets C y z x then 1 else 0 := by
  by_cases h : Meets C y z x
  · rw [if_pos h, Mf_of_meets h]
  · rw [if_neg h, Mf_of_not_meets h]

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [DecidableRel G.Adj] in
theorem sum4_rot {α β : Type*} [Fintype α] (s : Finset β) (F : α → α → α → β → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ T ∈ s, F x y z T = ∑ T ∈ s, ∑ x, ∑ y, ∑ z, F x y z T := by
  calc ∑ x, ∑ y, ∑ z, ∑ T ∈ s, F x y z T = ∑ x, ∑ y, ∑ T ∈ s, ∑ z, F x y z T :=
        Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_comm))
    _ = ∑ x, ∑ T ∈ s, ∑ y, ∑ z, F x y z T := Finset.sum_congr rfl (fun x _ ↦ Finset.sum_comm)
    _ = ∑ T ∈ s, ∑ x, ∑ y, ∑ z, F x y z T := Finset.sum_comm

omit [Fintype K] [DecidableEq K] in
/-- **6 : 1**: Σ over ordered triangles of a function of the vertex set = 6 · Σ over triangles. -/
theorem Ts_sym (g : Finset V → ℝ) :
    Ts G (fun x y z ↦ g {x, y, z}) = 6 * ∑ T ∈ G.cliqueFinset 3, g T := by
  classical
  -- pointwise
  have hpt : ∀ x y z : V, Tr G x y z * g {x, y, z} = ∑ T ∈ G.cliqueFinset 3,
      (if x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z then g T else 0) := by
    intro x y z
    by_cases htri : G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
    · obtain ⟨hxy, hyz, hzx⟩ := htri
      have hT : ({x, y, z} : Finset V) ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
        exact ⟨hxy, hzx.symm, hyz⟩
      rw [Finset.sum_eq_single ({x, y, z} : Finset V)]
      · rw [if_pos ⟨by simp, by simp, by simp, hxy.ne, hyz.ne, hzx.ne.symm⟩]
        unfold Tr
        rw [board_of hxy, board_of hyz, board_of hzx]
        ring
      · intro T hT' hne
        rw [if_neg]
        rintro ⟨hx, hy, hz, -, -, -⟩
        apply hne
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        · rw [(SimpleGraph.mem_cliqueFinset_iff.1 hT').card_eq,
            (SimpleGraph.mem_cliqueFinset_iff.1 hT).card_eq]
      · intro h
        exact absurd hT h
    · have h0 : Tr G x y z = 0 := by
        unfold Tr
        by_cases hxy : G.Adj x y
        · by_cases hyz : G.Adj y z
          · have hzx : ¬ G.Adj z x := fun h ↦ htri ⟨hxy, hyz, h⟩
            rw [board_of_not hzx, mul_zero]
          · rw [board_of_not hyz, mul_zero, zero_mul]
        · rw [board_of_not hxy, zero_mul, zero_mul]
      rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero (fun T hT ↦ ?_)
      rw [if_neg]
      rintro ⟨hx, hy, hz, hxy, hyz, hxz⟩
      have hc := (SimpleGraph.mem_cliqueFinset_iff.1 hT).isClique
      exact htri ⟨hc (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy,
        hc (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hz) hyz,
        hc (Finset.mem_coe.2 hz) (Finset.mem_coe.2 hx) hxz.symm⟩
  -- count of orderings
  have hcnt : ∀ T ∈ G.cliqueFinset 3, ∑ x, ∑ y, ∑ z,
      (if x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z then g T else 0) = 6 * g T := by
    intro T hT
    have hz : ∀ x y : V, ∑ z, (if x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z then g T else 0) =
        ∑ z ∈ T, (if x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z then g T else 0) := by
      intro x y
      refine (Finset.sum_subset (Finset.subset_univ T) (fun z _ hz ↦ ?_)).symm
      exact if_neg (fun h ↦ hz h.2.2.1)
    simp only [hz]
    have hy : ∀ x : V, ∑ y, ∑ z ∈ T,
        (if x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z then g T else 0) =
        ∑ y ∈ T, ∑ z ∈ T, (if x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z then g T else 0) := by
      intro x
      refine (Finset.sum_subset (Finset.subset_univ T) (fun y _ hy ↦ ?_)).symm
      exact Finset.sum_eq_zero (fun z _ ↦ if_neg (fun h ↦ hy h.2.1))
    simp only [hy]
    rw [← Finset.sum_subset (Finset.subset_univ T) ?_]
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
        Finset.card_eq_three.1 (SimpleGraph.mem_cliqueFinset_iff.1 hT).card_eq
      simp [Finset.sum_insert, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      try ring
    · intro x _ hx
      exact Finset.sum_eq_zero (fun y _ ↦ Finset.sum_eq_zero (fun z _ ↦ if_neg (fun h ↦ hx h.1)))
  unfold Ts
  simp only [hpt]
  rw [Finset.mul_sum, sum4_rot]
  exact Finset.sum_congr rfl hcnt

/-- Ts depends only on triangles. -/
theorem Ts_congr_tri {f f' : V → V → V → ℝ}
    (h : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → f x y z = f' x y z) : Ts G f = Ts G f' := by
  unfold Ts
  refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl
    (fun z _ ↦ ?_)))
  by_cases hxy : G.Adj x y
  · by_cases hyz : G.Adj y z
    · by_cases hzx : G.Adj z x
      · rw [h x y z hxy hyz hzx]
      · unfold Tr; rw [board_of_not hzx]; ring
    · unfold Tr; rw [board_of_not hyz]; ring
  · unfold Tr; rw [board_of_not hxy]; ring

theorem apex_tri {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    (apex C x {x, y, z} ↔ Meets C y z x) ∧ (apex C y {x, y, z} ↔ Meets C x z y) ∧
      (apex C z {x, y, z} ↔ Meets C x y z) := by
  refine ⟨apex_iff rfl hxy.ne hzx.ne.symm hyz.ne, apex_iff ?_ hxy.ne.symm hyz.ne hzx.ne.symm,
    apex_iff ?_ hzx.ne hyz.ne.symm hxy.ne⟩
  · ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **T0 = 6t₀.** -/
theorem T0_eq : T0 C = 6 * (tri0 C : ℝ) := by
  classical
  have h : T0 C = Ts G (fun x y z ↦ (fun T : Finset V ↦ if ∀ u ∈ T, ¬ apex C u T then (1 : ℝ) else 0)
      {x, y, z}) := by
    unfold T0
    refine Ts_congr_tri (fun x y z hxy hyz hzx ↦ ?_)
    obtain ⟨a1, a2, a3⟩ := apex_tri (C := C) hxy hyz hzx
    show _ = if ∀ u ∈ ({x, y, z} : Finset V), ¬ apex C u {x, y, z} then (1 : ℝ) else 0
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, a1, a2, a3]
    rw [Mf_ind, Mf_ind, Mf_ind]
    by_cases m1 : Meets C y z x <;> by_cases m2 : Meets C x z y <;> by_cases m3 : Meets C x y z <;>
      simp [m1, m2, m3]
  rw [h, Ts_sym (fun T : Finset V ↦ if ∀ u ∈ T, ¬ apex C u T then (1 : ℝ) else 0)]
  unfold tri0
  rw [Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl (fun T _ ↦ ?_)
  beta_reduce
  split_ifs <;> simp

/-- **T3 = 6t₃.** -/
theorem T3_eq : T3 C = 6 * (tri3 C : ℝ) := by
  classical
  have h : T3 C = Ts G (fun x y z ↦ (fun T : Finset V ↦ if ∀ u ∈ T, apex C u T then (1 : ℝ) else 0)
      {x, y, z}) := by
    unfold T3
    refine Ts_congr_tri (fun x y z hxy hyz hzx ↦ ?_)
    obtain ⟨a1, a2, a3⟩ := apex_tri (C := C) hxy hyz hzx
    show _ = if ∀ u ∈ ({x, y, z} : Finset V), apex C u {x, y, z} then (1 : ℝ) else 0
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, a1, a2, a3]
    rw [Mf_ind, Mf_ind, Mf_ind]
    by_cases m1 : Meets C y z x <;> by_cases m2 : Meets C x z y <;> by_cases m3 : Meets C x y z <;>
      simp [m1, m2, m3]
  rw [h, Ts_sym (fun T : Finset V ↦ if ∀ u ∈ T, apex C u T then (1 : ℝ) else 0)]
  unfold tri3
  rw [Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl (fun T _ ↦ ?_)
  beta_reduce
  split_ifs <;> simp

/-- **(M1), literal**: for every proper all-C4-rainbow colouring with a finite palette,
24K₂ = n³ + 24e + 48W_E − 48P₀ − 48t₀ − 48t₃ − E1 − 6E2. -/
theorem M1_literal (hp : ProperAtVertices C) (hr : C.IsRainbowFor (cycleGraph 4)) :
    24 * (K2 C : ℝ) = (Fintype.card V : ℝ) ^ 3 + 24 * (G.edgeFinset.card : ℝ) + 48 * ((WE C).ncard : ℝ)
      - 48 * (P0 C : ℝ) - 48 * (tri0 C : ℝ) - 48 * (tri3 C : ℝ) - E1 G - 6 * E2 C := by
  have h := M1_ordered hp hr
  rw [S2c_eq hp, W2_eq_two_WE, Q0_eq, T0_eq, T3_eq] at h
  linarith

end Edges

end Erdos810.F6
