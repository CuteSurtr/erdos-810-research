import F3Thm5
import F6Bilin

/-! # the exact finite identities (M1), (M2) in ordered form

Setting: finite `V` (n = |V|), finite palette `K`, `G` a simple graph, `C` a proper edge-colouring,
all C4 rainbow ("B").  All quantities are real sums of 0/1 indicators over ORDERED tuples, diagonals included:
* `A x y = board G x y` (adjacency, A_xx = 0), `I x c = incF C x c = [x ∈ S_c]` (F3),
  `dI C c x y = [xy ∈ E, χ(xy) = c]` (dart of colour c);
* `sc c = Σ_x I(x,c) = |S_c|`, `S2c = Σ_c sc² (= 4K₂)`, `Δ = Σ_{x,y,c} A_xy I_xc I_yc`;
* `Mf y z x = Σ_c dI c y z · I x c = [yz ∈ E, x ∈ S_χ(yz)]` ("x is an apex for the edge yz");
* `Tr x y z = A_xy A_yz A_zx` (ordered triangle), `OT = Σ Tr` (= 6t),
  `W2 = Σ Tr·Mf(x,z,y)·Mf(x,y,z)` (= 2W_E: ordered (x₀,v,v') with v ∈ S_χ(x₀v'), v' ∈ S_χ(x₀v)),
  `T0 = Σ Tr(1−α)(1−β)(1−γ)`, `T3 = Σ Tr αβγ` (α = Mf y z x, β = Mf x z y, γ = Mf x y z: the three apex
  indicators; = 6t₀, 6t₃), `AP = Σ A_xy A_xz Mf(y,z,x)` (ordered apex incidences, = 2·Σ_T a(T));
* `Q0 = Σ_{c,x,x',y,y'} dI c x x' dI c y y' (1−A_xy)(1−A_x'y')(1−A_xy')(1−A_x'y)` (ordered pairs of
  distinct c-edges with no cross edge, = 8P₀);
* `E1 = Σ(1−2A_xy)(1−2A_yz)(1−2A_zx)`, `E2 = Σ(1−2A_xy)(1−2I_xc)I_yc`, `E3 = Σ(1−2A_xy)I_xc(1−I_yc)`.

Main results (proper + B): `delta_identity` 4Δ = S2c + 4e − Q0 + 4AP (Lemmas 2–3, ordered);
`apex_identity` 3AP = OT + 3W2 − T0 − T3 (Lemma 4, ordered; proper only);
`E1_expand`, `E2_expand`, `E3_expand`; `M1_ordered`, `M2_ordered` (§3, ordered form, ×6 / ×12):
  6·S2c = n³ + 24e + 24W2 − 6Q0 − 8T0 − 8T3 − E1 − 6E2,
  6·S2c + 12S₂ − 12ne = n³ + 24e + 24W2 − 6Q0 − 8T0 − 8T3 − E1 − 12E3;
`W2_eq_zero_of_localStar` (Lemma 5: star ⇒ W2 = 0), `two_e_sq_le` ((2e)² ≤ |K|·S2c).
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F6

open Erdos810.F3 Erdos810.F1 RowAverage

section Basic

variable {V K : Type*} {G : SimpleGraph V}

/-- Dart indicator of colour `c`: `[x ~ y ∧ χ(xy) = c]`. -/
noncomputable def dI (C : G.EdgeLabeling K) (c : K) (x y : V) : ℝ := by
  classical exact if AdjOfColor C c x y then 1 else 0

theorem dI_of {C : G.EdgeLabeling K} {c : K} {x y : V} (h : AdjOfColor C c x y) : dI C c x y = 1 := by
  simp [dI, h]

theorem dI_of_not {C : G.EdgeLabeling K} {c : K} {x y : V} (h : ¬ AdjOfColor C c x y) :
    dI C c x y = 0 := by
  simp [dI, h]

theorem dI_symm (C : G.EdgeLabeling K) (c : K) (x y : V) : dI C c x y = dI C c y x := by
  by_cases h : AdjOfColor C c x y
  · rw [dI_of h, dI_of h.symm]
  · rw [dI_of_not h, dI_of_not (fun h' ↦ h h'.symm)]

theorem dI_nonneg (C : G.EdgeLabeling K) (c : K) (x y : V) : 0 ≤ dI C c x y := by
  by_cases h : AdjOfColor C c x y
  · rw [dI_of h]; norm_num
  · rw [dI_of_not h]

theorem adj_of_adjOfColor {C : G.EdgeLabeling K} {c : K} {x y : V} (h : AdjOfColor C c x y) :
    G.Adj x y := by
  obtain ⟨h, -⟩ := h
  exact h

theorem board_of {x y : V} (h : G.Adj x y) : board G x y = 1 := by simp [board, h]

theorem board_of_not {x y : V} (h : ¬ G.Adj x y) : board G x y = 0 := by simp [board, h]

theorem board_self (x : V) : board G x x = 0 := board_of_not (G.irrefl)

theorem adj_of_board_ne {x y : V} (h : board G x y ≠ 0) : G.Adj x y := by
  by_contra h'
  exact h (board_of_not h')

theorem dI_mul_board (C : G.EdgeLabeling K) (c : K) (x y : V) :
    dI C c x y * board G x y = dI C c x y := by
  by_cases h : AdjOfColor C c x y
  · rw [dI_of h, board_of (adj_of_adjOfColor h)]; norm_num
  · rw [dI_of_not h, zero_mul]

theorem dI_self (C : G.EdgeLabeling K) (c : K) (x : V) : dI C c x x = 0 :=
  dI_of_not (fun h ↦ G.irrefl (adj_of_adjOfColor h))

/-- A 4-cycle `a b c d` whose opposite edges `ab`, `cd` have the same colour is not rainbow
(same proof as F2's `rainbow_two`). -/
theorem rainbow_two {C : G.EdgeLabeling K} (hr : C.IsRainbowFor (cycleGraph 4)) {k : K}
    {a b c d : V} (hab : AdjOfColor C k a b) (hcd : AdjOfColor C k c d) (hbc : G.Adj b c)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨hab', hk⟩ := hab
  obtain ⟨hcd', hk'⟩ := hcd
  have h := EdgeLabeling.isRainbowFor_cycleGraph_four_iff.mp hr a b c d hab' hbc hcd' hda hac hbd
  rw [hk, hk'] at h
  simp at h

end Basic

section Count

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj]

theorem incF_of {C : G.EdgeLabeling K} {x : V} {c : K} (h : ∃ y, AdjOfColor C c x y) :
    incF C x c = 1 := by
  rw [incF_eq, if_pos (mem_col.2 h)]

theorem incF_of_not {C : G.EdgeLabeling K} {x : V} {c : K} (h : ¬ ∃ y, AdjOfColor C c x y) :
    incF C x c = 0 := by
  rw [incF_eq, if_neg (fun h' ↦ h (mem_col.1 h'))]

theorem incF_nonneg (C : G.EdgeLabeling K) (x : V) (c : K) : 0 ≤ incF C x c := by
  rw [incF_eq]; split_ifs <;> norm_num

theorem incF_le_one (C : G.EdgeLabeling K) (x : V) (c : K) : incF C x c ≤ 1 := by
  rw [incF_eq]; split_ifs <;> norm_num

theorem dI_mul_incF (C : G.EdgeLabeling K) (c : K) (x y : V) :
    dI C c x y * incF C x c = dI C c x y := by
  by_cases h : AdjOfColor C c x y
  · rw [dI_of h, incF_of ⟨y, h⟩]; norm_num
  · rw [dI_of_not h, zero_mul]

theorem dI_mul_incF' (C : G.EdgeLabeling K) (c : K) (x y : V) :
    dI C c x y * incF C y c = dI C c x y := by
  rw [dI_symm C c x y, dI_mul_incF]

theorem sum_dI {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (c : K) (x : V) :
    ∑ y, dI C c x y = incF C x c := by
  by_cases h : ∃ y, AdjOfColor C c x y
  · obtain ⟨y₀, hy₀⟩ := h
    rw [Finset.sum_eq_single y₀, dI_of hy₀, incF_of ⟨y₀, hy₀⟩]
    · intro b _ hb
      exact dI_of_not (fun h' ↦ hb (hp.unique_color_neighbor h' hy₀))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [incF_of_not h]
    exact Finset.sum_eq_zero (fun y _ ↦ dI_of_not (fun h' ↦ h ⟨y, h'⟩))

theorem sum_dI_colour (C : G.EdgeLabeling K) (x y : V) : ∑ c, dI C c x y = board G x y := by
  by_cases h : G.Adj x y
  · rw [Finset.sum_eq_single (C.get x y h), dI_of ⟨h, rfl⟩, board_of h]
    · intro b _ hb
      exact dI_of_not (fun ⟨h', hc⟩ ↦ hb hc.symm)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [board_of_not h]
    exact Finset.sum_eq_zero (fun c _ ↦ dI_of_not (fun h' ↦ h (adj_of_adjOfColor h')))

theorem sum_incF_colour {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (x : V) :
    ∑ c, incF C x c = (G.degree x : ℝ) := by
  simp only [incF_eq]
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, card_col hp]

theorem sum_degree_real : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem sum_board_col (y : V) : ∑ x, board G x y = (G.degree y : ℝ) := by
  rw [← sum_board_row y]
  exact Finset.sum_congr rfl (fun x _ ↦ board_symm x y)

/-! ### The quadruple sums over pairs of same-coloured darts -/

/-- `Qs C f = Σ_{c,x,x',y,y'} dI c x x' · dI c y y' · f x x' y y'`. -/
noncomputable def Qs (C : G.EdgeLabeling K) (f : V → V → V → V → ℝ) : ℝ :=
  ∑ c, ∑ x, ∑ x', ∑ y, ∑ y', dI C c x x' * dI C c y y' * f x x' y y'

theorem Qs_congr (C : G.EdgeLabeling K) {f g : V → V → V → V → ℝ}
    (h : ∀ c x x' y y', dI C c x x' * dI C c y y' * f x x' y y' =
      dI C c x x' * dI C c y y' * g x x' y y') : Qs C f = Qs C g := by
  unfold Qs
  exact Finset.sum_congr rfl (fun c _ ↦ Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl
    (fun x' _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ h c x x' y y')))))

theorem Qs_ext (C : G.EdgeLabeling K) {f g : V → V → V → V → ℝ}
    (h : ∀ x x' y y', f x x' y y' = g x x' y y') : Qs C f = Qs C g :=
  Qs_congr C (fun c x x' y y' ↦ by rw [h x x' y y'])

theorem Qs_add (C : G.EdgeLabeling K) (f g : V → V → V → V → ℝ) :
    Qs C (fun x x' y y' ↦ f x x' y y' + g x x' y y') = Qs C f + Qs C g := by
  unfold Qs
  simp only [mul_add, Finset.sum_add_distrib]

theorem Qs_sub (C : G.EdgeLabeling K) (f g : V → V → V → V → ℝ) :
    Qs C (fun x x' y y' ↦ f x x' y y' - g x x' y y') = Qs C f - Qs C g := by
  unfold Qs
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem sum4_pair {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F c d a b := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl (fun a _ ↦ Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl (fun c _ ↦ Finset.sum_congr rfl (fun a _ ↦ Finset.sum_comm))
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl (fun c _ ↦ Finset.sum_comm)

/-- Relabel y ↔ y'. -/
theorem Qs_swapY (C : G.EdgeLabeling K) (f : V → V → V → V → ℝ) :
    Qs C f = Qs C (fun x x' y y' ↦ f x x' y' y) := by
  unfold Qs
  refine Finset.sum_congr rfl (fun c _ ↦ Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl
    (fun x' _ ↦ Finset.sum_comm.trans ?_)))
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ by rw [dI_symm C c b a]))

/-- Relabel x ↔ x'. -/
theorem Qs_swapX (C : G.EdgeLabeling K) (f : V → V → V → V → ℝ) :
    Qs C f = Qs C (fun x x' y y' ↦ f x' x y y') := by
  unfold Qs
  refine Finset.sum_congr rfl (fun c _ ↦ Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ Finset.sum_congr rfl
    (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ by rw [dI_symm C c b a]))))

/-- Relabel (x, x') ↔ (y, y'). -/
theorem Qs_pair (C : G.EdgeLabeling K) (f : V → V → V → V → ℝ) :
    Qs C f = Qs C (fun x x' y y' ↦ f y y' x x') := by
  unfold Qs
  refine Finset.sum_congr rfl (fun c _ ↦ (sum4_pair _).trans ?_)
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ Finset.sum_congr rfl
    (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ by ring))))

variable {C : G.EdgeLabeling K}

/-- Summing out the partners x', y'. -/
theorem Qs_collapse (hp : ProperAtVertices C) (h : V → V → ℝ) :
    Qs C (fun x _ y _ ↦ h x y) = ∑ c, ∑ x, ∑ y, incF C x c * incF C y c * h x y := by
  unfold Qs
  refine Finset.sum_congr rfl (fun c _ ↦ Finset.sum_congr rfl (fun x _ ↦ ?_))
  have e1 : ∀ x' y, ∑ y', dI C c x x' * dI C c y y' * h x y = dI C c x x' * incF C y c * h x y := by
    intro x' y
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dI hp]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_dI hp]

/-- `Δ = Σ_{x,y,c} A_xy I_xc I_yc` (= F1's `deltaSum`, ordered adjacent pairs, common colours). -/
noncomputable def deltaR (C : G.EdgeLabeling K) : ℝ :=
  ∑ x, ∑ y, ∑ c, board G x y * incF C x c * incF C y c

/-- `s_c = |S_c|`. -/
noncomputable def sc (C : G.EdgeLabeling K) (c : K) : ℝ := ∑ x, incF C x c

/-- `S2c = Σ_c s_c² (= 4K₂)`. -/
noncomputable def S2c (C : G.EdgeLabeling K) : ℝ := ∑ c, sc C c ^ 2

/-- `Mf y z x = [yz ∈ E and x ∈ S_χ(yz)]`. -/
noncomputable def Mf (C : G.EdgeLabeling K) (y z x : V) : ℝ := ∑ c, dI C c y z * incF C x c

/-- Ordered apex incidences `AP = Σ_{x,y,z} A_xy A_xz Mf(y,z,x)`. -/
noncomputable def AP (C : G.EdgeLabeling K) : ℝ :=
  ∑ x, ∑ y, ∑ z, board G x y * board G x z * Mf C y z x

/-- Ordered pairs of distinct same-coloured edges with no cross edge (= 8P₀). -/
noncomputable def Q0 (C : G.EdgeLabeling K) : ℝ :=
  Qs C (fun x x' y y' ↦ (1 - board G x y) * (1 - board G x' y') * (1 - board G x y') *
    (1 - board G x' y))

theorem Qs_board (hp : ProperAtVertices C) : Qs C (fun x _ y _ ↦ board G x y) = deltaR C := by
  rw [Qs_collapse hp, deltaR,
    sum3_rot2 (fun c x y ↦ incF C x c * incF C y c * board G x y)]
  exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦
    Finset.sum_congr rfl (fun c _ ↦ by ring)))

theorem Qs_one (hp : ProperAtVertices C) : Qs C (fun _ _ _ _ ↦ 1) = S2c C := by
  have h := Qs_collapse hp (fun _ _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [h, S2c]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  rw [sc, sq, Finset.sum_mul_sum]

theorem Qs_same1 (hp : ProperAtVertices C) :
    Qs C (fun x _ y _ ↦ if y = x then 1 else 0) = ∑ c, sc C c := by
  rw [Qs_collapse hp]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  rw [sc]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]
  by_cases h : ∃ y, AdjOfColor C c x y
  · rw [incF_of h]; norm_num
  · rw [incF_of_not h]; norm_num

theorem Qs_same2 (hp : ProperAtVertices C) :
    Qs C (fun x x' y _ ↦ if y = x' then 1 else 0) = ∑ c, sc C c := by
  unfold Qs
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  rw [sc]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have e1 : ∀ x' y, ∑ y', dI C c x x' * dI C c y y' * (if y = x' then (1 : ℝ) else 0)
      = (dI C c x x' * incF C y c) * (if y = x' then (1 : ℝ) else 0) := by
    intro x' y
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dI hp]
  simp only [e1]
  simp only [mul_ite, mul_one, mul_zero]
  have e2 : ∀ x', (∑ y, if y = x' then dI C c x x' * incF C y c else 0) = dI C c x x' := by
    intro x'
    rw [Finset.sum_ite_eq' Finset.univ x', if_pos (Finset.mem_univ _), dI_mul_incF']
  simp only [e2]
  exact sum_dI hp c x

theorem sum_sc (hp : ProperAtVertices C) : ∑ c, sc C c = 2 * (G.edgeFinset.card : ℝ) := by
  unfold sc
  rw [Finset.sum_comm]
  simp only [sum_incF_colour hp]
  exact sum_degree_real

theorem Qs_AP (hp : ProperAtVertices C) :
    Qs C (fun x _ y y' ↦ board G x y * board G x y') = AP C := by
  unfold Qs AP Mf
  have e1 : ∀ (c : K) (x : V), ∑ x', ∑ y, ∑ y', dI C c x x' * dI C c y y' * (board G x y * board G x y')
      = ∑ y, ∑ y', incF C x c * dI C c y y' * (board G x y * board G x y') := by
    intro c x
    rw [sum3_rot2 (fun x' y y' ↦ dI C c x x' * dI C c y y' * (board G x y * board G x y'))]
    refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ ?_))
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_dI hp]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [sum3_rot2 (fun c y y' ↦ incF C x c * dI C c y y' * (board G x y * board G x y'))]
  refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ ?_))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ ↦ by ring)

/-- The pointwise identity behind Lemmas 2–3: for two c-darts xx', yy',
cr = A_xy + A_x'y' + A_xy' + A_x'y equals 1 − [no cross edge] + (A_xy + A_x'y')(A_xy' + A_x'y)
+ [y = x] + [y = x'] (B forbids A_xy A_x'y' = 1 and A_xy' A_x'y = 1 for disjoint c-edges). -/
theorem key_point (hp : ProperAtVertices C) (hr : C.IsRainbowFor (cycleGraph 4))
    (c : K) (x x' y y' : V) :
    dI C c x x' * dI C c y y' *
      (board G x y + board G x' y' + board G x y' + board G x' y) =
    dI C c x x' * dI C c y y' *
      (1 - (1 - board G x y) * (1 - board G x' y') * (1 - board G x y') * (1 - board G x' y)
        + (board G x y + board G x' y') * (board G x y' + board G x' y)
        + ((if y = x then 1 else 0) + (if y = x' then 1 else 0))) := by
  by_cases h1 : AdjOfColor C c x x'
  swap
  · rw [dI_of_not h1]; ring
  by_cases h2 : AdjOfColor C c y y'
  swap
  · rw [dI_of_not h2]; ring
  rw [dI_of h1, dI_of h2]
  have hxx' : x ≠ x' := (adj_of_adjOfColor h1).ne
  by_cases hyx : y = x
  · subst hyx
    have e : y' = x' := hp.unique_color_neighbor h2 h1
    subst e
    rw [if_pos rfl, if_neg hxx', board_self, board_self, board_of (adj_of_adjOfColor h1),
      board_of (adj_of_adjOfColor h1).symm]
    norm_num
  by_cases hyx' : y = x'
  · subst hyx'
    have e : y' = x := hp.unique_color_neighbor h2 h1.symm
    subst e
    rw [if_pos rfl, if_neg hxx'.symm, board_self, board_self, board_of (adj_of_adjOfColor h1),
      board_of (adj_of_adjOfColor h1).symm]
    norm_num
  rw [if_neg hyx, if_neg hyx']
  have hy'x : y' ≠ x := by
    intro h
    rw [h] at h2
    exact hyx' (hp.unique_color_neighbor h2.symm h1)
  have hy'x' : y' ≠ x' := by
    intro h
    rw [h] at h2
    exact hyx (hp.unique_color_neighbor h2.symm h1.symm)
  have hab : board G x y * board G x' y' = 0 := by
    by_cases ha : G.Adj x y
    · by_cases hb : G.Adj x' y'
      · exact (rainbow_two hr h2 h1.symm hb.symm ha hyx' hy'x).elim
      · rw [board_of_not hb, mul_zero]
    · rw [board_of_not ha, zero_mul]
  have hab' : board G x y' * board G x' y = 0 := by
    by_cases ha : G.Adj x y'
    · by_cases hb : G.Adj x' y
      · exact (rainbow_two hr h2.symm h1.symm hb.symm ha hy'x' hyx).elim
      · rw [board_of_not hb, mul_zero]
    · rw [board_of_not ha, zero_mul]
  linear_combination (1 - (board G x y' + board G x' y) + board G x y' * board G x' y) * hab
    + (1 - (board G x y + board G x' y')) * hab'

/-- **Ordered Lemmas 2–3**: 4Δ = S2c + 4e − Q0 + 4AP (proper + B). -/
theorem delta_identity (hp : ProperAtVertices C) (hr : C.IsRainbowFor (cycleGraph 4)) :
    4 * deltaR C = S2c C + 4 * (G.edgeFinset.card : ℝ) - Q0 C + 4 * AP C := by
  -- the four relabelled copies of Δ
  have c1 := Qs_board hp
  have c2 : Qs C (fun _ x' _ y' ↦ board G x' y') = deltaR C := by
    rw [Qs_swapX, Qs_swapY]; exact Qs_board hp
  have c3 : Qs C (fun x _ _ y' ↦ board G x y') = deltaR C := by
    rw [Qs_swapY]; exact Qs_board hp
  have c4 : Qs C (fun _ x' y _ ↦ board G x' y) = deltaR C := by
    rw [Qs_swapX]; exact Qs_board hp
  have hsum : Qs C (fun x x' y y' ↦ board G x y + board G x' y' + board G x y' + board G x' y)
      = 4 * deltaR C := by
    rw [Qs_add C (fun x x' y y' ↦ board G x y + board G x' y' + board G x y') (fun _ x' y _ ↦ board G x' y),
      Qs_add C (fun x x' y y' ↦ board G x y + board G x' y') (fun x _ _ y' ↦ board G x y'),
      Qs_add C (fun x _ y _ ↦ board G x y) (fun _ x' _ y' ↦ board G x' y'), c1, c2, c3, c4]
    ring
  -- the four relabelled copies of AP
  have d1 := Qs_AP hp
  have d2 : Qs C (fun x x' y _ ↦ board G x y * board G x' y) = AP C := by
    rw [Qs_pair, ← Qs_AP hp]
    exact Qs_ext C (fun x x' y y' ↦ by rw [board_symm y x, board_symm y' x])
  have d3 : Qs C (fun x x' y y' ↦ board G x' y' * board G x y') = AP C := by
    rw [Qs_swapY, Qs_pair, ← Qs_AP hp]
    exact Qs_ext C (fun x x' y y' ↦ by rw [board_symm y' x, board_symm y x]; ring)
  have d4 : Qs C (fun _ x' y y' ↦ board G x' y' * board G x' y) = AP C := by
    rw [Qs_swapX, ← Qs_AP hp]
    exact Qs_ext C (fun x x' y y' ↦ by ring)
  have hpp : Qs C (fun x x' y y' ↦ (board G x y + board G x' y') * (board G x y' + board G x' y))
      = 4 * AP C := by
    have e : Qs C (fun x x' y y' ↦ (board G x y + board G x' y') * (board G x y' + board G x' y))
        = Qs C (fun x x' y y' ↦ board G x y * board G x y' + board G x y * board G x' y
            + board G x' y' * board G x y' + board G x' y' * board G x' y) :=
      Qs_ext C (fun x x' y y' ↦ by ring)
    rw [e, Qs_add C (fun x x' y y' ↦ board G x y * board G x y' + board G x y * board G x' y
            + board G x' y' * board G x y') (fun _ x' y y' ↦ board G x' y' * board G x' y),
      Qs_add C (fun x x' y y' ↦ board G x y * board G x y' + board G x y * board G x' y)
        (fun x x' y y' ↦ board G x' y' * board G x y'),
      Qs_add C (fun x _ y y' ↦ board G x y * board G x y') (fun x x' y _ ↦ board G x y * board G x' y),
      d1, d2, d3, d4]
    ring
  have hkey := Qs_congr C (key_point hp hr)
  rw [hsum] at hkey
  simp only [Qs_add, Qs_sub] at hkey
  rw [Qs_one hp, hpp, Qs_same1 hp, Qs_same2 hp, sum_sc hp] at hkey
  rw [Q0]
  linarith

/-! ### Triangles and apexes -/

/-- Ordered triangle indicator. -/
noncomputable def Tr (G : SimpleGraph V) (x y z : V) : ℝ := board G x y * board G y z * board G z x

/-- `Ts f = Σ_{x,y,z} Tr x y z · f x y z`. -/
noncomputable def Ts (G : SimpleGraph V) (f : V → V → V → ℝ) : ℝ := ∑ x, ∑ y, ∑ z, Tr G x y z * f x y z

theorem Tr_swap12 (x y z : V) : Tr G y x z = Tr G x y z := by
  unfold Tr; rw [board_symm y x, board_symm x z, board_symm z y]; ring

theorem Tr_cyc (x y z : V) : Tr G y z x = Tr G x y z := by
  unfold Tr; ring

theorem Ts_ext {f g : V → V → V → ℝ} (h : ∀ x y z, f x y z = g x y z) : Ts G f = Ts G g := by
  unfold Ts
  exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl
    (fun z _ ↦ by rw [h x y z])))

theorem Ts_add (f g : V → V → V → ℝ) :
    Ts G (fun x y z ↦ f x y z + g x y z) = Ts G f + Ts G g := by
  unfold Ts; simp only [mul_add, Finset.sum_add_distrib]

theorem Ts_sub (f g : V → V → V → ℝ) :
    Ts G (fun x y z ↦ f x y z - g x y z) = Ts G f - Ts G g := by
  unfold Ts; simp only [mul_sub, Finset.sum_sub_distrib]

theorem Ts_swap12 (f : V → V → V → ℝ) : Ts G f = Ts G (fun x y z ↦ f y x z) := by
  unfold Ts
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ Finset.sum_congr rfl
    (fun z _ ↦ by rw [Tr_swap12 a b z])))

theorem Ts_cyc (f : V → V → V → ℝ) : Ts G f = Ts G (fun x y z ↦ f y z x) := by
  unfold Ts
  refine (sum3_rot (fun x y z ↦ Tr G x y z * f x y z)).trans ?_
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ Finset.sum_congr rfl
    (fun c _ ↦ by rw [Tr_cyc a b c])))

theorem Ts_cyc' (f : V → V → V → ℝ) : Ts G f = Ts G (fun x y z ↦ f z x y) := by
  unfold Ts
  refine (sum3_rot2 (fun x y z ↦ Tr G x y z * f x y z)).trans ?_
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ Finset.sum_congr rfl
    (fun c _ ↦ by rw [Tr_cyc c a b])))

theorem Mf_symm (y z x : V) : Mf C y z x = Mf C z y x := by
  unfold Mf
  exact Finset.sum_congr rfl (fun c _ ↦ by rw [dI_symm C c y z])

theorem Mf_nonneg (y z x : V) : 0 ≤ Mf C y z x :=
  Finset.sum_nonneg (fun c _ ↦ mul_nonneg (dI_nonneg C c y z) (incF_nonneg C x c))

theorem Mf_le_board (y z x : V) : Mf C y z x ≤ board G y z := by
  rw [← sum_dI_colour C y z]
  exact Finset.sum_le_sum (fun c _ ↦ by
    have h1 := dI_nonneg C c y z
    have h2 := incF_le_one C x c
    nlinarith)

theorem Mf_mul_board (y z x : V) : Mf C y z x * board G y z = Mf C y z x := by
  unfold Mf
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun c _ ↦ by
    rw [mul_right_comm, dI_mul_board])

/-- `OT = Σ Tr` (ordered triangles, = 6t). -/
noncomputable def OT (G : SimpleGraph V) : ℝ := Ts G (fun _ _ _ ↦ 1)

/-- `W2` (= 2W_E): ordered (x₀, v, v') spanning a triangle with v ∈ S_χ(x₀v'), v' ∈ S_χ(x₀v). -/
noncomputable def W2 (C : G.EdgeLabeling K) : ℝ := Ts G (fun x y z ↦ Mf C x z y * Mf C x y z)

/-- `T0` (= 6t₀): ordered triangles with no apex. -/
noncomputable def T0 (C : G.EdgeLabeling K) : ℝ :=
  Ts G (fun x y z ↦ (1 - Mf C y z x) * (1 - Mf C x z y) * (1 - Mf C x y z))

/-- `T3` (= 6t₃): ordered triangles with three apexes. -/
noncomputable def T3 (C : G.EdgeLabeling K) : ℝ :=
  Ts G (fun x y z ↦ Mf C y z x * Mf C x z y * Mf C x y z)

theorem AP_eq_Ts : AP C = Ts G (fun x y z ↦ Mf C y z x) := by
  unfold AP Ts Tr
  refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl
    (fun z _ ↦ ?_)))
  calc board G x y * board G x z * Mf C y z x
      = board G x y * board G x z * (Mf C y z x * board G y z) := by rw [Mf_mul_board]
    _ = board G x y * board G y z * board G z x * Mf C y z x := by rw [board_symm z x]; ring

/-- **Ordered Lemma 4**: 3AP = OT + 3W2 − T0 − T3 (proper colourings). -/
theorem apex_identity : 3 * AP C = OT G + 3 * W2 C - T0 C - T3 C := by
  have hα := (AP_eq_Ts (C := C))
  -- Ts β = Ts α and Ts γ = Ts α
  have hβ : Ts G (fun x y z ↦ Mf C x z y) = AP C := by
    rw [hα, Ts_swap12 (fun x y z ↦ Mf C y z x)]
  have hγ : Ts G (fun x y z ↦ Mf C x y z) = AP C := by
    rw [hα, Ts_cyc' (fun x y z ↦ Mf C y z x)]
  -- the three pair products all equal W2
  have p1 : Ts G (fun x y z ↦ Mf C y z x * Mf C x z y) = W2 C := by
    rw [W2, Ts_cyc' (fun x y z ↦ Mf C x z y * Mf C x y z)]
    exact Ts_ext (fun x y z ↦ by rw [Mf_symm z y x, Mf_symm z x y])
  have p3 : Ts G (fun x y z ↦ Mf C x y z * Mf C y z x) = W2 C := by
    rw [W2, Ts_cyc (fun x y z ↦ Mf C x z y * Mf C x y z)]
    exact Ts_ext (fun x y z ↦ by rw [Mf_symm y x z])
  have hpt : Ts G (fun x y z ↦ Mf C y z x + Mf C x z y + Mf C x y z)
      = Ts G (fun x y z ↦ 1 + (Mf C y z x * Mf C x z y + Mf C x z y * Mf C x y z
          + Mf C x y z * Mf C y z x)
          - (1 - Mf C y z x) * (1 - Mf C x z y) * (1 - Mf C x y z)
          - Mf C y z x * Mf C x z y * Mf C x y z) :=
    Ts_ext (fun x y z ↦ by ring)
  rw [Ts_add, Ts_add, hβ, hγ, ← hα, Ts_sub, Ts_sub, Ts_add, Ts_add, Ts_add, p1, p3] at hpt
  rw [OT, T0, T3]
  rw [W2] at hpt ⊢
  linarith

/-! ### The three expansions -/

/-- `E1 = Σ_{x,y,z}(1−2A_xy)(1−2A_yz)(1−2A_zx)`. -/
noncomputable def E1 (G : SimpleGraph V) : ℝ :=
  ∑ x, ∑ y, ∑ z, (1 - 2 * board G x y) * (1 - 2 * board G y z) * (1 - 2 * board G z x)

/-- `E2 = Σ_{x,y,c}(1−2A_xy)(1−2I_xc)I_yc`. -/
noncomputable def E2 (C : G.EdgeLabeling K) : ℝ :=
  ∑ x, ∑ y, ∑ c, (1 - 2 * board G x y) * (1 - 2 * incF C x c) * incF C y c

/-- `E3 = Σ_{x,y,c}(1−2A_xy)I_xc(1−I_yc)`. -/
noncomputable def E3 (C : G.EdgeLabeling K) : ℝ :=
  ∑ x, ∑ y, ∑ c, (1 - 2 * board G x y) * incF C x c * (1 - incF C y c)

theorem sum_const_real {α : Type*} [Fintype α] (g : ℝ) :
    ∑ _x : α, g = (Fintype.card α : ℝ) * g := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem E1_expand :
    E1 G = (Fintype.card V : ℝ) ^ 3 - 12 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ)
      + 12 * ∑ x, (G.degree x : ℝ) ^ 2 - 8 * OT G := by
  have key : E1 G = (∑ _x : V, ∑ _y : V, ∑ _z : V, (1 : ℝ))
      - 2 * (∑ x, ∑ y, ∑ _z : V, board G x y) - 2 * (∑ _x : V, ∑ y, ∑ z, board G y z)
      - 2 * (∑ x, ∑ _y : V, ∑ z, board G z x)
      + 4 * (∑ x, ∑ y, ∑ z, board G x y * board G y z)
      + 4 * (∑ x, ∑ y, ∑ z, board G y z * board G z x)
      + 4 * (∑ x, ∑ y, ∑ z, board G z x * board G x y)
      - 8 * (∑ x, ∑ y, ∑ z, board G x y * board G y z * board G z x) := by
    unfold E1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦
      Finset.sum_congr rfl (fun z _ ↦ by ring)))
  have s0 : ∑ _x : V, ∑ _y : V, ∑ _z : V, (1 : ℝ) = (Fintype.card V : ℝ) ^ 3 := by
    simp only [sum_const_real]; ring
  have s1 : ∑ x, ∑ y, ∑ _z : V, board G x y
      = (Fintype.card V : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    rw [← sum_board_all]
    simp only [sum_const_real, ← Finset.mul_sum]
  have s2 : ∑ _x : V, ∑ y, ∑ z, board G y z
      = (Fintype.card V : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    rw [sum_const_real, sum_board_all]
  have s3 : ∑ x, ∑ _y : V, ∑ z, board G z x
      = (Fintype.card V : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    rw [← s1, sum3_rot2 (fun x y (_ : V) ↦ board G x y)]
  have q1 : ∑ x, ∑ y, ∑ z, board G x y * board G y z = ∑ x, (G.degree x : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [← Finset.sum_mul_sum, sum_board_col, sum_board_row, sq]
  have q2 : ∑ x, ∑ y, ∑ z, board G y z * board G z x = ∑ x, (G.degree x : ℝ) ^ 2 := by
    rw [← q1, sum3_rot (fun x y z ↦ board G x y * board G y z)]
  have q3 : ∑ x, ∑ y, ∑ z, board G z x * board G x y = ∑ x, (G.degree x : ℝ) ^ 2 := by
    rw [← q1, sum3_rot2 (fun x y z ↦ board G x y * board G y z)]
  have t : ∑ x, ∑ y, ∑ z, board G x y * board G y z * board G z x = OT G := by
    unfold OT Ts Tr
    simp only [mul_one]
  rw [key, s0, s1, s2, s3, q1, q2, q3, t]
  ring

theorem E2_expand (hp : ProperAtVertices C) :
    E2 C = 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) - 2 * ∑ x, (G.degree x : ℝ) ^ 2
      - 2 * S2c C + 4 * deltaR C := by
  have key : E2 C = (∑ _x : V, ∑ y, ∑ c, incF C y c)
      - 2 * (∑ x, ∑ y, ∑ c, board G x y * incF C y c)
      - 2 * (∑ x, ∑ y, ∑ c, incF C x c * incF C y c)
      + 4 * (∑ x, ∑ y, ∑ c, board G x y * incF C x c * incF C y c) := by
    unfold E2
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦
      Finset.sum_congr rfl (fun c _ ↦ by ring)))
  have s1 : ∑ _x : V, ∑ y, ∑ c, incF C y c
      = (Fintype.card V : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    rw [sum_const_real, ← sum_degree_real]
    simp only [sum_incF_colour hp]
  have s2 : ∑ x, ∑ y, ∑ c, board G x y * incF C y c = ∑ x, (G.degree x : ℝ) ^ 2 := by
    simp only [← Finset.mul_sum, sum_incF_colour hp]
    rw [sum_board_right]
    exact Finset.sum_congr rfl (fun y _ ↦ by ring)
  have s3 : ∑ x, ∑ y, ∑ c, incF C x c * incF C y c = S2c C := by
    rw [sum3_rot (fun x y c ↦ incF C x c * incF C y c), S2c]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    rw [sc, sq, Finset.sum_mul_sum]
  rw [key, s1, s2, s3, ← deltaR]
  ring

theorem E3_expand (hp : ProperAtVertices C) :
    E3 C = 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) - S2c C
      - 2 * ∑ x, (G.degree x : ℝ) ^ 2 + 2 * deltaR C := by
  have key : E3 C = (∑ x, ∑ _y : V, ∑ c, incF C x c)
      - (∑ x, ∑ y, ∑ c, incF C x c * incF C y c)
      - 2 * (∑ x, ∑ y, ∑ c, board G x y * incF C x c)
      + 2 * (∑ x, ∑ y, ∑ c, board G x y * incF C x c * incF C y c) := by
    unfold E3
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦
      Finset.sum_congr rfl (fun c _ ↦ by ring)))
  have s1 : ∑ x, ∑ _y : V, ∑ c, incF C x c
      = (Fintype.card V : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    rw [Finset.sum_comm, sum_const_real, ← sum_degree_real]
    simp only [sum_incF_colour hp]
  have s2 : ∑ x, ∑ y, ∑ c, board G x y * incF C x c = ∑ x, (G.degree x : ℝ) ^ 2 := by
    simp only [← Finset.mul_sum, sum_incF_colour hp]
    rw [sum_board_left]
    exact Finset.sum_congr rfl (fun y _ ↦ by ring)
  have s3 : ∑ x, ∑ y, ∑ c, incF C x c * incF C y c = S2c C := by
    rw [sum3_rot (fun x y c ↦ incF C x c * incF C y c), S2c]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    rw [sc, sq, Finset.sum_mul_sum]
  rw [key, s1, s2, s3, ← deltaR]
  ring

/-! ### The master identities (ordered form) -/

/-- **(M1), ordered form** (§3 ×6, with W2 = 2W_E, Q0 = 8P₀, T0 = 6t₀, T3 = 6t₃, S2c = 4K₂):
6·S2c = n³ + 24e + 24W2 − 6Q0 − 8T0 − 8T3 − E1 − 6E2, for every proper all-C4-rainbow colouring. -/
theorem M1_ordered (hp : ProperAtVertices C) (hr : C.IsRainbowFor (cycleGraph 4)) :
    6 * S2c C = (Fintype.card V : ℝ) ^ 3 + 24 * (G.edgeFinset.card : ℝ) + 24 * W2 C - 6 * Q0 C
      - 8 * T0 C - 8 * T3 C - E1 G - 6 * E2 C := by
  have h1 := delta_identity hp hr
  have h2 := apex_identity (C := C)
  have h3 := E1_expand (G := G)
  have h4 := E2_expand hp
  linarith

/-- **(M2), ordered form**:
6·S2c + 12S₂ − 12ne = n³ + 24e + 24W2 − 6Q0 − 8T0 − 8T3 − E1 − 12E3. -/
theorem M2_ordered (hp : ProperAtVertices C) (hr : C.IsRainbowFor (cycleGraph 4)) :
    6 * S2c C + 12 * ∑ x, (G.degree x : ℝ) ^ 2
      - 12 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ)
      = (Fintype.card V : ℝ) ^ 3 + 24 * (G.edgeFinset.card : ℝ) + 24 * W2 C - 6 * Q0 C
      - 8 * T0 C - 8 * T3 C - E1 G - 12 * E3 C := by
  have h1 := delta_identity hp hr
  have h2 := apex_identity (C := C)
  have h3 := E1_expand (G := G)
  have h4 := E3_expand hp
  linarith

/-! ### Signs, star, Cauchy–Schwarz -/

theorem Q0_nonneg : 0 ≤ Q0 C := by
  unfold Q0 Qs
  refine Finset.sum_nonneg (fun c _ ↦ Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun x' _ ↦
    Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun y' _ ↦ ?_)))))
  have h1 := dI_nonneg C c x x'
  have h2 := dI_nonneg C c y y'
  have a1 : 0 ≤ 1 - board G x y := by linarith [(board_mem G x y).2]
  have a2 : 0 ≤ 1 - board G x' y' := by linarith [(board_mem G x' y').2]
  have a3 : 0 ≤ 1 - board G x y' := by linarith [(board_mem G x y').2]
  have a4 : 0 ≤ 1 - board G x' y := by linarith [(board_mem G x' y).2]
  positivity

theorem Tr_nonneg (x y z : V) : 0 ≤ Tr G x y z := by
  unfold Tr
  have := (board_mem G x y).1
  have := (board_mem G y z).1
  have := (board_mem G z x).1
  positivity

theorem T0_nonneg : 0 ≤ T0 C := by
  unfold T0 Ts
  refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun z _ ↦ ?_)))
  have h0 := Tr_nonneg (G := G) x y z
  have a1 : 0 ≤ 1 - Mf C y z x := by linarith [Mf_le_board (C := C) y z x, (board_mem G y z).2]
  have a2 : 0 ≤ 1 - Mf C x z y := by linarith [Mf_le_board (C := C) x z y, (board_mem G x z).2]
  have a3 : 0 ≤ 1 - Mf C x y z := by linarith [Mf_le_board (C := C) x y z, (board_mem G x y).2]
  positivity

theorem T3_nonneg : 0 ≤ T3 C := by
  unfold T3 Ts
  refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun z _ ↦ ?_)))
  have h0 := Tr_nonneg (G := G) x y z
  have a1 := Mf_nonneg (C := C) y z x
  have a2 := Mf_nonneg (C := C) x z y
  have a3 := Mf_nonneg (C := C) x y z
  positivity

theorem W2_nonneg : 0 ≤ W2 C := by
  unfold W2 Ts
  refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun z _ ↦ ?_)))
  have h0 := Tr_nonneg (G := G) x y z
  have a2 := Mf_nonneg (C := C) x z y
  have a3 := Mf_nonneg (C := C) x y z
  positivity

theorem meets_of_Mf_ne {y z x : V} (h : Mf C y z x ≠ 0) : F1.Meets C y z x := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hd : dI C c y z ≠ 0 := fun h' ↦ hc (by rw [h', zero_mul])
  have hi : incF C x c ≠ 0 := fun h' ↦ hc (by rw [h', mul_zero])
  have hd' : AdjOfColor C c y z := by
    by_contra h'
    exact hd (dI_of_not h')
  have hi' : ∃ w, AdjOfColor C c x w := by
    by_contra h'
    exact hi (incF_of_not h')
  exact ⟨c, hd', hi'⟩

/-- **Lemma 5 (ordered)**: star (in F1's local form) ⇒ W2 = 0. -/
theorem W2_eq_zero_of_localStar (hl : LocalStar C) : W2 C = 0 := by
  unfold W2 Ts
  refine Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun y _ ↦ Finset.sum_eq_zero
    (fun z _ ↦ ?_)))
  show Tr G x y z * (Mf C x z y * Mf C x y z) = 0
  by_contra hne
  have hT : Tr G x y z ≠ 0 := fun h ↦ hne (by rw [h, zero_mul])
  have hM : Mf C x z y * Mf C x y z ≠ 0 := fun h ↦ hne (by rw [h, mul_zero])
  have hM1 : Mf C x z y ≠ 0 := fun h ↦ hM (by rw [h, zero_mul])
  have hM2 : Mf C x y z ≠ 0 := fun h ↦ hM (by rw [h, mul_zero])
  unfold Tr at hT
  have hxy : G.Adj x y := adj_of_board_ne (fun h ↦ hT (by rw [h]; ring))
  have hyz : G.Adj y z := adj_of_board_ne (fun h ↦ hT (by rw [h]; ring))
  have hzx : G.Adj z x := adj_of_board_ne (fun h ↦ hT (by rw [h]; ring))
  exact hl.meets hxy hzx.symm hyz.ne ⟨meets_of_Mf_ne hM1, meets_of_Mf_ne hM2⟩

/-- Cauchy–Schwarz over colours: (2e)² ≤ |K|·S2c (e² ≤ qK₂). -/
theorem two_e_sq_le (hp : ProperAtVertices C) :
    (2 * (G.edgeFinset.card : ℝ)) ^ 2 ≤ (Fintype.card K : ℝ) * S2c C := by
  rw [← sum_sc hp, S2c]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset K)) (f := fun c ↦ sc C c)
  rwa [Finset.card_univ] at h

theorem S2c_nonneg : 0 ≤ S2c C := Finset.sum_nonneg (fun c _ ↦ sq_nonneg _)

end Count

end Erdos810.F6
