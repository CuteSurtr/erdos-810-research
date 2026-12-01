import SarkozySelkow
import Mathlib.Data.Nat.Choose.Cast

/-!
# Rainbow copies of a connected bipartite graph, part 2: uniform dense pairs

`few_atypical`, `many_edges` and `exists_complete` are the standard facts about a uniform dense pair
`(U, V)`. `exists_pair` finds adjacent vertices `b ∈ U` and `c ∈ V`, both ends of edges `b a` and `c d`
from a given set of edges with bounded degrees, such that `a` and `c` have many common neighbors in
`U`, `b` and `d` have many common neighbors in `V`, and `a`, `b`, `c`, `d` are different.
-/

open Finset SimpleGraph

namespace SarkozySelkow

open scoped Classical

/-! ### Counting pairs -/

section Pairs
variable {α : Type*}

theorem card_pairs_le {S T : Finset α} (R : α → α → Prop) (M : ℝ)
    (h : ∀ b ∈ S, (#{c ∈ T | R b c} : ℝ) ≤ M) :
    (#{p ∈ S ×ˢ T | R p.1 p.2} : ℝ) ≤ #S * M := by
  have hsum : #{p ∈ S ×ˢ T | R p.1 p.2} = ∑ b ∈ S, #{c ∈ T | R b c} := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun b _ ↦ (card_filter _ _).symm
  rw [hsum, Nat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

theorem card_pairs_le' {S T : Finset α} (R : α → α → Prop) (M : ℝ)
    (h : ∀ c ∈ T, (#{b ∈ S | R b c} : ℝ) ≤ M) :
    (#{p ∈ S ×ˢ T | R p.1 p.2} : ℝ) ≤ #T * M := by
  have hsum : #{p ∈ S ×ˢ T | R p.1 p.2} = ∑ c ∈ T, #{b ∈ S | R b c} := by
    rw [card_filter, sum_product_right]
    exact sum_congr rfl fun b _ ↦ (card_filter _ _).symm
  rw [hsum, Nat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

end Pairs

/-! ### Uniform dense pairs -/

section Uniform
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {e β : ℝ}
  {U V U' V' : Finset α}

omit [DecidableEq α] in
/-- In a uniform dense pair, few vertices on one side have few neighbors in a given large subset of
the other side. -/
theorem few_atypical (hu : G.IsUniform e U V) (hd : β + e ≤ G.edgeDensity U V) (hU' : U' ⊆ U)
    (hcard : (#U : ℝ) * e ≤ #U') :
    (#{v ∈ V | (#{u ∈ U' | G.Adj u v} : ℝ) < β * #U'} : ℝ) ≤ #V * e := by
  by_contra! h
  set Q : Finset α := {v ∈ V | (#{u ∈ U' | G.Adj u v} : ℝ) < β * #U'} with hQ
  have hsubQ : Q ⊆ V := filter_subset _ _
  have habs := hu hU' hsubQ hcard h.le
  rw [abs_sub_lt_iff] at habs
  have hlow : β < G.edgeDensity U' Q := by linarith [habs.2]
  have hsum : #(G.interedges U' Q) = ∑ v ∈ Q, #{u ∈ U' | G.Adj u v} := by
    change #((U' ×ˢ Q).filter fun p ↦ G.Adj p.1 p.2) = _
    rw [card_filter, sum_product_right]
    exact sum_congr rfl fun v _ ↦ (card_filter (fun u ↦ G.Adj u v) U').symm
  have hle : (#(G.interedges U' Q) : ℝ) ≤ #Q * (β * #U') := by
    rw [hsum, Nat.cast_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v hv ↦ (mem_filter.mp hv).2.le
  have he : 0 < e := hu.pos
  have hQpos : (0 : ℝ) < #Q := lt_of_le_of_lt (by positivity) h
  have hU'pos : (0 : ℝ) < #U' := by
    obtain ⟨v, hv⟩ := card_pos.mp (by exact_mod_cast hQpos : 0 < #Q)
    have hv' := (mem_filter.mp hv).2
    rcases Nat.eq_zero_or_pos #U' with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hv'
      exact absurd hv' (not_lt.mpr (Nat.cast_nonneg _))
    · exact_mod_cast h0
  rw [edgeDensity_def] at hlow
  push_cast at hlow
  rw [lt_div_iff₀ (by positivity)] at hlow
  nlinarith

omit [DecidableEq α] in
/-- Large subsets of the two sides of a uniform dense pair span many edges. -/
theorem many_edges (hu : G.IsUniform e U V) (hd : β + e ≤ G.edgeDensity U V) (hU' : U' ⊆ U)
    (hV' : V' ⊆ V) (h₁ : (#U : ℝ) * e ≤ #U') (h₂ : (#V : ℝ) * e ≤ #V') :
    β * (#U' * #V') ≤ #{p ∈ U' ×ˢ V' | G.Adj p.1 p.2} := by
  have habs := hu hU' hV' h₁ h₂
  rw [abs_sub_lt_iff] at habs
  have hlow : β < G.edgeDensity U' V' := by linarith [habs.2]
  rw [edgeDensity_def] at hlow
  push_cast at hlow
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ #U' * #V') with h0 | hpos
  · rw [← h0, mul_zero]
    positivity
  · exact ((lt_div_iff₀ hpos).mp hlow).le

omit [DecidableEq α] in
/-- Many vertices with many neighbors in `U` contain a large set with a large common
neighborhood. -/
theorem exists_complete {I : Finset α} {ℓ K₀ : ℕ} (hI : #I = K₀)
    (_hβ : 0 < β) (hβ1 : β ≤ 1) (hK : (ℓ + 3 : ℝ) ≤ K₀ * β)
    (hU : K₀ * (2 ^ K₀ * (ℓ + 2)) ≤ #U) (hdeg : ∀ i ∈ I, β * #U ≤ #{u ∈ U | G.Adj u i}) :
    ∃ T ⊆ I, #T = ℓ + 2 ∧ ∃ S ⊆ U, #S = ℓ + 2 ∧ ∀ i ∈ T, ∀ u ∈ S, G.Adj u i := by
  have hK' : (ℓ + 3 : ℝ) ≤ K₀ := hK.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hβ1)
  have hK'' : ℓ + 3 ≤ K₀ := by exact_mod_cast hK'
  have hm : ∀ i ∈ I, ⌈β * (#U : ℝ)⌉₊ ≤ #{u ∈ U | G.Adj u i} := fun i hi ↦
    Nat.ceil_le.mpr (hdeg i hi)
  have h₁ : (K₀ : ℝ) * (β * #U) ≤ K₀ * ⌈β * (#U : ℝ)⌉₊ :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h₂ : (ℓ + 3 : ℝ) * #U ≤ K₀ * (β * #U) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  have h₃ : ((K₀ * (2 ^ K₀ * (ℓ + 2)) : ℕ) : ℝ) ≤ #U := by exact_mod_cast hU
  have h₄ : (((ℓ + 2) * #U + K₀ * (2 ^ K₀ * (ℓ + 2)) : ℕ) : ℝ) ≤
      ((K₀ * ⌈β * (#U : ℝ)⌉₊ : ℕ) : ℝ) := by
    push_cast at h₃ ⊢
    linarith
  have h₅ : (ℓ + 2) * #U + K₀ * (2 ^ K₀ * (ℓ + 2)) ≤ K₀ * ⌈β * (#U : ℝ)⌉₊ := by exact_mod_cast h₄
  refine exists_common (fun i u ↦ G.Adj u i) I U (ℓ + 2) (ℓ + 2) ⌈β * (#U : ℝ)⌉₊ (by omega)
    (by omega) (fun i hi ↦ ?_) (by rw [hI]; exact h₅)
  convert hm i hi

end Uniform

/-! ### The main configuration -/

section Config
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {e β θ : ℝ} {U V S T : Finset α} {E : α → α → Prop} {D : ℕ} {π ρ : α → α}

/-- If `S` and `T` are large subsets of the two sides of a uniform dense pair and every vertex of
them has a partner with many neighbors on the side of the vertex, then there are adjacent `b ∈ S`
and `c ∈ T` such that the partner of `b` and `c` have many common neighbors, and the partner of `c`
and `b` have many common neighbors. -/
theorem exists_pair (hu : G.IsUniform e U V) (hd : β + e ≤ G.edgeDensity U V) (hβ : 0 < β)
    (_hβ1 : β ≤ 1) (hθ : 0 < θ) (heθ : e ≤ θ * β / 8) (heβ : e ≤ β) (heθ' : e ≤ θ)
    (hUpos : 0 < #U) (hVpos : 0 < #V) (hSU : S ⊆ U) (hTV : T ⊆ V) (hS : θ * #U ≤ #S)
    (hT : θ * #V ≤ #T) (hD : 8 * (D : ℝ) ≤ β * (θ * #V))
    (hEdeg : ∀ x, #{y | E x y} ≤ D)
    (hπ : ∀ b ∈ S, E b (π b) ∧ β * #U ≤ #{u ∈ U | G.Adj u (π b)})
    (hρ : ∀ c ∈ T, E c (ρ c) ∧ β * #V ≤ #{v ∈ V | G.Adj v (ρ c)})
    (hEsymm : ∀ x y, E x y → E y x) :
    ∃ b ∈ S, ∃ c ∈ T, G.Adj b c ∧ ¬ E b c ∧ π b ≠ ρ c ∧
      β ^ 2 * #U ≤ #{u ∈ U | G.Adj u (π b) ∧ G.Adj u c} ∧
      β ^ 2 * #V ≤ #{v ∈ V | G.Adj v (ρ c) ∧ G.Adj v b} := by
  let Ua : α → Finset α := fun b ↦ {u ∈ U | G.Adj u (π b)}
  let Vd : α → Finset α := fun c ↦ {v ∈ V | G.Adj v (ρ c)}
  let R₁ : α → α → Prop := fun b c ↦ (#{u ∈ Ua b | G.Adj u c} : ℝ) < β * #(Ua b)
  let R₂ : α → α → Prop := fun b c ↦ (#{v ∈ Vd c | G.Adj v b} : ℝ) < β * #(Vd c)
  obtain ⟨R₄, hR₄⟩ : ∃ R : α → α → Prop, ∀ b c, R b c ↔ π b = ρ c := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hUpos' : (0 : ℝ) < #U := by exact_mod_cast hUpos
  have hVpos' : (0 : ℝ) < #V := by exact_mod_cast hVpos
  have hSpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hS
  have hTpos : (0 : ℝ) < #T := lt_of_lt_of_le (by positivity) hT
  have hd' : β + e ≤ G.edgeDensity V U := by rwa [edgeDensity_comm]
  have hmany : β * (#S * #T) ≤ #{p ∈ S ×ˢ T | G.Adj p.1 p.2} :=
    many_edges hu hd hSU hTV
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right heθ' hUpos'.le) hS)
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right heθ' hVpos'.le) hT)
  have hB₁ : (#{p ∈ S ×ˢ T | R₁ p.1 p.2} : ℝ) ≤ #S * (#V * e) := by
    refine card_pairs_le R₁ _ fun b hb ↦ ?_
    have hfew := few_atypical (U' := Ua b) hu hd (filter_subset _ _)
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right heβ hUpos'.le) (hπ b hb).2)
    refine le_trans ?_ hfew
    have hsub : ({c ∈ T | R₁ b c} : Finset α) ⊆
        {v ∈ V | (#{u ∈ Ua b | G.Adj u v} : ℝ) < β * #(Ua b)} := fun c hc ↦
      mem_filter.mpr ⟨hTV (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
    exact_mod_cast card_le_card hsub
  have hB₂ : (#{p ∈ S ×ˢ T | R₂ p.1 p.2} : ℝ) ≤ #T * (#U * e) := by
    refine card_pairs_le' R₂ _ fun c hc ↦ ?_
    have hfew := few_atypical (U' := Vd c) hu.symm hd' (filter_subset _ _)
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right heβ hVpos'.le) (hρ c hc).2)
    refine le_trans ?_ hfew
    have hsub : ({b ∈ S | R₂ b c} : Finset α) ⊆
        {v ∈ U | (#{u ∈ Vd c | G.Adj u v} : ℝ) < β * #(Vd c)} := fun b hb ↦
      mem_filter.mpr ⟨hSU (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    exact_mod_cast card_le_card hsub
  have hB₃ : (#{p ∈ S ×ˢ T | E p.1 p.2} : ℝ) ≤ #S * D := by
    refine card_pairs_le E _ fun b _ ↦ ?_
    exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hEdeg b)
  have hB₄ : (#{p ∈ S ×ˢ T | R₄ p.1 p.2} : ℝ) ≤ #S * D := by
    refine card_pairs_le R₄ _ fun b _ ↦ ?_
    have hsub : ({c ∈ T | R₄ b c} : Finset α) ⊆ ({y | E (π b) y} : Finset α) := by
      intro c hc
      obtain ⟨hcT, hcb⟩ := mem_filter.mp hc
      have hcb' : E (π b) c := by
        rw [(hR₄ b c).mp hcb]
        exact hEsymm _ _ (hρ c hcT).1
      exact mem_filter.mpr ⟨mem_univ _, hcb'⟩
    exact_mod_cast (card_le_card hsub).trans (hEdeg (π b))
  by_contra! hno
  have hcover : {p ∈ S ×ˢ T | G.Adj p.1 p.2} ⊆
      ({p ∈ S ×ˢ T | R₁ p.1 p.2} ∪ {p ∈ S ×ˢ T | R₂ p.1 p.2}) ∪
        ({p ∈ S ×ˢ T | E p.1 p.2} ∪ {p ∈ S ×ˢ T | R₄ p.1 p.2}) := by
    rintro ⟨b, c⟩ hbc
    obtain ⟨hST, hadj⟩ := mem_filter.mp hbc
    obtain ⟨hb, hc⟩ := mem_product.mp hST
    by_contra hnot
    simp only [mem_union, mem_filter, hST, true_and, not_or] at hnot
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hnot
    have h₁' : β * (#(Ua b) : ℝ) ≤ #{u ∈ Ua b | G.Adj u c} := not_lt.mp h₁
    have h₂' : β * (#(Vd c) : ℝ) ≤ #{v ∈ Vd c | G.Adj v b} := not_lt.mp h₂
    have e₁ : {u ∈ Ua b | G.Adj u c} = {u ∈ U | G.Adj u (π b) ∧ G.Adj u c} := by
      simp only [Ua, filter_filter]
    have e₂ : {v ∈ Vd c | G.Adj v b} = {v ∈ V | G.Adj v (ρ c) ∧ G.Adj v b} := by
      simp only [Vd, filter_filter]
    have hU₂ : β ^ 2 * (#U : ℝ) ≤ #{u ∈ U | G.Adj u (π b) ∧ G.Adj u c} := by
      rw [← e₁]
      refine le_trans ?_ h₁'
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hπ b hb).2 hβ.le
    have hV₂ : β ^ 2 * (#V : ℝ) ≤ #{v ∈ V | G.Adj v (ρ c) ∧ G.Adj v b} := by
      rw [← e₂]
      refine le_trans ?_ h₂'
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hρ c hc).2 hβ.le
    exact absurd hV₂ (not_le.mpr (hno b hb c hc hadj h₃
      (fun h ↦ h₄ ((hR₄ b c).mpr h)) hU₂))
  have hcount : (#{p ∈ S ×ˢ T | G.Adj p.1 p.2} : ℝ) ≤
      (#{p ∈ S ×ˢ T | R₁ p.1 p.2} + #{p ∈ S ×ˢ T | R₂ p.1 p.2}) +
        (#{p ∈ S ×ˢ T | E p.1 p.2} + #{p ∈ S ×ˢ T | R₄ p.1 p.2}) := by
    have h₁ := (card_le_card hcover).trans (card_union_le _ _)
    have h₂ := card_union_le {p ∈ S ×ˢ T | R₁ p.1 p.2} {p ∈ S ×ˢ T | R₂ p.1 p.2}
    have h₃ := card_union_le {p ∈ S ×ˢ T | E p.1 p.2} {p ∈ S ×ˢ T | R₄ p.1 p.2}
    exact_mod_cast h₁.trans (Nat.add_le_add h₂ h₃)
  -- the four exceptional sets are too small
  have hVe : (#V : ℝ) * e ≤ β / 8 * #T := by
    calc (#V : ℝ) * e ≤ #V * (θ * β / 8) := by gcongr
      _ = β / 8 * (θ * #V) := by ring
      _ ≤ β / 8 * #T := by gcongr
  have hUe : (#U : ℝ) * e ≤ β / 8 * #S := by
    calc (#U : ℝ) * e ≤ #U * (θ * β / 8) := by gcongr
      _ = β / 8 * (θ * #U) := by ring
      _ ≤ β / 8 * #S := by gcongr
  have hDT : (D : ℝ) ≤ β / 8 * #T := by
    have : β * (θ * #V) ≤ β * #T := by gcongr
    linarith
  have h₁ : (#S : ℝ) * (#V * e) ≤ #S * (β / 8 * #T) := by gcongr
  have h₂ : (#T : ℝ) * (#U * e) ≤ #T * (β / 8 * #S) := by gcongr
  have h₃ : (#S : ℝ) * D ≤ #S * (β / 8 * #T) := by gcongr
  have hpos : 0 < β * ((#S : ℝ) * #T) := by positivity
  nlinarith

end Config

end SarkozySelkow

#print axioms SarkozySelkow.exists_pair
#print axioms SarkozySelkow.few_atypical
