import Erdos810
import SarkozySelkowMain

/-!
# The statement `Erdos810.erdos_810.variants.sarkozy_selkow`

The bridge from `SarkozySelkowMain` to the definitions of `AntiRamsey.lean`.
-/

open Filter SimpleGraph

namespace Erdos810Proofs

/-- For fixed `ε > 0`, `c` and a connected bipartite graph `L` that is not complete bipartite, if
`n` is large then no graph on `n` vertices with at least `ε n²` edges has a labeling with at most
`c n` labels that is rainbow for `L`. -/
theorem exists_forall_not_isRainbowFor {V : Type*} [Finite V] (L : SimpleGraph V)
    (hL : L.Connected) (hL' : L.IsBipartite)
    (hL'' : ∀ s t : ℕ, IsEmpty (L ≃g completeBipartiteGraph (Fin s) (Fin t)))
    (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : ℕ, r ≤ c * n → ∀ (G : SimpleGraph (Fin n))
      (C : G.EdgeLabeling (Fin r)), ε * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard → ¬ C.IsRainbowFor L := by
  obtain ⟨N, hN⟩ := SarkozySelkow.exists_forall_not_rainbow L hL hL' hL'' ε hε c
  exact ⟨N, fun n hn r hr G C hm hC ↦ hN n hn r hr G C hm fun f ↦ hC f⟩

/-- The statement of `Erdos810.erdos_810.variants.sarkozy_selkow`. -/
theorem sarkozy_selkow (V : Type) [Finite V] (L : SimpleGraph V)
    (hL : L.Connected) (hL' : L.IsBipartite)
    (hL'' : ∀ s t : ℕ, IsEmpty (L ≃g completeBipartiteGraph (Fin s) (Fin t)))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ L : ℝ) / n) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨c, hc⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := exists_forall_not_isRainbowFor L hL hL' hL'' ε hε c
  filter_upwards [eventually_ceil_mul_sq_le_choose_two hε', eventually_ge_atTop N,
    eventually_gt_atTop 0] with n hle hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlt : c * n < maxAntiRamseyNumber n ⌈ε * (n : ℝ) ^ 2⌉₊ L := by
    by_contra! h
    obtain ⟨G, hG, C, hC⟩ := (maxAntiRamseyNumber_le_iff hle).mp h
    exact hN n hn (c * n) le_rfl G C (Nat.ceil_le.mp hG) hC
  rw [le_div_iff₀ hn0']
  have hle' : ((c * n : ℕ) : ℝ) ≤ maxAntiRamseyNumber n ⌈ε * (n : ℝ) ^ 2⌉₊ L := by
    exact_mod_cast hlt.le
  push_cast at hle'
  exact (mul_le_mul_of_nonneg_right hc hn0'.le).trans hle'

example : type_of% @Erdos810.erdos_810.variants.sarkozy_selkow := sarkozy_selkow

end Erdos810Proofs

#print axioms Erdos810Proofs.sarkozy_selkow
