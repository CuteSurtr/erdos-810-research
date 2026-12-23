import Erdos810
import QuarterDensity
import HalfBoundedModel

/-!
# End-to-End Lean 4.33.1 Verification of Erdős #810 (1/4-Bound) and Brown–Erdős–Sós (1/18-Bound)

Single-kernel Lean 4.33.1 endpoint theorems directly against the literal `Erdos810` definitions
(`SimpleGraph (Fin n)`, `G.EdgeLabeling (Fin n)`, `C.IsRainbowFor (SimpleGraph.cycleGraph 4)`,
`Erdos810.erdos_810`, and `Hypergraph.configurationExtremalNumber n 3 7 4`).
-/

set_option autoImplicit false

open Filter SimpleGraph

namespace EndToEnd433

/-- Primary endpoint theorem: every rainbow-$C_4$ $n$-edge-colored graph on $n$ vertices eventually
has at most $(1/4 + \varepsilon) n^2$ edges. -/
theorem erdos_810_eventually_one_quarter :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin n), ∀ C : G.EdgeLabeling (Fin n),
        C.IsRainbowFor (SimpleGraph.cycleGraph 4) →
          (G.edgeSet.ncard : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  filter_upwards [Erdos810.maxRainbowC4Edges_eventually_one_quarter ε hε] with n hn G C hC
  have hle : G.edgeSet.ncard ≤ Erdos810.maxRainbowC4Edges n :=
    Erdos810.le_maxRainbowC4Edges_iff.mpr ⟨G, le_rfl, C, hC⟩
  exact (Nat.cast_le.mpr hle).trans hn

/-- Negation of the density witness in `Erdos810.erdos_810` for every $\varepsilon > 1/4$. -/
theorem erdos_810_not_gt_one_quarter :
    ∀ ε > (1 / 4 : ℝ), ¬ (∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), ε * (n : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧
        ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (SimpleGraph.cycleGraph 4)) := by
  intro ε hε h
  let δ : ℝ := (ε - 1 / 4) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨n, ⟨⟨G, hG, C, hC⟩, hupper⟩, hn⟩ :=
    ((h.and (erdos_810_eventually_one_quarter δ hδ)).and (eventually_gt_atTop (0 : ℕ))).exists
  have hle := hupper G C hC
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hstrict : (1 / 4 + δ) * (n : ℝ) ^ 2 < ε * (n : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (by dsimp only [δ]; linarith) hn2
  linarith

/-- Direct link to the literal elaborated type of `Erdos810.erdos_810` (without invoking its
`sorry` proof): any positive-density witness $\varepsilon$ must satisfy $\varepsilon \le 1/4$. -/
theorem erdos_810_literal_type_iff_bounded :
    (type_of% @Erdos810.erdos_810) ↔
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n), ε * (n : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧
          ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (SimpleGraph.cycleGraph 4) := by
  rw [true_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, ?_, h⟩
    by_contra hgt
    exact erdos_810_not_gt_one_quarter ε (lt_of_not_ge hgt) h
  · rintro ⟨ε, hε, _, h⟩
    exact ⟨ε, hε, h⟩

/-- Exact identification between `erdos-lean`'s `Hypergraph.configurationExtremalNumber n 3 7 4`
and `Erdos810.sevenFourNumber n` for every $n \in \mathbb{N}$. -/
theorem configurationExtremalNumber_eq_sevenFourNumber (n : ℕ) :
    Hypergraph.configurationExtremalNumber n 3 7 4 = Erdos810.sevenFourNumber n := by
  classical
  obtain ⟨Hmax, hcard, hunif, hfree⟩ := Erdos810.exists_extremal_sevenFourNumber n
  apply le_antisymm
  · unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    refine Finset.sup_le fun H hH ↦ ?_
    obtain ⟨hsub, hno⟩ := (@Finset.mem_filter _
      (fun F : Finset (Finset (Fin n)) ↦ ¬ F.ContainsSubgraph 7 4)
      (fun _ ↦ Classical.propDecidable _) _ H).mp hH
    have ht : ∀ t ∈ H, t.card = 3 := fun t htH ↦
      (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hsub htH)).2
    have hf : Erdos810.SevenFourFree H := fun S hS ↦
      lt_of_not_ge fun hge ↦ hno ⟨S, hS, hge⟩
    have hbdd : BddAbove {m | ∃ F : Finset (Finset (Fin n)), F.card = m ∧
        (∀ t ∈ F, t.card = 3) ∧ Erdos810.SevenFourFree F} := by
      refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
      rintro _ ⟨F, rfl, _, _⟩
      exact F.card_le_univ
    exact le_csSup hbdd ⟨H, rfl, ht, hf⟩
  · rw [← hcard]
    unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    refine Finset.le_sup (f := Finset.card) (b := Hmax) ?_
    refine (@Finset.mem_filter _
      (fun F : Finset (Finset (Fin n)) ↦ ¬ F.ContainsSubgraph 7 4)
      (fun _ ↦ Classical.propDecidable _) _ Hmax).mpr
      ⟨Finset.mem_powerset.mpr fun t ht ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hunif t ht⟩, ?_⟩
    rintro ⟨S, hS, hge⟩
    exact (hfree S hS).not_ge hge

/-- Stretch endpoint theorem: the literal `Hypergraph.configurationExtremalNumber n 3 7 4`
eventually satisfies $g(n; 7, 4) \le (1/18 + \varepsilon) n^2$. -/
theorem configurationExtremalNumber_eventually_one_eighteenth :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (Hypergraph.configurationExtremalNumber n 3 7 4 : ℝ) ≤ (1 / 18 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  filter_upwards [Erdos810.sevenFourNumber_eventually_one_eighteenth ε hε] with n hn
  simpa only [configurationExtremalNumber_eq_sevenFourNumber n] using hn

/-- Negation of density $> 1/18$ for `Hypergraph.configurationExtremalNumber n 3 7 4`. -/
theorem configurationExtremalNumber_not_gt_one_eighteenth :
    ∀ ε > (1 / 18 : ℝ), ¬ (∀ᶠ n : ℕ in Filter.atTop,
      ε * (n : ℝ) ^ 2 ≤ (Hypergraph.configurationExtremalNumber n 3 7 4 : ℝ)) := by
  intro ε hε h
  let δ : ℝ := (ε - 1 / 18) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨n, ⟨hlo, hhi⟩, hn⟩ :=
    ((h.and (configurationExtremalNumber_eventually_one_eighteenth δ hδ)).and
      (eventually_gt_atTop (0 : ℕ))).exists
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hstrict : (1 / 18 + δ) * (n : ℝ) ^ 2 < ε * (n : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (by dsimp only [δ]; linarith) hn2
  linarith

end EndToEnd433

assert_no_sorry EndToEnd433.erdos_810_eventually_one_quarter
assert_no_sorry EndToEnd433.erdos_810_not_gt_one_quarter
assert_no_sorry EndToEnd433.erdos_810_literal_type_iff_bounded
assert_no_sorry EndToEnd433.configurationExtremalNumber_eq_sevenFourNumber
assert_no_sorry EndToEnd433.configurationExtremalNumber_eventually_one_eighteenth
assert_no_sorry EndToEnd433.configurationExtremalNumber_not_gt_one_eighteenth
assert_no_sorry Erdos810.maxRainbowC4Edges_eventually_one_quarter
assert_no_sorry Erdos810.sevenFourNumber_eventually_one_eighteenth

#print axioms EndToEnd433.erdos_810_eventually_one_quarter
#print axioms EndToEnd433.erdos_810_not_gt_one_quarter
#print axioms EndToEnd433.erdos_810_literal_type_iff_bounded
#print axioms EndToEnd433.configurationExtremalNumber_eq_sevenFourNumber
#print axioms EndToEnd433.configurationExtremalNumber_eventually_one_eighteenth
#print axioms EndToEnd433.configurationExtremalNumber_not_gt_one_eighteenth
#print axioms Erdos810.maxRainbowC4Edges_eventually_one_quarter
#print axioms Erdos810.sevenFourNumber_eventually_one_eighteenth
