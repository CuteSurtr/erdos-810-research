import Erdos810Proofs

/-! Checks that the definitions in `AntiRamsey.lean` and `Erdos810.lean` say what the prose says. -/

open Filter SimpleGraph Erdos810

namespace Erdos810Checks

/-- The question of Problem 810 as stated on the right-hand side of `Erdos810.erdos_810`. -/
def Question : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), ε * n ^ 2 ≤ G.edgeSet.ncard ∧
    ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (cycleGraph 4)

/-- The question of [BEGS89, Section 8] as stated on the right-hand side of
`Erdos810.erdos_810.variants.connected_bipartite`. -/
def ConnectedBipartiteQuestion : Prop :=
  ∀ (V : Type) [Finite V] (L : SimpleGraph V), L.Connected → L.IsBipartite →
    (∀ v, L ≠ starGraph v) → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ L : ℝ) / n) atTop atTop

/-! ### What `answer(sorry)` becomes

With the default option of the pinned formal-conjectures version, `answer(sorry)` of type `Prop` is
elaborated as `True`. So the four open statements are compiled as `True ↔ …`; a proof of one of them
would be a proof of the affirmative answer. -/

example : (type_of% @erdos_810) = (True ↔ Question) := rfl
example : (type_of% @erdos_810.variants.max_anti_ramsey) =
    (True ↔ ∃ ε > (0 : ℝ), ε < 1 / 2 ∧ ∀ᶠ n in atTop,
      maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ (cycleGraph 4) ≤ n) := rfl
example : (type_of% @erdos_810.variants.max_rainbow_edges) =
    (True ↔ ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ε * n ^ 2 ≤ maxRainbowC4Edges n) := rfl
example : (type_of% @erdos_810.variants.connected_bipartite) =
    (True ↔ ConnectedBipartiteQuestion) := rfl

/-- The three formulations of the question are equivalent (both equivalences are proved in
`Erdos810.lean`). -/
theorem formulations :
    (Question ↔ ∃ ε > (0 : ℝ), ε < 1 / 2 ∧ ∀ᶠ n in atTop,
      maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ (cycleGraph 4) ≤ n) ∧
    (Question ↔ ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ε * n ^ 2 ≤ maxRainbowC4Edges n) :=
  ⟨erdos_810.test.max_anti_ramsey_iff, erdos_810.test.max_rainbow_edges_iff⟩

/-- A positive answer to the question of [BEGS89, Section 8] gives a negative answer to Problem
810. -/
theorem not_question_of_connectedBipartite (h : ConnectedBipartiteQuestion) : ¬ Question := by
  intro hq
  obtain ⟨ε, hε, hε', hev⟩ := erdos_810.test.max_anti_ramsey_iff.mp hq
  obtain ⟨h₁, h₂, h₃, -⟩ := erdos_810.test.cycleGraph_four
  have ht := h (Fin 4) (cycleGraph 4) h₁ h₂ h₃ ε hε hε'
  obtain ⟨n, ⟨hn, hn0⟩, hn2⟩ :=
    ((hev.and (eventually_gt_atTop 0)).and (ht.eventually_ge_atTop 2)).exists
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [le_div_iff₀ hn0'] at hn2
  have hle : (maxAntiRamseyNumber n ⌈ε * (n : ℝ) ^ 2⌉₊ (cycleGraph 4) : ℝ) ≤ n := by
    exact_mod_cast hn
  linarith

/-! ### The graphs -/

/-- `cycleGraph 4` is the four-cycle `0 1 2 3`. -/
theorem cycleGraph_four_adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
    (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 0), (1, 0), (2, 1), (3, 2), (0, 3)] :
      List (Fin 4 × Fin 4)) := by
  decide

/-- `pathGraph 4` is the path `0 1 2 3` with three edges. -/
theorem pathGraph_four_adj : ∀ i j : Fin 4, (pathGraph 4).Adj i j ↔
    (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (1, 0), (2, 1), (3, 2)] : List (Fin 4 × Fin 4)) := by
  intro i j
  rw [pathGraph_adj]
  revert i j
  decide

/-! ### The junk value of `maxAntiRamseyNumber` -/

/-- Without the hypothesis `ε < 1 / 2` the statements about `maxAntiRamseyNumber` would be about the
junk value `0`. -/
theorem maxAntiRamseyNumber_junk {W : Type*} (L : SimpleGraph W) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 1 / 2 ≤ ε) : maxAntiRamseyNumber n ⌈ε * (n : ℝ) ^ 2⌉₊ L = 0 := by
  refine maxAntiRamseyNumber_eq_zero_of_choose_two_lt ?_
  rw [Nat.lt_ceil, Nat.cast_choose_two]
  have h₁ : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂ : 1 / 2 * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 := by gcongr
  nlinarith

/-! ### Controls for the main question -/

/-- The question with `n ^ 2` instead of `n` colors has the answer yes, so the density condition and
the rainbow condition can be met together. (With paths in place of four-cycles and `n` colors the
answer is no, see `Erdos810Proofs.path_four`.) -/
theorem question_with_square_many_colors :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), ε * n ^ 2 ≤ G.edgeSet.ncard ∧
      ∃ C : G.EdgeLabeling (Fin (n ^ 2)), C.IsRainbowFor (cycleGraph 4) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hcard : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [ncard_edgeSet_top, Fintype.card_fin]
  refine ⟨⊤, ?_, ?_⟩
  · rw [hcard, Nat.cast_choose_two]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · obtain ⟨C, hC⟩ := exists_injective_edgeLabeling hcard
    have hle : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
    exact ⟨C.compRight (Fin.castLE hle),
      (EdgeLabeling.isRainbowFor_of_injective hC).compRight (Fin.castLE_injective hle)⟩

/-- `M(n) ≤ n.choose 2`; in particular the values at `n = 0` and `n = 1` are `0`. -/
theorem maxRainbowC4Edges_le (n : ℕ) : maxRainbowC4Edges n ≤ n.choose 2 := by
  obtain ⟨G, hG, -⟩ := le_maxRainbowC4Edges_iff.mp (le_refl (maxRainbowC4Edges n))
  have := ncard_edgeSet_le_choose_two G
  rw [Fintype.card_fin] at this
  exact hG.trans this

theorem maxRainbowC4Edges_zero_and_one : maxRainbowC4Edges 0 = 0 ∧ maxRainbowC4Edges 1 = 0 :=
  ⟨Nat.le_zero.mp (maxRainbowC4Edges_le 0), Nat.le_zero.mp (maxRainbowC4Edges_le 1)⟩

/-- `M(n)` is a maximum: some graph with exactly `M(n)` edges has such a labeling, and no graph with
more edges has one. -/
theorem maxRainbowC4Edges_isGreatest (n : ℕ) :
    IsGreatest {e | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = e ∧
      ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (cycleGraph 4)} (maxRainbowC4Edges n) := by
  constructor
  · obtain ⟨G, hG, C, hC⟩ := le_maxRainbowC4Edges_iff.mp (le_refl (maxRainbowC4Edges n))
    refine ⟨G, le_antisymm ?_ hG, C, hC⟩
    exact le_maxRainbowC4Edges_iff.mpr ⟨G, le_rfl, C, hC⟩
  · rintro e ⟨G, rfl, C, hC⟩
    exact le_maxRainbowC4Edges_iff.mpr ⟨G, le_rfl, C, hC⟩

/-! ### Exactly `n` colors -/

/-- If a graph has at least `n` edges and a labeling with at most `n` labels that is rainbow for
`L`, then it also has one that uses all `n` labels. So for graphs with many edges "with `n` colors"
may be read as "with at most `n`" or "with exactly `n`". -/
theorem exists_surjective_isRainbowFor {V W : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    (hfin : G.edgeSet.Finite) {n : ℕ} (hn : n ≤ G.edgeSet.ncard) (C : G.EdgeLabeling (Fin n))
    (hC : C.IsRainbowFor L) :
    ∃ C' : G.EdgeLabeling (Fin n), Function.Surjective C' ∧ C'.IsRainbowFor L := by
  classical
  have key : ∀ k : ℕ, ∀ C : G.edgeSet → Fin n,
      (∀ f : L.Copy G, ∀ x y, C (f.mapEdgeSet x) = C (f.mapEdgeSet y) → x = y) →
      (Set.range C)ᶜ.ncard = k →
      ∃ C' : G.edgeSet → Fin n, Function.Surjective C' ∧
        ∀ f : L.Copy G, ∀ x y, C' (f.mapEdgeSet x) = C' (f.mapEdgeSet y) → x = y := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro C hC hk
      by_cases hs : Function.Surjective C
      · exact ⟨C, hs, hC⟩
      obtain ⟨j, hj⟩ : ∃ j, ∀ x, C x ≠ j := by simpa [Function.Surjective] using hs
      have hni : ¬ Function.Injective C := by
        intro hi
        have := hfin.to_subtype
        have hb : Set.range C ⊂ Set.univ := by
          refine Set.ssubset_univ_iff.mpr fun h ↦ ?_
          obtain ⟨x, hx⟩ := (Set.ext_iff.mp h j).mpr (Set.mem_univ j)
          exact hj x hx
        have h₁ := Set.ncard_lt_ncard hb Set.finite_univ
        rw [Set.ncard_range_of_injective hi, Set.ncard_univ, Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card, Fintype.card_fin] at h₁
        omega
      obtain ⟨x, y, hxy, hne⟩ : ∃ x y, C x = C y ∧ x ≠ y := by
        simpa [Function.Injective] using hni
      let C₁ : G.edgeSet → Fin n := Function.update C x j
      have hx₁ : C₁ x = j := Function.update_self x j C
      have hz₁ : ∀ z, z ≠ x → C₁ z = C z := fun z hz ↦ Function.update_of_ne hz j C
      have hC₁ : ∀ f : L.Copy G, ∀ a b, C₁ (f.mapEdgeSet a) = C₁ (f.mapEdgeSet b) → a = b := by
        intro f a b hab
        by_cases ha : f.mapEdgeSet a = x <;> by_cases hb : f.mapEdgeSet b = x
        · exact f.mapEdgeSet.injective (ha.trans hb.symm)
        · rw [ha, hx₁, hz₁ _ hb] at hab
          exact absurd hab.symm (hj _)
        · rw [hb, hx₁, hz₁ _ ha] at hab
          exact absurd hab (hj _)
        · rw [hz₁ _ ha, hz₁ _ hb] at hab
          exact hC f a b hab
      have hlt : (Set.range C₁)ᶜ ⊂ (Set.range C)ᶜ := by
        refine compl_lt_compl_iff_lt.mpr (show Set.range C < Set.range C₁ from ⟨?_, fun h ↦ ?_⟩)
        · rintro _ ⟨z, rfl⟩
          by_cases hz : z = x
          · exact ⟨y, by rw [hz₁ y hne.symm, hz, hxy]⟩
          · exact ⟨z, hz₁ z hz⟩
        · obtain ⟨z, hz⟩ := h ⟨x, hx₁⟩
          exact hj z hz
      exact ih _ (hk ▸ Set.ncard_lt_ncard hlt (Set.toFinite _)) C₁ hC₁ rfl
  obtain ⟨C', hs, hC'⟩ := key _ C (EdgeLabeling.isRainbowFor_iff.mp hC) rfl
  exact ⟨C', hs, EdgeLabeling.isRainbowFor_iff.mpr hC'⟩

/-! ### The Brown–Erdős–Sós number -/

variable {n k e : ℕ}

/-- The families of triples in the definition of `brownErdosSosTripleNumber`. -/
def Admissible (n k e : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ H, t.card = 3) ∧ ∀ S : Finset (Fin n), S.card = k → (H.filter (fun t ↦ t ⊆ S)).card < e

theorem Admissible.card_le {H : Finset (Finset (Fin n))} (hH : Admissible n k e H) :
    H.card ≤ n.choose 3 := by
  have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := fun t ht ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hH.1 t ht⟩
  simpa using Finset.card_le_card hsub

/-- For `e ≥ 1` the number is a maximum over the admissible families. -/
theorem brownErdosSosTripleNumber_isGreatest (he : 0 < e) :
    IsGreatest {m | ∃ H, H.card = m ∧ Admissible n k e H} (brownErdosSosTripleNumber n k e) := by
  have hne : {m | ∃ H, H.card = m ∧ Admissible n k e H}.Nonempty :=
    ⟨0, ∅, rfl, by simp, fun S _ ↦ by simpa using he⟩
  have hbdd : BddAbove {m | ∃ H, H.card = m ∧ Admissible n k e H} := by
    refine ⟨n.choose 3, ?_⟩
    rintro m ⟨H, rfl, hH⟩
    exact hH.card_le
  exact ⟨Nat.sSup_mem hne hbdd, fun m hm ↦ le_csSup hbdd hm⟩

/-- For `n < k` the condition on `k`-element sets is vacuous and the number is `n.choose 3`. The
statement `erdos_810.variants.brown_erdos_sos_seven_four` is only about large `n`. -/
theorem brownErdosSosTripleNumber_of_lt (hn : n < k) :
    brownErdosSosTripleNumber n k e = n.choose 3 := by
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard 3).card = n.choose 3 := by simp
  refine IsGreatest.csSup_eq ⟨⟨_, hcard, fun _ ht ↦ (Finset.mem_powersetCard.mp ht).2, ?_⟩, ?_⟩
  · intro S hS
    have hle := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    omega
  · rintro m ⟨H, rfl, hthree, hfree⟩
    exact Admissible.card_le (k := k) (e := e) ⟨hthree, hfree⟩

/-- For `e = 0` and `k ≤ n` no family is admissible and the value is the junk value `0`. -/
theorem brownErdosSosTripleNumber_zero (hk : k ≤ n) : brownErdosSosTripleNumber n k 0 = 0 := by
  have hempty : {m | ∃ H : Finset (Finset (Fin n)), H.card = m ∧ (∀ t ∈ H, t.card = 3) ∧
      ∀ S : Finset (Fin n), S.card = k → (H.filter (fun t ↦ t ⊆ S)).card < 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro m ⟨H, -, -, hfree⟩
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := k) (by simpa using hk)
    exact Nat.not_lt_zero _ (hfree S hS)
  rw [brownErdosSosTripleNumber, hempty, csSup_empty]
  rfl

/-- For `n ≥ 7` the condition "no set of exactly seven points contains four triples" is the usual
condition "any four triples of the family span at least eight points". -/
theorem sevenFourFree_iff (hn : 7 ≤ n) {H : Finset (Finset (Fin n))} :
    Erdos810Proofs.SevenFourFree H ↔
      ∀ F : Finset (Finset (Fin n)), F ⊆ H → F.card = 4 → 7 < (F.biUnion id).card := by
  constructor
  · intro h F hF hF4
    by_contra! hle
    have h₁ := h.card_filter_lt_four hn (F.biUnion id) hle
    have hsub : F ⊆ H.filter (fun t ↦ t ⊆ F.biUnion id) := fun t ht ↦
      Finset.mem_filter.mpr ⟨hF ht, Finset.subset_biUnion_of_mem id ht⟩
    have h₂ := Finset.card_le_card hsub
    omega
  · intro h S hS
    by_contra! hle
    obtain ⟨F, hF, hF4⟩ := Finset.exists_subset_card_eq hle
    have h7 := h F (hF.trans (Finset.filter_subset _ _)) hF4
    have hsub : F.biUnion id ⊆ S :=
      Finset.biUnion_subset.mpr fun t ht ↦ (Finset.mem_filter.mp (hF ht)).2
    have h₂ := Finset.card_le_card hsub
    omega

end Erdos810Checks
