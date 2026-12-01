import Erdos810
import RainbowPathFour
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Sym.Card

/-!
# Proofs of known statements of `Erdos810.lean`

* `path_four` and `path_four_tendsto`: there is no positive density for paths with three edges, and
  the number of colors divided by `n` tends to infinity (from `RainbowPathFour`).
* `brownErdosSosTripleNumber_seven_four_le`: `g(n; 7, 4) ≤ M(n)` for every `n ≥ 7`, and
  `brown_erdos_sos_seven_four` with the constant `1`. This is the project's earlier argument with
  Hall's theorem, carried over from Lean 4.24.0.

The last section checks that the types agree with the statements in `Erdos810.lean`.
-/

open Filter SimpleGraph

namespace Erdos810Proofs

/-! ### Paths with three edges -/

/-- A labeling is rainbow for the path on four vertices if and only if every path `a b p q` of the
graph gets three different labels. -/
theorem isRainbowFor_pathGraph_four_iff {V K : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling K} :
    C.IsRainbowFor (pathGraph 4) ↔ RainbowPathFour.Rainbow G C := by
  -- the edges of the path `0 - 1 - 2 - 3`
  let e : Fin 3 → (pathGraph 4).edgeSet :=
    ![⟨s(0, 1), (mem_edgeSet _).mpr (pathGraph_adj.mpr (by decide))⟩,
      ⟨s(1, 2), (mem_edgeSet _).mpr (pathGraph_adj.mpr (by decide))⟩,
      ⟨s(2, 3), (mem_edgeSet _).mpr (pathGraph_adj.mpr (by decide))⟩]
  have hsurj : Function.Surjective e := by
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ u v =>
      have h := pathGraph_adj.mp ((mem_edgeSet _).mp hx)
      fin_cases u <;> fin_cases v <;> first
        | exact absurd h (by decide)
        | exact ⟨0, Subtype.ext rfl⟩
        | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
        | exact ⟨1, Subtype.ext rfl⟩
        | exact ⟨1, Subtype.ext Sym2.eq_swap⟩
        | exact ⟨2, Subtype.ext rfl⟩
        | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
  have h01 : e 0 ≠ e 1 := fun h ↦
    absurd (congrArg Subtype.val h) (by decide : (s(0, 1) : Sym2 (Fin 4)) ≠ s(1, 2))
  have h02 : e 0 ≠ e 2 := fun h ↦
    absurd (congrArg Subtype.val h) (by decide : (s(0, 1) : Sym2 (Fin 4)) ≠ s(2, 3))
  have h12 : e 1 ≠ e 2 := fun h ↦
    absurd (congrArg Subtype.val h) (by decide : (s(1, 2) : Sym2 (Fin 4)) ≠ s(2, 3))
  constructor
  · intro hC a b p q hab hbp hpq hap haq hbq
    let f : Fin 4 → V := ![a, b, p, q]
    have hf : ∀ {i j}, (pathGraph 4).Adj i j → G.Adj (f i) (f j) := by
      intro i j h
      rw [pathGraph_adj] at h
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | simpa [f] using hab
        | simpa [f] using hab.symm
        | simpa [f] using hbp
        | simpa [f] using hbp.symm
        | simpa [f] using hpq
        | simpa [f] using hpq.symm
    have hinj : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hab.ne
        | exact absurd h hab.ne.symm
        | exact absurd h hap
        | exact absurd h hap.symm
        | exact absurd h haq
        | exact absurd h haq.symm
        | exact absurd h hbp.ne
        | exact absurd h hbp.ne.symm
        | exact absurd h hbq
        | exact absurd h hbq.symm
        | exact absurd h hpq.ne
        | exact absurd h hpq.ne.symm
    have hrain : Function.Injective (C.pullback (⟨⟨f, hf⟩, hinj⟩ : (pathGraph 4).Copy G).toHom) :=
      hC ⟨⟨f, hf⟩, hinj⟩
    exact ⟨hrain.ne h01, hrain.ne h02, hrain.ne h12⟩
  · intro h f
    have hadj : ∀ i j : Fin 4, i.val + 1 = j.val ∨ j.val + 1 = i.val → G.Adj (f i) (f j) :=
      fun i j hij ↦ f.toHom.map_adj (pathGraph_adj.mpr hij)
    obtain ⟨h₀₁, h₀₂, h₁₂⟩ := h (f 0) (f 1) (f 2) (f 3) (hadj 0 1 (by decide))
      (hadj 1 2 (by decide)) (hadj 2 3 (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
    change Function.Injective (C.pullback f.toHom)
    intro x y hxy
    obtain ⟨i, rfl⟩ := hsurj x
    obtain ⟨j, rfl⟩ := hsurj y
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hxy h₀₁
      | exact absurd hxy.symm h₀₁
      | exact absurd hxy h₀₂
      | exact absurd hxy.symm h₀₂
      | exact absurd hxy h₁₂
      | exact absurd hxy.symm h₁₂

/-- For fixed `ε > 0` and `c`, if `n` is large then no graph on `n` vertices with at least `ε n²`
edges has a labeling with at most `c n` labels that is rainbow for the path on four vertices. -/
theorem exists_forall_not_isRainbowFor_pathGraph_four (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : ℕ, r ≤ c * n → ∀ (G : SimpleGraph (Fin n))
      (C : G.EdgeLabeling (Fin r)), ε * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard →
        ¬ C.IsRainbowFor (pathGraph 4) := by
  obtain ⟨N, hN⟩ := RainbowPathFour.exists_forall_not_rainbow ε hε c
  exact ⟨N, fun n hn r hr G C hm hC ↦
    hN n hn r hr G C hm (isRainbowFor_pathGraph_four_iff.mp hC)⟩

/-- The statement of `Erdos810.erdos_810.variants.path_four`. -/
theorem path_four : False ↔
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), ε * n ^ 2 ≤ G.edgeSet.ncard ∧
      ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (pathGraph 4) := by
  refine ⟨False.elim, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨N, hN⟩ := exists_forall_not_isRainbowFor_pathGraph_four ε hε 1
  obtain ⟨n, ⟨G, hG, C, hC⟩, hn⟩ := (h.and (eventually_ge_atTop N)).exists
  exact hN n hn n (by omega) G C hG hC

/-- The statement of `Erdos810.erdos_810.variants.path_four_tendsto`. -/
theorem path_four_tendsto (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ (pathGraph 4) : ℝ) / n)
      atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨c, hc⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := exists_forall_not_isRainbowFor_pathGraph_four ε hε c
  filter_upwards [eventually_ceil_mul_sq_le_choose_two hε', eventually_ge_atTop N,
    eventually_gt_atTop 0] with n hle hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlt : c * n < maxAntiRamseyNumber n ⌈ε * (n : ℝ) ^ 2⌉₊ (pathGraph 4) := by
    by_contra! h
    obtain ⟨G, hG, C, hC⟩ := (maxAntiRamseyNumber_le_iff hle).mp h
    exact hN n hn (c * n) le_rfl G C (Nat.ceil_le.mp hG) hC
  rw [le_div_iff₀ hn0']
  have hle' : ((c * n : ℕ) : ℝ) ≤ maxAntiRamseyNumber n ⌈ε * (n : ℝ) ^ 2⌉₊ (pathGraph 4) := by
    exact_mod_cast hlt.le
  push_cast at hle'
  exact (mul_le_mul_of_nonneg_right hc hn0'.le).trans hle'

/-! ### Triple systems in which no seven points contain four triples -/

open Erdos810

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- Every set of exactly seven points contains at most three members of the family. -/
def SevenFourFree (H : Finset (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), S.card = 7 → (H.filter (fun t ↦ t ⊆ S)).card < 4

/-- For `n ≥ 7` the same holds for sets of at most seven points. -/
theorem SevenFourFree.card_filter_lt_four (hfree : SevenFourFree H) (hn : 7 ≤ n)
    (S : Finset (Fin n)) (hs : S.card ≤ 7) : (H.filter (fun t ↦ t ⊆ S)).card < 4 := by
  obtain ⟨U, hSU, _, hU⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hs
    (by simpa using hn)
  refine lt_of_le_of_lt (Finset.card_le_card ?_) (hfree U hU)
  exact Finset.monotone_filter_right _ (fun _ _ ht ↦ ht.trans hSU)

private theorem few_triples_on (hn : 7 ≤ n) (hfree : SevenFourFree H)
    (F : Finset ↥H) (S : Finset (Fin n)) (hs : S.card ≤ 7)
    (hsub : ∀ t ∈ F, t.val ⊆ S) : F.card < 4 := by
  refine lt_of_le_of_lt ?_ (hfree.card_filter_lt_four hn S hs)
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun t ht ↦ Finset.mem_filter.mpr ⟨t.property, hsub t ht⟩)
    Subtype.val_injective.injOn

/-- The unordered pairs of distinct points of a triple. -/
def shadowPairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  t.offDiag.image Sym2.mk.uncurry

theorem shadowPair_endpoints {t : Finset (Fin n)} {p : Sym2 (Fin n)} (hp : p ∈ shadowPairs t) :
    ¬p.IsDiag ∧ p.toFinset ⊆ t := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
  change ¬(s(x, y)).IsDiag ∧ (s(x, y)).toFinset ⊆ t
  refine ⟨by rwa [Sym2.mk_isDiag_iff], ?_⟩
  rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hx, hy⟩

/-- Four triples through one pair would use at most six points. -/
private theorem pair_degree_le_three (hn : 7 ≤ n) (hfree : SevenFourFree H)
    (hthree : ∀ t ∈ H, t.card = 3) (F : Finset ↥H) (p : Sym2 (Fin n)) :
    (F.filter (fun t ↦ p ∈ shadowPairs t.val)).card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨B, hB, hfour⟩ := Finset.exists_subset_card_eq (show 4 ≤ _ from h)
  have contains (t : ↥H) (ht : t ∈ B) := shadowPair_endpoints (Finset.mem_filter.mp (hB ht)).2
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have hp := Sym2.card_toFinset_of_not_isDiag p (contains t₀ ht₀).1
  let extra (t : ↥H) := t.val \ p.toFinset
  have hone (t : ↥H) (ht : t ∈ B) : (extra t).card = 1 := by
    dsimp only [extra]
    rw [Finset.card_sdiff_of_subset (contains t ht).2, hthree t t.property, hp]
  have hextra : (B.biUnion extra).card ≤ 4 := calc
    _ ≤ ∑ t ∈ B, (extra t).card := Finset.card_biUnion_le
    _ = ∑ _t ∈ B, 1 := Finset.sum_congr rfl hone
    _ = 4 := by simp [hfour]
  have hspan : (p.toFinset ∪ B.biUnion extra).card ≤ 7 := by
    have := Finset.card_union_le p.toFinset (B.biUnion extra)
    omega
  have := few_triples_on hn hfree B _ hspan (by
    intro t ht x hx
    by_cases hxp : x ∈ p.toFinset
    · exact Finset.mem_union_left _ hxp
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_sdiff.mpr ⟨hx, hxp⟩⟩))
  omega

/-- Hall's theorem chooses a different contained pair for every triple. -/
private theorem distinct_pairs (hn : 7 ≤ n) (hfree : SevenFourFree H)
    (hthree : ∀ t ∈ H, t.card = 3) :
    ∃ pair : ↥H → Sym2 (Fin n), Function.Injective pair ∧ ∀ t, pair t ∈ shadowPairs t.val := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun t : ↥H ↦ shadowPairs t.val)).mp
  intro F
  let P := F.biUnion (fun t ↦ shadowPairs t.val)
  have hleft (t : ↥H) (ht : t ∈ F) :
      3 ≤ (P.bipartiteAbove (fun u : ↥H ↦ fun p ↦ p ∈ shadowPairs u.val) t).card := by
    have heq : P.bipartiteAbove (fun u : ↥H ↦ fun p ↦ p ∈ shadowPairs u.val) t =
        shadowPairs t.val := by
      ext p
      rw [Finset.mem_bipartiteAbove]
      exact ⟨And.right, fun hp ↦ ⟨Finset.mem_biUnion.mpr ⟨t, ht, hp⟩, hp⟩⟩
    rw [heq, shadowPairs, Sym2.card_image_offDiag, hthree t t.property]
    decide
  have hcount := Finset.card_mul_le_card_mul (fun (t : ↥H) p ↦ p ∈ shadowPairs t.val)
    hleft (fun p _ ↦ pair_degree_le_three hn hfree hthree F p)
  change F.card ≤ P.card
  omega

private theorem rainbow_of_triple_labels (hn : 7 ≤ n) (hfree : SevenFourFree H)
    {G : SimpleGraph (Fin n)} (C : G.EdgeLabeling (Fin n)) (owner : G.edgeSet → ↥H)
    (hinj : Function.Injective owner)
    (htriple : ∀ e : G.edgeSet, (owner e).val = insert (C e) e.val.toFinset) :
    C.IsRainbowFor (cycleGraph 4) := by
  have hfour : Fintype.card (cycleGraph 4).edgeSet = 4 := by decide
  classical
  intro f
  let color (e : (cycleGraph 4).edgeSet) := C (f.mapEdgeSet e)
  change Function.Injective color
  by_contra hdup
  let vertices := Finset.univ.image (fun i : Fin 4 ↦ f i)
  let colors := Finset.univ.image color
  have hv : vertices.card ≤ 4 := by
    simpa using (Finset.card_image_le : vertices.card ≤ (Finset.univ : Finset (Fin 4)).card)
  have hc : colors.card < Fintype.card (cycleGraph 4).edgeSet := by
    apply lt_of_le_of_ne (Finset.card_image_le.trans_eq Finset.card_univ)
    intro heq
    apply hdup
    have hi := Finset.card_image_iff.mp (heq.trans Finset.card_univ.symm)
    exact fun a b hab ↦ hi (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  have hspan : (vertices ∪ colors).card ≤ 7 := by
    have := Finset.card_union_le vertices colors
    omega
  let family := Finset.univ.image (owner ∘ f.mapEdgeSet)
  have hfamily : family.card = 4 := by
    dsimp only [family]
    rw [Finset.card_image_of_injective _ (hinj.comp f.mapEdgeSet.injective),
      Finset.card_univ, hfour]
  have := few_triples_on hn hfree family _ hspan (by
    intro t ht
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Function.comp_apply, htriple]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem color (Finset.mem_univ e))
    · change x ∈ (Sym2.map (fun i ↦ f i) e.val).toFinset at hx
      obtain ⟨i, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx)
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  omega

/-- Assign one edge to each triple and use the third point of the triple as the edge label. -/
theorem exists_rainbowGraph_of_sevenFourFree (hn : 7 ≤ n) (hthree : ∀ t ∈ H, t.card = 3)
    (hfree : SevenFourFree H) :
    ∃ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin n)),
      G.edgeSet.ncard = H.card ∧ C.IsRainbowFor (cycleGraph 4) := by
  classical
  obtain ⟨pair, hinj, hpair⟩ := distinct_pairs hn hfree hthree
  let G := fromEdgeSet (Set.range pair)
  have edges : G.edgeSet = Set.range pair := by
    change (fromEdgeSet _).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    refine Set.Subset.antisymm (fun _ h ↦ h.1) ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, (shadowPair_endpoints (hpair t)).1⟩
  have rep (e : G.edgeSet) : ∃ t, pair t = e.val := edges.subset e.property
  let owner (e : G.edgeSet) : ↥H := (rep e).choose
  have owner_spec (e : G.edgeSet) : pair (owner e) = e.val := (rep e).choose_spec
  have owner_inj : Function.Injective owner := by
    intro e e' he
    exact Subtype.ext ((owner_spec e).symm.trans ((congrArg pair he).trans (owner_spec e')))
  have omitted (t : ↥H) : ∃ z, t.val = insert z (pair t).toFinset := by
    obtain ⟨hne, hsub⟩ := shadowPair_endpoints (hpair t)
    have hone : (t.val \ (pair t).toFinset).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hthree t t.property,
        Sym2.card_toFinset_of_not_isDiag _ hne]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
    exact ⟨z, by simpa [hz] using (Finset.sdiff_union_of_subset hsub).symm⟩
  let C : G.EdgeLabeling (Fin n) := fun e ↦ (omitted (owner e)).choose
  refine ⟨G, C, ?_, rainbow_of_triple_labels hn hfree C owner owner_inj ?_⟩
  · rw [edges, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro e
    calc
      (owner e).val = insert (C e) (pair (owner e)).toFinset := (omitted (owner e)).choose_spec
      _ = _ := by rw [owner_spec e]

/-- `g(n; 7, 4) ≤ M(n)` for every `n ≥ 7`. -/
theorem brownErdosSosTripleNumber_seven_four_le (hn : 7 ≤ n) :
    brownErdosSosTripleNumber n 7 4 ≤ maxRainbowC4Edges n := by
  apply csSup_le'
  rintro m ⟨H, rfl, hthree, hfree⟩
  obtain ⟨G, C, hcard, hrainbow⟩ := exists_rainbowGraph_of_sevenFourFree hn hthree hfree
  exact le_maxRainbowC4Edges_iff.mpr ⟨G, hcard.ge, C, hrainbow⟩

/-- The statement of `Erdos810.erdos_810.variants.brown_erdos_sos_seven_four`, with `c = 1`. -/
theorem brown_erdos_sos_seven_four :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * brownErdosSosTripleNumber n 7 4 ≤ maxRainbowC4Edges n := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [one_mul]
  exact_mod_cast brownErdosSosTripleNumber_seven_four_le hn

/-- The same in terms of the maximal anti-Ramsey number: `χ_S(n, g(n; 7, 4), C₄) ≤ n` for every
`n ≥ 7`. -/
theorem maxAntiRamseyNumber_brownErdosSosTripleNumber_le (hn : 7 ≤ n) :
    maxAntiRamseyNumber n (brownErdosSosTripleNumber n 7 4) (cycleGraph 4) ≤ n := by
  obtain ⟨G, hG, C, hC⟩ := le_maxRainbowC4Edges_iff.mp
    (brownErdosSosTripleNumber_seven_four_le hn)
  have hle : brownErdosSosTripleNumber n 7 4 ≤ n.choose 2 := by
    have := ncard_edgeSet_le_choose_two G
    rw [Fintype.card_fin] at this
    exact hG.trans this
  exact (maxAntiRamseyNumber_le_iff hle).mpr ⟨G, hG, C, hC⟩

/-! ### The proved statements are the ones in `Erdos810.lean` -/

example : type_of% @Erdos810.erdos_810.variants.path_four := path_four
example : type_of% @Erdos810.erdos_810.variants.path_four_tendsto := path_four_tendsto
example : type_of% @Erdos810.erdos_810.variants.brown_erdos_sos_seven_four :=
  brown_erdos_sos_seven_four

end Erdos810Proofs

#print axioms Erdos810Proofs.isRainbowFor_pathGraph_four_iff
#print axioms Erdos810Proofs.path_four
#print axioms Erdos810Proofs.path_four_tendsto
#print axioms Erdos810Proofs.brown_erdos_sos_seven_four
