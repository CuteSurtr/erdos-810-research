import Erdos810
import Mathlib.Data.List.Sublists

/-!
# Small values of `M(n)` for the definitions of `Erdos810.lean`: the checkers and the data

The finite part of `BruteForce.lean` (written for Lean 4.24.0, with its own copies of the definitions)
carried over to the definitions of `AntiRamsey.lean` and `Erdos810.lean`. `M(n) = 0, 0, 1, 3, 5, 7, 11`
for `n = 0, …, 6` and `M(n) ≥ 14, 17, 23, 30, 34, 40` for `n = 7, …, 12`. The finite checks are
evaluated by the kernel (`decide +kernel`); no native evaluation is used.
-/

open Filter SimpleGraph

namespace Erdos810

/-! ### Monotonicity and bounds -/

lemma HasRainbowC4.mono {n e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) (h : HasRainbowC4 n e₂) :
    HasRainbowC4 n e₁ := by
  rcases h with ⟨G, hG, C, hC⟩
  exact ⟨G, hle.trans hG, C, hC⟩

lemma HasRainbowC4.le_choose_two {n e : ℕ} (h : HasRainbowC4 n e) : e ≤ n.choose 2 := by
  rcases h with ⟨G, hG, -⟩
  have := ncard_edgeSet_le_choose_two G
  simp only [Fintype.card_fin] at this
  exact hG.trans this

lemma hasRainbowC4_iff_maxAntiRamseyNumber_le {n e : ℕ} (he : e ≤ n.choose 2) :
    HasRainbowC4 n e ↔ maxAntiRamseyNumber n e (cycleGraph 4) ≤ n :=
  (maxAntiRamseyNumber_le_iff he).symm

lemma maxRainbowC4Edges_le_choose_two (n : ℕ) : maxRainbowC4Edges n ≤ n.choose 2 :=
  ((le_maxRainbowC4Edges_iff).mp le_rfl).le_choose_two

lemma maxRainbowC4Edges_le_iff_not_hasRainbowC4 {n m : ℕ} :
    maxRainbowC4Edges n ≤ m ↔ ¬ HasRainbowC4 n (m + 1) := by
  rw [← le_maxRainbowC4Edges_iff]
  omega

lemma maxRainbowC4Edges_eq_of_bounds {n m : ℕ}
    (h_low : HasRainbowC4 n m) (h_high : ¬ HasRainbowC4 n (m + 1)) :
    maxRainbowC4Edges n = m := by
  have h₁ : m ≤ maxRainbowC4Edges n := le_maxRainbowC4Edges_iff.mpr h_low
  have h₂ : maxRainbowC4Edges n ≤ m := maxRainbowC4Edges_le_iff_not_hasRainbowC4.mpr h_high
  omega

/-! ### Exact values for $n \le 3$ -/

lemma cycleGraph_four_free_of_le_three {n : ℕ} (hn : n ≤ 3) (G : SimpleGraph (Fin n)) :
    (cycleGraph 4).Free G := by
  rintro ⟨f⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  omega

theorem maxRainbowC4Edges_eq_choose_two_of_le_three {n : ℕ} (hn : n ≤ 3) :
    maxRainbowC4Edges n = n.choose 2 := by
  refine le_antisymm (maxRainbowC4Edges_le_choose_two n) (le_maxRainbowC4Edges_iff.mpr ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact hasRainbowC4_zero 0
  · refine ⟨⊤, by rw [ncard_edgeSet_top, Fintype.card_fin], fun _ ↦ ⟨0, hn_pos⟩, ?_⟩
    exact EdgeLabeling.isRainbowFor_of_free (cycleGraph_four_free_of_le_three hn ⊤) _

theorem maxRainbowC4Edges_zero : maxRainbowC4Edges 0 = 0 :=
  maxRainbowC4Edges_eq_choose_two_of_le_three (by decide)

theorem maxRainbowC4Edges_one : maxRainbowC4Edges 1 = 0 :=
  maxRainbowC4Edges_eq_choose_two_of_le_three (by decide)

theorem maxRainbowC4Edges_two : maxRainbowC4Edges 2 = 1 :=
  maxRainbowC4Edges_eq_choose_two_of_le_three (by decide)

theorem maxRainbowC4Edges_three : maxRainbowC4Edges 3 = 3 :=
  maxRainbowC4Edges_eq_choose_two_of_le_three (by decide)

/-! ### Computable Verification Bridge for Lower Bounds (Certificates) -/

/-- Ordered vertex pairs `(u, v)` with `u < v` in `Fin n`. -/
def orderedPairsList (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter (fun p ↦ decide (p.1 < p.2))

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)

lemma nodup_orderedPairsList (n : ℕ) : (orderedPairsList n).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

lemma mem_orderedPairsList {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairsList n ↔ p.1 < p.2 := by
  rcases p with ⟨u, v⟩
  simp [orderedPairsList]

lemma length_filter_orderedPairsList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((orderedPairsList n).filter (fun p ↦ decide (G.Adj p.1 p.2))).length = G.edgeSet.ncard := by
  classical
  have hnodup : ((orderedPairsList n).filter (fun p ↦ decide (G.Adj p.1 p.2))).Nodup :=
    (nodup_orderedPairsList n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hfin : ((orderedPairsList n).filter (fun p ↦ decide (G.Adj p.1 p.2))).toFinset =
      (orderedPairs n).filter (fun p ↦ G.Adj p.1 p.2) := by
    ext p
    simp [orderedPairs, mem_orderedPairsList]
  rw [hfin, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact G.mem_edgeFinset.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (lt_asymm (h1 ▸ hp₁.1) (h2 ▸ hp₂.1)).elim
  · intro e he
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeSet] at he
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact ⟨(u, v), by simp [orderedPairs, hlt, he], rfl⟩
      · exact (he.ne rfl).elim
      · exact ⟨(v, u), by simp [orderedPairs, hgt, he.symm], Sym2.eq_swap⟩

def certLookup {n : ℕ} {K : Type*} (L : List ((Fin n × Fin n) × K)) (u v : Fin n) : Option K :=
  if u == v then none
  else
    let p := if u < v then (u, v) else (v, u)
    (L.find? (fun x ↦ x.1 == p)).map Prod.snd

lemma certLookup_symm {n : ℕ} {K : Type*} (L : List ((Fin n × Fin n) × K)) (u v : Fin n) :
    certLookup L u v = certLookup L v u := by
  unfold certLookup
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hne : (u == v) = false := beq_eq_false_iff_ne.mpr hlt.ne
    have hne' : (v == u) = false := beq_eq_false_iff_ne.mpr hlt.ne'
    have hnot : ¬ v < u := not_lt_of_gt hlt
    simp [hne, hne', hlt, hnot]
  · rfl
  · have hne : (u == v) = false := beq_eq_false_iff_ne.mpr hgt.ne'
    have hne' : (v == u) = false := beq_eq_false_iff_ne.mpr hgt.ne
    have hnot : ¬ u < v := not_lt_of_gt hgt
    simp [hne, hne', hgt, hnot]

lemma certLookup_self {n : ℕ} {K : Type*} (L : List ((Fin n × Fin n) × K)) (u : Fin n) :
    certLookup L u u = none := by
  simp [certLookup]

def graphOfCert {n : ℕ} {K : Type*} (L : List ((Fin n × Fin n) × K)) : SimpleGraph (Fin n) where
  Adj u v := (certLookup L u v).isSome
  symm := ⟨fun u v h ↦ by rwa [certLookup_symm]⟩
  loopless := ⟨fun u h ↦ by simp [certLookup_self] at h⟩

instance {n : ℕ} {K : Type*} (L : List ((Fin n × Fin n) × K)) :
    DecidableRel (graphOfCert L).Adj := fun u v ↦
  inferInstanceAs (Decidable ((certLookup L u v).isSome = true))

def certColor {n : ℕ} {K : Type*} [Inhabited K] (L : List ((Fin n × Fin n) × K)) (u v : Fin n) : K :=
  (certLookup L u v).getD default

lemma certColor_symm {n : ℕ} {K : Type*} [Inhabited K]
    (L : List ((Fin n × Fin n) × K)) (u v : Fin n) :
    certColor L u v = certColor L v u := by
  simp [certColor, certLookup_symm]

def labelingOfCert {n : ℕ} {K : Type*} [Inhabited K] (L : List ((Fin n × Fin n) × K)) :
    (graphOfCert L).EdgeLabeling K :=
  fun e ↦ Sym2.lift ⟨certColor L, certColor_symm L⟩ e.1

@[simp] lemma labelingOfCert_get {n : ℕ} {K : Type*} [Inhabited K]
    (L : List ((Fin n × Fin n) × K)) (u v : Fin n) (h : (graphOfCert L).Adj u v) :
    (labelingOfCert L).get u v h = certColor L u v := rfl

def checkCert {n : ℕ} {K : Type*} [Inhabited K] [DecidableEq K]
    (L : List ((Fin n × Fin n) × K)) (m : ℕ) : Bool :=
  decide (m ≤ ((orderedPairsList n).filter (fun p ↦ decide ((graphOfCert L).Adj p.1 p.2))).length) &&
  (List.finRange n).all fun a ↦
  (List.finRange n).all fun b ↦
  (List.finRange n).all fun c ↦
  (List.finRange n).all fun d ↦
    a == c || b == d ||
    !(graphOfCert L).Adj a b || !(graphOfCert L).Adj b c ||
    !(graphOfCert L).Adj c d || !(graphOfCert L).Adj d a ||
    decide ([certColor L a b, certColor L b c, certColor L c d, certColor L d a].Nodup)

lemma hasRainbowC4_of_checkCert {n m : ℕ} [NeZero n]
    {L : List ((Fin n × Fin n) × Fin n)} (h : checkCert L m = true) :
    HasRainbowC4 n m := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left] at h
  rcases h with ⟨hcard, hrainbow⟩
  rw [length_filter_orderedPairsList] at hcard
  refine ⟨graphOfCert L, hcard, labelingOfCert L, ?_⟩
  rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff]
  intro a b c d hab hbc hcd hda hac hbd
  have hd := hrainbow a b c d
  have hac' : (a == c) = false := beq_eq_false_iff_ne.mpr hac
  have hbd' : (b == d) = false := beq_eq_false_iff_ne.mpr hbd
  simp only [hac', hbd', hab, hbc, hcd, hda, decide_true, Bool.not_true,
    Bool.false_or, decide_eq_true_eq] at hd
  exact hd

/-! ### Computable Verification Bridge for Upper Bounds (Conflict-Clique Covers) -/

def sublistsOfLength {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsOfLength k xs).map (fun l ↦ x :: l) ++ sublistsOfLength (k + 1) xs

lemma mem_sublistsOfLength {α : Type*} {M L : List α} (h : List.Sublist M L) :
    M ∈ sublistsOfLength M.length L := by
  induction h with
  | slnil => simp [sublistsOfLength]
  | @cons M xs x _ ih =>
    cases hlen : M.length with
    | zero =>
      rw [List.length_eq_zero_iff.mp hlen]
      simp [sublistsOfLength]
    | succ k =>
      rw [hlen] at ih
      simp [sublistsOfLength, ih]
  | @cons_cons M xs x _ ih =>
    simp [sublistsOfLength, ih]

lemma length_filter_add_length_filter_not {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x ↦ !p x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [ hp] <;> omega

def complAdj {n : ℕ} (M : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  if u == v then false
  else
    let p := if u < v then (u, v) else (v, u)
    !(M.elem p)

lemma complAdj_symm {n : ℕ} (M : List (Fin n × Fin n)) (u v : Fin n) :
    complAdj M u v = complAdj M v u := by
  unfold complAdj
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hne : (u == v) = false := beq_eq_false_iff_ne.mpr hlt.ne
    have hne' : (v == u) = false := beq_eq_false_iff_ne.mpr hlt.ne'
    have hnot : ¬ v < u := not_lt_of_gt hlt
    simp [hne, hne', hlt, hnot]
  · rfl
  · have hne : (u == v) = false := beq_eq_false_iff_ne.mpr hgt.ne'
    have hne' : (v == u) = false := beq_eq_false_iff_ne.mpr hgt.ne
    have hnot : ¬ u < v := not_lt_of_gt hgt
    simp [hne, hne', hgt, hnot]

def complGraph {n : ℕ} (M : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := complAdj M u v = true
  symm := ⟨fun u v h ↦ by rwa [complAdj_symm]⟩
  loopless := ⟨fun u h ↦ by simp [complAdj] at h⟩

instance {n : ℕ} (M : List (Fin n × Fin n)) : DecidableRel (complGraph M).Adj := fun u v ↦
  inferInstanceAs (Decidable (complAdj M u v = true))

lemma complGraph_le_of_missing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    complGraph ((orderedPairsList n).filter (fun p ↦ !decide (G.Adj p.1 p.2))) ≤ G := by
  intro u v h
  dsimp [complGraph, complAdj] at h
  by_cases huv : u = v
  · subst huv; simp at h
  · have hbeq : (u == v) = false := beq_eq_false_iff_ne.mpr huv
    rw [if_neg (by simp [hbeq])] at h
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp only [hlt, ↓reduceIte, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not,
        List.mem_filter, mem_orderedPairsList, not_and, not_not] at h
      exact h trivial
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      simp only [hnot, ↓reduceIte, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not,
        List.mem_filter, mem_orderedPairsList, not_and, not_not] at h
      exact (h hgt).symm

def isC4Bool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (q : Fin n × Fin n × Fin n × Fin n) : Bool :=
  let (a, b, c, d) := q
  a != c && b != d && adj a b && adj b c && adj c d && adj d a

def sameEdge {n : ℕ} (p : Fin n × Fin n) (u v : Fin n) : Bool :=
  (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

lemma sym2_eq_of_sameEdge {n : ℕ} {p : Fin n × Fin n} {u v : Fin n}
    (h : sameEdge p u v = true) : (s(p.1, p.2) : Sym2 (Fin n)) = s(u, v) := by
  unfold sameEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rw [Sym2.eq_iff]
  exact h

def inC4Edges {n : ℕ} (p : Fin n × Fin n) (q : Fin n × Fin n × Fin n × Fin n) : Bool :=
  let (a, b, c, d) := q
  sameEdge p a b || sameEdge p b c || sameEdge p c d || sameEdge p d a

def isConflictCliqueFast {n : ℕ} (adj : Fin n → Fin n → Bool)
    (active : List (Fin n × Fin n × Fin n × Fin n)) (clq : List (Fin n × Fin n)) : Bool :=
  clq.all (fun p ↦ adj p.1 p.2) &&
  clq.all (fun p₁ ↦ clq.all (fun p₂ ↦
    p₁ == p₂ || active.any (fun q ↦ inC4Edges p₁ q && inC4Edges p₂ q)))

def checkCover (n k : ℕ) (cycles : List (Fin n × Fin n × Fin n × Fin n))
    (cliques : List (List (Fin n × Fin n))) : Bool :=
  cliques.all (fun clq ↦ decide (n < clq.length) && decide clq.Nodup &&
    clq.all (fun p ↦ decide (p.1 < p.2))) &&
  (sublistsOfLength k (orderedPairsList n)).all (fun M ↦
    let adj := complAdj M
    let active := cycles.filter (isC4Bool adj)
    cliques.any (fun clq ↦ isConflictCliqueFast adj active clq))

lemma not_isRainbowFor_complGraph_of_clique {n : ℕ} {M : List (Fin n × Fin n)}
    {cycles : List (Fin n × Fin n × Fin n × Fin n)} {clq : List (Fin n × Fin n)}
    (hlen : n < clq.length) (hnodup : clq.Nodup) (hlt : ∀ p ∈ clq, p.1 < p.2)
    (hclq : isConflictCliqueFast (complAdj M) (cycles.filter (isC4Bool (complAdj M))) clq = true)
    (C : (complGraph M).EdgeLabeling (Fin n)) :
    ¬ C.IsRainbowFor (cycleGraph 4) := by
  intro hC
  rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff] at hC
  unfold isConflictCliqueFast at hclq
  simp only [Bool.and_eq_true, List.all_eq_true] at hclq
  rcases hclq with ⟨hadj, hpair⟩
  have hedg : ∀ p ∈ clq, (complGraph M).Adj p.1 p.2 := fun p hp ↦ hadj p hp
  let f : Fin clq.length → Fin n := fun i ↦
    let p := clq.get i
    C ⟨s(p.1, p.2), hedg p (clq.get_mem i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hpne : clq.get i ≠ clq.get j := (List.nodup_iff_injective_get.mp hnodup).ne hne
    have hp := hpair (clq.get i) (clq.get_mem i) (clq.get j) (clq.get_mem j)
    have hbeq : (clq.get i == clq.get j) = false := beq_eq_false_iff_ne.mpr hpne
    simp only [hbeq, Bool.false_or, List.any_eq_true, List.mem_filter, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨a, b, c, d⟩, ⟨_, hc4⟩, ⟨hin1, hin2⟩⟩
    unfold isC4Bool at hc4
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc4
    rcases hc4 with ⟨⟨⟨⟨⟨hac, hbd⟩, hab⟩, hbc⟩, hcd⟩, hda⟩
    have hnodup4 := hC a b c d hab hbc hcd hda hac hbd
    let L4 : List (complGraph M).edgeSet :=
      [⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, d), hcd⟩, ⟨s(d, a), hda⟩]
    have hmap : L4.map C = [C.get a b hab, C.get b c hbc, C.get c d hcd, C.get d a hda] := rfl
    rw [← hmap] at hnodup4
    let e₁ : (complGraph M).edgeSet := ⟨s((clq.get i).1, (clq.get i).2), hedg _ (clq.get_mem i)⟩
    let e₂ : (complGraph M).edgeSet := ⟨s((clq.get j).1, (clq.get j).2), hedg _ (clq.get_mem j)⟩
    have he₁ : e₁ ∈ L4 := by
      unfold inC4Edges at hin1
      simp only [Bool.or_eq_true] at hin1
      simp only [L4, List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
      rcases hin1 with ((h1 | h2) | h3) | h4
      · exact Or.inl (sym2_eq_of_sameEdge h1)
      · exact Or.inr (Or.inl (sym2_eq_of_sameEdge h2))
      · exact Or.inr (Or.inr (Or.inl (sym2_eq_of_sameEdge h3)))
      · exact Or.inr (Or.inr (Or.inr (sym2_eq_of_sameEdge h4)))
    have he₂ : e₂ ∈ L4 := by
      unfold inC4Edges at hin2
      simp only [Bool.or_eq_true] at hin2
      simp only [L4, List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
      rcases hin2 with ((h1 | h2) | h3) | h4
      · exact Or.inl (sym2_eq_of_sameEdge h1)
      · exact Or.inr (Or.inl (sym2_eq_of_sameEdge h2))
      · exact Or.inr (Or.inr (Or.inl (sym2_eq_of_sameEdge h3)))
      · exact Or.inr (Or.inr (Or.inr (sym2_eq_of_sameEdge h4)))
    have heq : e₁ = e₂ :=
      (List.nodup_map_iff_inj_on (hnodup4.of_map C)).mp hnodup4 e₁ he₁ e₂ he₂ hij
    have hsym : s((clq.get i).1, (clq.get i).2) = s((clq.get j).1, (clq.get j).2) :=
      Subtype.ext_iff.mp heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpne (Prod.ext h1 h2)
    · exact lt_asymm (h1 ▸ hlt _ (clq.get_mem i)) (h2 ▸ hlt _ (clq.get_mem j))
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

lemma not_hasRainbowC4_of_checkCover {n m k : ℕ}
    {cycles : List (Fin n × Fin n × Fin n × Fin n)}
    {cliques : List (List (Fin n × Fin n))}
    (hmk : m + k = (orderedPairsList n).length)
    (hcov : checkCover n k cycles cliques = true) :
    ¬ HasRainbowC4 n m := by
  rintro ⟨G₀, hG₀, C₀, hC₀⟩
  obtain ⟨G, hGle, hGcard⟩ := exists_le_ncard_edgeSet_eq hG₀
  have hC : (C₀.pullback (Hom.ofLE hGle)).IsRainbowFor (cycleGraph 4) :=
    hC₀.pullback_ofLE hGle
  classical
  let M := (orderedPairsList n).filter (fun p ↦ !decide (G.Adj p.1 p.2))
  have hM_sub : List.Sublist M (orderedPairsList n) := List.filter_sublist
  have hM_len : M.length = k := by
    have hsum := length_filter_add_length_filter_not (orderedPairsList n)
      (fun p ↦ decide (G.Adj p.1 p.2))
    rw [length_filter_orderedPairsList G, hGcard] at hsum
    dsimp [M]
    omega
  have hM_mem : M ∈ sublistsOfLength k (orderedPairsList n) := by
    rw [← hM_len]
    exact mem_sublistsOfLength hM_sub
  unfold checkCover at hcov
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with ⟨hclq_props, hM_all⟩
  have hM_any := hM_all M hM_mem
  simp only [List.any_eq_true] at hM_any
  rcases hM_any with ⟨clq, hclq_mem, hclq_fast⟩
  rcases hclq_props clq hclq_mem with ⟨⟨hlen, hnodup⟩, hlt⟩
  have hle_compl : complGraph M ≤ G := complGraph_le_of_missing G
  have hC_compl : ((C₀.pullback (Hom.ofLE hGle)).pullback (Hom.ofLE hle_compl)).IsRainbowFor
      (cycleGraph 4) := hC.pullback_ofLE hle_compl
  exact not_isRainbowFor_complGraph_of_clique hlen hnodup hlt hclq_fast _ hC_compl

/-! ### Proved Lower-Bound Certificates for $4 \le n \le 12$ -/

def cert4 : List ((Fin 4 × Fin 4) × Fin 4) :=
  [((0, 1), 0), ((0, 2), 0), ((0, 3), 1), ((1, 2), 2), ((1, 3), 3)]

def cert5 : List ((Fin 5 × Fin 5) × Fin 5) :=
  [((0, 1), 4), ((0, 2), 3), ((0, 3), 2), ((0, 4), 0), ((1, 2), 1), ((1, 4), 4), ((2, 3), 0)]

def cert6 : List ((Fin 6 × Fin 6) × Fin 6) :=
  [((0, 1), 2), ((0, 2), 0), ((0, 3), 1), ((0, 5), 4), ((1, 2), 3), ((1, 3), 5),
   ((1, 4), 3), ((1, 5), 2), ((2, 3), 4), ((2, 4), 1), ((4, 5), 5)]

def cert7 : List ((Fin 7 × Fin 7) × Fin 7) :=
  [((0, 1), 6), ((0, 2), 0), ((0, 3), 6), ((0, 4), 1), ((0, 6), 4), ((1, 3), 0),
   ((1, 5), 3), ((1, 6), 5), ((2, 4), 5), ((2, 5), 1), ((2, 6), 2), ((3, 4), 2),
   ((4, 6), 3), ((5, 6), 2)]

def cert8 : List ((Fin 8 × Fin 8) × Fin 8) :=
  [((0, 1), 2), ((0, 2), 6), ((0, 3), 0), ((0, 4), 7), ((0, 5), 6), ((0, 6), 2),
   ((1, 4), 3), ((1, 5), 0), ((1, 6), 1), ((2, 3), 1), ((2, 5), 3), ((2, 6), 4),
   ((3, 4), 4), ((3, 6), 5), ((4, 5), 5), ((5, 7), 7), ((6, 7), 5)]

def cert9 : List ((Fin 9 × Fin 9) × Fin 9) :=
  [((0, 1), 0), ((0, 2), 6), ((0, 4), 7), ((0, 5), 5), ((0, 6), 2), ((0, 8), 0),
   ((1, 3), 1), ((1, 4), 8), ((1, 6), 6), ((1, 8), 3), ((2, 4), 1), ((2, 5), 2),
   ((2, 7), 3), ((2, 8), 4), ((3, 4), 4), ((3, 5), 6), ((3, 6), 3), ((3, 7), 0),
   ((4, 6), 5), ((5, 7), 1), ((5, 8), 8), ((6, 7), 8), ((7, 8), 7)]

def cert10 : List ((Fin 10 × Fin 10) × Fin 10) :=
  [((0, 3), 9), ((0, 4), 3), ((0, 5), 0), ((0, 6), 5), ((0, 7), 2), ((0, 9), 1),
   ((1, 2), 1), ((1, 3), 5), ((1, 5), 3), ((1, 7), 8), ((1, 8), 2), ((1, 9), 6),
   ((2, 5), 7), ((2, 6), 3), ((2, 7), 4), ((2, 8), 5), ((2, 9), 9), ((3, 4), 7),
   ((3, 5), 2), ((3, 6), 4), ((3, 9), 8), ((4, 5), 6), ((4, 6), 8), ((4, 7), 1),
   ((4, 8), 9), ((5, 9), 4), ((6, 7), 0), ((6, 8), 6), ((7, 8), 7), ((8, 9), 0)]

def cert11 : List ((Fin 11 × Fin 11) × Fin 11) :=
  [((0, 1), 2), ((0, 2), 10), ((0, 4), 6), ((0, 5), 8), ((0, 7), 5), ((0, 9), 0),
   ((1, 3), 9), ((1, 4), 4), ((1, 6), 3), ((1, 9), 5), ((1, 10), 10), ((2, 4), 1),
   ((2, 5), 2), ((2, 6), 8), ((2, 7), 10), ((2, 8), 0), ((2, 9), 9), ((3, 5), 1),
   ((3, 7), 7), ((3, 8), 8), ((3, 9), 3), ((3, 10), 0), ((4, 5), 3), ((4, 6), 9),
   ((4, 8), 7), ((5, 8), 4), ((5, 9), 7), ((6, 7), 4), ((6, 8), 6), ((6, 10), 2),
   ((7, 8), 3), ((7, 10), 1), ((8, 10), 5), ((9, 10), 6)]

def cert12 : List ((Fin 12 × Fin 12) × Fin 12) :=
  [((0, 1), 0), ((0, 3), 4), ((0, 5), 1), ((0, 6), 3), ((0, 9), 8), ((0, 10), 11),
   ((1, 2), 10), ((1, 3), 9), ((1, 4), 8), ((1, 6), 6), ((1, 8), 2), ((1, 9), 7),
   ((2, 4), 3), ((2, 6), 4), ((2, 7), 8), ((2, 9), 1), ((2, 11), 6), ((3, 4), 7),
   ((3, 6), 5), ((3, 7), 6), ((3, 8), 3), ((4, 5), 5), ((4, 6), 11), ((4, 8), 0),
   ((4, 11), 9), ((5, 7), 10), ((5, 9), 4), ((5, 10), 6), ((5, 11), 2), ((6, 9), 2),
   ((6, 10), 10), ((7, 8), 1), ((7, 9), 3), ((7, 10), 9), ((7, 11), 11), ((8, 10), 8),
   ((8, 11), 4), ((9, 10), 5), ((9, 11), 0), ((10, 11), 7)]

/-! ### Four-cycles and conflict cliques for $n = 4, 5, 6$ -/

def cycles4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)]
def cliques4 : List (List (Fin 4 × Fin 4)) :=
  [[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]]

def cycles5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 2), (0, 1, 3, 4), (0, 1, 4, 2), (0, 1, 4, 3),
   (0, 2, 1, 3), (0, 2, 1, 4), (0, 2, 3, 4), (0, 2, 4, 3), (0, 3, 1, 4), (0, 3, 2, 4),
   (1, 2, 3, 4), (1, 2, 4, 3), (1, 3, 2, 4)]
def cliques5 : List (List (Fin 5 × Fin 5)) :=
  [[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
   [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)],
   [(0, 1), (0, 4), (1, 2), (1, 3), (2, 4), (3, 4)],
   [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)],
   [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)],
   [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 4)],
   [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (3, 4)],
   [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4)],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)],
   [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4)],
   [(0, 1), (0, 3), (0, 4), (1, 2), (2, 3), (2, 4)],
   [(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (3, 4)]]

def cycles6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 2), (0, 1, 3, 4), (0, 1, 3, 5),
   (0, 1, 4, 2), (0, 1, 4, 3), (0, 1, 4, 5), (0, 1, 5, 2), (0, 1, 5, 3), (0, 1, 5, 4),
   (0, 2, 1, 3), (0, 2, 1, 4), (0, 2, 1, 5), (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 3),
   (0, 2, 4, 5), (0, 2, 5, 3), (0, 2, 5, 4), (0, 3, 1, 4), (0, 3, 1, 5), (0, 3, 2, 4),
   (0, 3, 2, 5), (0, 3, 4, 5), (0, 3, 5, 4), (0, 4, 1, 5), (0, 4, 2, 5), (0, 4, 3, 5),
   (1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 3), (1, 2, 4, 5), (1, 2, 5, 3), (1, 2, 5, 4),
   (1, 3, 2, 4), (1, 3, 2, 5), (1, 3, 4, 5), (1, 3, 5, 4), (1, 4, 2, 5), (1, 4, 3, 5),
   (2, 3, 4, 5), (2, 3, 5, 4), (2, 4, 3, 5)]
def cliques6 : List (List (Fin 6 × Fin 6)) :=
  [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
   [(0, 2), (0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5)],
   [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (3, 4)],
   [(0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3)],
   [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4)],
   [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5)],
   [(0, 1), (0, 5), (1, 2), (1, 3), (1, 4), (2, 5), (3, 5)],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4)],
   [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4)],
   [(0, 1), (0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4)],
   [(0, 1), (0, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4)],
   [(0, 1), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (3, 4)],
   [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5)],
   [(0, 1), (0, 2), (0, 3), (0, 5), (1, 4), (2, 4), (3, 4)],
   [(0, 2), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5)],
   [(0, 3), (0, 5), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4)],
   [(0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (2, 3), (3, 4)],
   [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)],
   [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4)],
   [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4)]]

end Erdos810
