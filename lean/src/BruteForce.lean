import Erdos810
import Mathlib.Util.AssertNoSorry
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Compatibility shim for Lean 4.33.1 port of Erdős #810

Imports the literal Lean 4.33.1 `Erdos810` (and transitively `AntiRamsey`) module from
the `erdos-810-lean` repository without duplicating or weakening any of its definitions
(`SimpleGraph.EdgeLabeling`, `SimpleGraph.cycleGraph`, `SimpleGraph.EdgeLabeling.IsRainbowFor`,
`Erdos810.erdos_810`, `Hypergraph.configurationExtremalNumber`), and provides only the
finite extremal function wrapper `HasRainbowC4` / `maxRainbowC4Edges` used by the ported
`hall-reduction` modules.
-/

set_option autoImplicit false

open Filter SimpleGraph

namespace Erdos810

/-- `HasRainbowC4 n e` holds if there exists a graph on `n` vertices with at least `e` edges and an
`n`-edge-labeling in which every $C_4$ is rainbow. -/
def HasRainbowC4 (n e : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), e ≤ G.edgeSet.ncard ∧
    ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (cycleGraph 4)

lemma HasRainbowC4.mono {n e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) (h : HasRainbowC4 n e₂) :
    HasRainbowC4 n e₁ := by
  rcases h with ⟨G, hG, C, hC⟩
  exact ⟨G, hle.trans hG, C, hC⟩

lemma HasRainbowC4.le_choose_two {n e : ℕ} (h : HasRainbowC4 n e) : e ≤ n.choose 2 := by
  rcases h with ⟨G, hG, -⟩
  have := ncard_edgeSet_le_choose_two G
  simp only [Fintype.card_fin] at this
  exact hG.trans this

lemma hasRainbowC4_zero (n : ℕ) : HasRainbowC4 n 0 := by
  refine ⟨⊥, Nat.zero_le _, fun e ↦ False.elim (by simpa using e.2), ?_⟩
  refine EdgeLabeling.isRainbowFor_of_free ?_ _
  rintro ⟨f⟩
  exact f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)

/-- The finite extremal function $M(n)$ for Erdős Problem #810: the maximum number of edges in a
graph on `n` vertices that can be colored with `n` colors so that every $C_4$ is rainbow. -/
noncomputable def maxRainbowC4Edges (n : ℕ) : ℕ :=
  sSup {e | HasRainbowC4 n e}

lemma bddAbove_hasRainbowC4 (n : ℕ) : BddAbove {e | HasRainbowC4 n e} :=
  ⟨n.choose 2, fun _ h ↦ h.le_choose_two⟩

lemma le_maxRainbowC4Edges_iff {n e : ℕ} :
    e ≤ maxRainbowC4Edges n ↔ HasRainbowC4 n e := by
  constructor
  · intro he
    have hmem : maxRainbowC4Edges n ∈ {e | HasRainbowC4 n e} :=
      Nat.sSup_mem ⟨0, hasRainbowC4_zero n⟩ (bddAbove_hasRainbowC4 n)
    exact hmem.mono he
  · intro h
    exact le_csSup (bddAbove_hasRainbowC4 n) h

lemma maxRainbowC4Edges_le_choose_two (n : ℕ) : maxRainbowC4Edges n ≤ n.choose 2 :=
  ((le_maxRainbowC4Edges_iff).mp le_rfl).le_choose_two

/-- Erdős Problem #810 is equivalent to the statement that $M(n) \ge \varepsilon n^2$ for some
$\varepsilon > 0$ and all sufficiently large $n$. -/
theorem erdos_810_iff_maxRainbowC4Edges :
    (∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), ε * n ^ 2 ≤ G.edgeSet.ncard ∧
      ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (cycleGraph 4)) ↔
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε * n ^ 2 ≤ maxRainbowC4Edges n := by
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ Filter.eventually_congr <|
    Eventually.of_forall fun n ↦ ?_
  rw [← Nat.ceil_le, le_maxRainbowC4Edges_iff]
  simp only [HasRainbowC4, Nat.ceil_le]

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

end Erdos810
