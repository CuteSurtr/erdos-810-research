import PolySupp.Core
import Mathlib.Data.Set.Card

/-!
# The graph-theoretic form of condition B

* `ncard_edgeSet`: the number of edges of the selected graph is `m = ∑ |D_a|`;
* `condB_iff`: condition B for the selected graph, stated with `SimpleGraph` and 4-cycles, is
  equivalent to its elementary form in terms of rows and columns.  Properness is automatic.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

namespace Palette

variable {F : Type*} [Field F] {P : Palette F}

theorem adj_inl_inr {x y : F} :
    P.graph.Adj (Sum.inl x) (Sum.inr y) ↔ ∃ a, P.Edge a x y := by
  constructor
  · rintro (⟨a, x', y', h, h1, h2⟩ | ⟨a, x', y', h, h1, h2⟩)
    · cases h1
      cases h2
      exact ⟨a, h⟩
    · cases h1
  · rintro ⟨a, h⟩
    exact h.adj

theorem not_adj_inl_inl {x z : F} : ¬ P.graph.Adj (Sum.inl x) (Sum.inl z) := by
  rintro (⟨a, x', y', h, h1, h2⟩ | ⟨a, x', y', h, h1, h2⟩)
  · cases h2
  · cases h2

theorem not_adj_inr_inr {x z : F} : ¬ P.graph.Adj (Sum.inr x) (Sum.inr z) := by
  rintro (⟨a, x', y', h, h1, h2⟩ | ⟨a, x', y', h, h1, h2⟩)
  · cases h1
  · cases h1

/-- No edge carries two colours. -/
def Simple (P : Palette F) : Prop := ∀ a c x y, P.Edge a x y → P.Edge c x y → a = c

/-- Every 4-cycle `x, y, z, w` (rows `x ≠ z`, columns `y ≠ w`) has four different colours. -/
def RainbowRectangles (P : Palette F) : Prop :=
  ∀ a₁ a₂ a₃ a₄ x z y w, x ≠ z → y ≠ w → P.Edge a₁ x y → P.Edge a₂ z y → P.Edge a₃ z w →
    P.Edge a₄ x w → a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄

theorem CondB.rainbowRectangles (hB : P.CondB) : P.RainbowRectangles := by
  obtain ⟨C, hC, hP⟩ := hB
  intro a₁ a₂ a₃ a₄ x z y w hxz hyw h1 h2 h3 h4
  let v : Fin 4 → F ⊕ F := ![Sum.inl x, Sum.inr y, Sum.inl z, Sum.inr w]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm hxz, Ne.symm hyw]
  have hadj : ∀ i, P.graph.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact h1.adj
    · exact h2.adj.symm
    · exact h3.adj
    · exact h4.adj.symm
  have hinj := hP.rainbow v hv hadj
  have c0 : C s(v 0, v (0 + 1)) = a₁ := hC _ _ _ h1
  have c1 : C s(v 1, v (1 + 1)) = a₂ := by
    have : s(v 1, v (1 + 1)) = s(Sum.inl z, Sum.inr y) := Sym2.eq_swap
    rw [this]
    exact hC _ _ _ h2
  have c2 : C s(v 2, v (2 + 1)) = a₃ := hC _ _ _ h3
  have c3 : C s(v 3, v (3 + 1)) = a₄ := by
    have : s(v 3, v (3 + 1)) = s(Sum.inl x, Sum.inr w) := Sym2.eq_swap
    rw [this]
    exact hC _ _ _ h4
  rw [← c0, ← c1, ← c2, ← c3]
  exact ⟨hinj.ne (by decide : (0 : Fin 4) ≠ 1), hinj.ne (by decide : (0 : Fin 4) ≠ 2),
    hinj.ne (by decide : (0 : Fin 4) ≠ 3), hinj.ne (by decide : (1 : Fin 4) ≠ 2),
    hinj.ne (by decide : (1 : Fin 4) ≠ 3), hinj.ne (by decide : (2 : Fin 4) ≠ 3)⟩

/-- **Condition B in elementary form.** -/
theorem condB_iff : P.CondB ↔ P.Simple ∧ P.RainbowRectangles := by
  constructor
  · intro hB
    exact ⟨fun a c x y h h' => hB.simple h h', hB.rainbowRectangles⟩
  · rintro ⟨hS, hR⟩
    obtain ⟨C, hC⟩ : ∃ C : Sym2 (F ⊕ F) → Fˣ,
        ∀ a x y, P.Edge a x y → C s(Sum.inl x, Sum.inr y) = a := by
      classical
      let C : Sym2 (F ⊕ F) → Fˣ := fun e =>
        if h : ∃ a x y, P.Edge a x y ∧ e = s(Sum.inl x, Sum.inr y) then h.choose else 1
      refine ⟨C, ?_⟩
      intro a x y h
      have hex : ∃ a' x' y', P.Edge a' x' y' ∧
          (s(Sum.inl x, Sum.inr y) : Sym2 (F ⊕ F)) = s(Sum.inl x', Sum.inr y') :=
        ⟨a, x, y, h, rfl⟩
      have hc : C s(Sum.inl x, Sum.inr y) = hex.choose := dif_pos hex
      rw [hc]
      obtain ⟨x', y', h', he⟩ := hex.choose_spec
      have hxy : x = x' ∧ y = y' := by
        rw [Sym2.eq_iff] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
        · cases h1
      obtain ⟨rfl, rfl⟩ := hxy
      exact hS _ _ _ _ h' h
    have hC' : ∀ a x y, P.Edge a x y → C s(Sum.inr y, Sum.inl x) = a := by
      intro a x y h
      rw [Sym2.eq_swap]
      exact hC a x y h
    refine ⟨C, hC, ⟨?_, ?_⟩⟩
    · intro u v w huv huw hcol
      rcases u with x | y
      · rcases v with v | v
        · exact absurd huv not_adj_inl_inl
        rcases w with w | w
        · exact absurd huw not_adj_inl_inl
        obtain ⟨a, ha⟩ := adj_inl_inr.mp huv
        obtain ⟨c, hc⟩ := adj_inl_inr.mp huw
        rw [hC _ _ _ ha, hC _ _ _ hc] at hcol
        subst hcol
        rw [← ha.2.2, ← hc.2.2]
      · rcases v with v | v
        swap
        · exact absurd huv not_adj_inr_inr
        rcases w with w | w
        swap
        · exact absurd huw not_adj_inr_inr
        obtain ⟨a, ha⟩ := adj_inl_inr.mp huv.symm
        obtain ⟨c, hc⟩ := adj_inl_inr.mp huw.symm
        rw [hC' _ _ _ ha, hC' _ _ _ hc] at hcol
        subst hcol
        have : P.line a v = P.line a w := ha.2.2.trans hc.2.2.symm
        rw [line_injective a this]
    · intro v hv hadj
      have h01 : P.graph.Adj (v 0) (v 1) := hadj 0
      have h12 : P.graph.Adj (v 1) (v 2) := hadj 1
      have h23 : P.graph.Adj (v 2) (v 3) := hadj 2
      have h30 : P.graph.Adj (v 3) (v 0) := hadj 3
      have n02 : v 0 ≠ v 2 := hv.ne (by decide)
      have n13 : v 1 ≠ v 3 := hv.ne (by decide)
      have main : ∀ v0 v1 v2 v3 : F ⊕ F, P.graph.Adj v0 v1 → P.graph.Adj v1 v2 →
          P.graph.Adj v2 v3 → P.graph.Adj v3 v0 → v0 ≠ v2 → v1 ≠ v3 →
          C s(v0, v1) ≠ C s(v1, v2) ∧ C s(v0, v1) ≠ C s(v2, v3) ∧
          C s(v0, v1) ≠ C s(v3, v0) ∧ C s(v1, v2) ≠ C s(v2, v3) ∧
          C s(v1, v2) ≠ C s(v3, v0) ∧ C s(v2, v3) ≠ C s(v3, v0) := by
        clear hv hadj h01 h12 h23 h30 n02 n13 v
        intro v0 v1 v2 v3 h01 h12 h23 h30 n02 n13
        rcases v0 with x | y
        · rcases v1 with y | y
          · exact absurd h01 not_adj_inl_inl
          rcases v2 with z | z
          swap
          · exact absurd h12 not_adj_inr_inr
          rcases v3 with w | w
          · exact absurd h23 not_adj_inl_inl
          obtain ⟨a₁, h1⟩ := adj_inl_inr.mp h01
          obtain ⟨a₂, h2⟩ := adj_inl_inr.mp h12.symm
          obtain ⟨a₃, h3⟩ := adj_inl_inr.mp h23
          obtain ⟨a₄, h4⟩ := adj_inl_inr.mp h30.symm
          rw [hC _ _ _ h1, hC' _ _ _ h2, hC _ _ _ h3, hC' _ _ _ h4]
          exact hR a₁ a₂ a₃ a₄ x z y w (fun h => n02 (congrArg Sum.inl h))
            (fun h => n13 (congrArg Sum.inr h)) h1 h2 h3 h4
        · rcases v1 with x | x
          swap
          · exact absurd h01 not_adj_inr_inr
          rcases v2 with w | w
          · exact absurd h12 not_adj_inl_inl
          rcases v3 with z | z
          swap
          · exact absurd h23 not_adj_inr_inr
          obtain ⟨a₁, h1⟩ := adj_inl_inr.mp h01.symm
          obtain ⟨a₂, h2⟩ := adj_inl_inr.mp h12
          obtain ⟨a₃, h3⟩ := adj_inl_inr.mp h23.symm
          obtain ⟨a₄, h4⟩ := adj_inl_inr.mp h30
          rw [hC' _ _ _ h1, hC _ _ _ h2, hC' _ _ _ h3, hC _ _ _ h4]
          have hxz : x ≠ z := fun h => n13 (congrArg Sum.inl h)
          have hyw : y ≠ w := fun h => n02 (congrArg Sum.inr h)
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hR a₁ a₄ a₃ a₂ x z y w hxz hyw h1 h4 h3 h2
          exact ⟨k3, k2, k1, k6.symm, k5.symm, k4.symm⟩
      obtain ⟨k01, k02, k03, k12, k13, k23⟩ :=
        main (v 0) (v 1) (v 2) (v 3) h01 h12 h23 h30 n02 n13
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd hij k01
        | exact absurd hij k02
        | exact absurd hij k03
        | exact absurd hij k12
        | exact absurd hij k13
        | exact absurd hij k23
        | exact absurd hij.symm k01
        | exact absurd hij.symm k02
        | exact absurd hij.symm k03
        | exact absurd hij.symm k12
        | exact absurd hij.symm k13
        | exact absurd hij.symm k23

/-- The number of edges of the selected graph is `m = ∑ |D_a|`. -/
theorem ncard_edgeSet (hB : P.CondB) : P.graph.edgeSet.ncard = P.m := by
  classical
  have hset : P.graph.edgeSet =
      (fun u : F × F => (s(Sum.inl u.1, Sum.inr u.2) : Sym2 (F ⊕ F))) '' (P.E : Set (F × F)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨a, x, y, h, rfl, rfl⟩ | ⟨a, x, y, h, rfl, rfl⟩)
        · exact ⟨(x, y), mem_coe.mpr (mem_E.mpr ⟨a, h⟩), rfl⟩
        · exact ⟨(x, y), mem_coe.mpr (mem_E.mpr ⟨a, h⟩), Sym2.eq_swap⟩
      · rintro ⟨⟨x, y⟩, hxy, he⟩
        obtain ⟨a, h⟩ := mem_E.mp (mem_coe.mp hxy)
        have hadj : P.graph.Adj (Sum.inl x) (Sum.inr y) := h.adj
        rw [← SimpleGraph.mem_edgeSet] at hadj ⊢
        rw [← he]
        exact hadj
  have hinj : Function.Injective
      (fun u : F × F => (s(Sum.inl u.1, Sum.inr u.2) : Sym2 (F ⊕ F))) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at h
    exact Prod.ext h.1 h.2
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, card_E hB]

end Palette

end PolySupp
