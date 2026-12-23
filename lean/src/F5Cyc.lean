import AntiRamsey
import Mathlib.Tactic.Abel

/-! # the bipartite cyclic family, difference convention

`G` an additive commutative group (the main case is `G` finite, `n = #G`; finiteness is not used).
A base is indexed by `D : Finset G` with `α : G → G` and `β d = α d - d`.
Graph `cycGraph D` on `G ⊕ G` (`Sum.inl x` = `(L,x)`, `Sum.inr y` = `(R,y)`):
`(L,x) ~ (R,y)` iff `x - y ∈ D`; no other edges. The edge `(L,x)(R,y)` gets colour `x - α (x - y) ∈ G`
(`cycLabeling D α`). "Valid" = the package's `C.IsRainbowFor (cycleGraph 4)` (erdos-lean `AntiRamsey`),
"proper" = `C.IsProper` (same file).

* `isProper_iff`: proper ⟺ `α` and `β` injective on `D`.
* (T1) `valid_iff_criterion`: if `α`, `β` are injective on `D`, then
  valid ⟺ no `d₁ ≠ d₂` in `D` with `α d₁ - β d₂ ∈ D` and `α d₂ - β d₁ ∈ D`.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F5

variable {G : Type*} [AddCommGroup G]

/-- One orientation of the edge relation: `(L,x) → (R,y)` iff `x - y ∈ D`. -/
def cycRel (D : Finset G) : G ⊕ G → G ⊕ G → Prop
  | Sum.inl x, Sum.inr y => x - y ∈ D
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- The bipartite cyclic graph on `G ⊕ G`: `(L,x) ~ (R,y)` iff `x - y ∈ D`. -/
def cycGraph (D : Finset G) : SimpleGraph (G ⊕ G) := SimpleGraph.fromRel (cycRel D)

/-- Colour of the edge `(L,x)(R,y)`. -/
def kap (α : G → G) (x y : G) : G := x - α (x - y)

/-- Symmetric colour function on ordered vertex pairs (value on non-edges irrelevant). -/
def cycCol (α : G → G) : G ⊕ G → G ⊕ G → G
  | Sum.inl x, Sum.inr y => kap α x y
  | Sum.inr y, Sum.inl x => kap α x y
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

theorem cycCol_symm (α : G → G) (a b : G ⊕ G) : cycCol α b a = cycCol α a b := by
  cases a <;> cases b <;> rfl

/-- The edge labelling of the cyclic family: `(L,x)(R,y) ↦ x - α (x - y)`. -/
def cycLabeling (D : Finset G) (α : G → G) : (cycGraph D).EdgeLabeling G :=
  EdgeLabeling.mk (fun a b _ => cycCol α a b) (fun a b _ => cycCol_symm α a b)

theorem get_cyc {D : Finset G} {α : G → G} {a b : G ⊕ G} (h : (cycGraph D).Adj a b) :
    (cycLabeling D α).get a b h = cycCol α a b :=
  EdgeLabeling.get_mk _ _ a b h

theorem adj_inl_inr {D : Finset G} {x y : G} :
    (cycGraph D).Adj (Sum.inl x) (Sum.inr y) ↔ x - y ∈ D := by
  show Sum.inl x ≠ Sum.inr y ∧ (x - y ∈ D ∨ False) ↔ x - y ∈ D
  exact ⟨fun h => h.2.elim id False.elim, fun h => ⟨Sum.inl_ne_inr, Or.inl h⟩⟩

theorem adj_inr_inl {D : Finset G} {x y : G} :
    (cycGraph D).Adj (Sum.inr y) (Sum.inl x) ↔ x - y ∈ D := by
  show Sum.inr y ≠ Sum.inl x ∧ (False ∨ x - y ∈ D) ↔ x - y ∈ D
  exact ⟨fun h => h.2.elim False.elim id, fun h => ⟨Sum.inr_ne_inl, Or.inr h⟩⟩

theorem not_adj_inl_inl {D : Finset G} {x x' : G} : ¬(cycGraph D).Adj (Sum.inl x) (Sum.inl x') := by
  show ¬(Sum.inl x ≠ Sum.inl x' ∧ (False ∨ False))
  exact fun h => h.2.elim id id

theorem not_adj_inr_inr {D : Finset G} {y y' : G} : ¬(cycGraph D).Adj (Sum.inr y) (Sum.inr y') := by
  show ¬(Sum.inr y ≠ Sum.inr y' ∧ (False ∨ False))
  exact fun h => h.2.elim id id

/-! ### Colour comparisons on a 4-cycle -/

/-- Two edges at the same left vertex `(L,x)`. -/
theorem kap_ne_L {D : Finset G} {α : G → G} (hα : Set.InjOn α D) {x y y' : G}
    (h : x - y ∈ D) (h' : x - y' ∈ D) (hy : y ≠ y') : kap α x y ≠ kap α x y' := by
  intro he
  have he' : x - α (x - y) = x - α (x - y') := he
  have h1 : α (x - y) = α (x - y') := sub_right_inj.1 he'
  exact hy (sub_right_inj.1 (hα (Finset.mem_coe.2 h) (Finset.mem_coe.2 h') h1))

/-- Two edges at the same right vertex `(R,y)`. -/
theorem kap_ne_R {D : Finset G} {α : G → G} (hβ : Set.InjOn (fun d => α d - d) D) {x x' y : G}
    (h : x - y ∈ D) (h' : x' - y ∈ D) (hx : x ≠ x') : kap α x y ≠ kap α x' y := by
  intro he
  have he' : x - α (x - y) = x' - α (x' - y) := he
  have h1 : α (x - y) - (x - y) = α (x' - y) - (x' - y) := by
    calc α (x - y) - (x - y) = y - (x - α (x - y)) := by abel
      _ = y - (x' - α (x' - y)) := by rw [he']
      _ = α (x' - y) - (x' - y) := by abel
  exact hx (sub_left_inj.1 (hβ (Finset.mem_coe.2 h) (Finset.mem_coe.2 h') h1))

/-- Two opposite edges `(L,x₁)(R,y₁)`, `(L,x₂)(R,y₂)` of a 4-cycle with equal colours give a bad pair. -/
theorem bad_of_kap_eq {D : Finset G} {α : G → G} {x₁ x₂ y₁ y₂ : G} (h11 : x₁ - y₁ ∈ D)
    (h22 : x₂ - y₂ ∈ D) (h12 : x₁ - y₂ ∈ D) (h21 : x₂ - y₁ ∈ D) (hx : x₁ ≠ x₂)
    (he : kap α x₁ y₁ = kap α x₂ y₂) :
    ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ α d₁ - (α d₂ - d₂) ∈ D ∧ α d₂ - (α d₁ - d₁) ∈ D := by
  have he' : x₁ - α (x₁ - y₁) = x₂ - α (x₂ - y₂) := he
  refine ⟨x₁ - y₁, h11, x₂ - y₂, h22, ?_, ?_, ?_⟩
  · intro hd
    rw [hd] at he'
    exact hx (sub_left_inj.1 he')
  · have e : α (x₁ - y₁) - (α (x₂ - y₂) - (x₂ - y₂)) = x₁ - y₂ := by
      calc α (x₁ - y₁) - (α (x₂ - y₂) - (x₂ - y₂))
          = (x₂ - α (x₂ - y₂)) - (x₁ - α (x₁ - y₁)) + x₁ - y₂ := by abel
        _ = (x₁ - α (x₁ - y₁)) - (x₁ - α (x₁ - y₁)) + x₁ - y₂ := by rw [← he']
        _ = x₁ - y₂ := by abel
    rw [e]
    exact h12
  · have e : α (x₂ - y₂) - (α (x₁ - y₁) - (x₁ - y₁)) = x₂ - y₁ := by
      calc α (x₂ - y₂) - (α (x₁ - y₁) - (x₁ - y₁))
          = (x₁ - α (x₁ - y₁)) - (x₂ - α (x₂ - y₂)) + x₂ - y₁ := by abel
        _ = (x₂ - α (x₂ - y₂)) - (x₂ - α (x₂ - y₂)) + x₂ - y₁ := by rw [he']
        _ = x₂ - y₁ := by abel
    rw [e]
    exact h21

/-- The six colour inequalities on a 4-cycle `(L,x₁)(R,y₁)(L,x₂)(R,y₂)`. -/
theorem four_colours_ne {D : Finset G} {α : G → G} (hα : Set.InjOn α D)
    (hβ : Set.InjOn (fun d => α d - d) D)
    (hC : ¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ α d₁ - (α d₂ - d₂) ∈ D ∧ α d₂ - (α d₁ - d₁) ∈ D)
    {x₁ x₂ y₁ y₂ : G} (h11 : x₁ - y₁ ∈ D) (h21 : x₂ - y₁ ∈ D) (h22 : x₂ - y₂ ∈ D)
    (h12 : x₁ - y₂ ∈ D) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    kap α x₁ y₁ ≠ kap α x₂ y₁ ∧ kap α x₁ y₁ ≠ kap α x₂ y₂ ∧ kap α x₁ y₁ ≠ kap α x₁ y₂ ∧
      kap α x₂ y₁ ≠ kap α x₂ y₂ ∧ kap α x₂ y₁ ≠ kap α x₁ y₂ ∧ kap α x₂ y₂ ≠ kap α x₁ y₂ :=
  ⟨kap_ne_R hβ h11 h21 hx,
   fun he => hC (bad_of_kap_eq h11 h22 h12 h21 hx he),
   kap_ne_L hα h11 h12 hy,
   kap_ne_L hα h21 h22 hy,
   fun he => hC (bad_of_kap_eq h21 h12 h22 h11 (Ne.symm hx) he),
   kap_ne_R hβ h22 h12 (Ne.symm hx)⟩

theorem nodup4 {K : Type*} {a b c d : K} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) : [a, b, c, d].Nodup := by
  first
  | (simp [h1, h2, h3, h4, h5, h6]; done)
  | exact List.nodup_cons.2 ⟨by simp [h1, h2, h3], List.nodup_cons.2 ⟨by simp [h4, h5],
      List.nodup_cons.2 ⟨by simp [h6], List.nodup_singleton d⟩⟩⟩

/-! ### Properness -/

/-- The labelling is proper iff `α` and `β = α - id` are injective on `D`. -/
theorem isProper_iff (D : Finset G) (α : G → G) :
    (cycLabeling D α).IsProper ↔ Set.InjOn α D ∧ Set.InjOn (fun d => α d - d) D := by
  constructor
  · intro hP
    constructor
    · intro d₁ h₁ d₂ h₂ he
      by_contra hne
      have hv : (cycGraph D).Adj (Sum.inl 0) (Sum.inr (-d₁)) :=
        adj_inl_inr.2 (by rw [sub_neg_eq_add, zero_add]; exact Finset.mem_coe.1 h₁)
      have hw : (cycGraph D).Adj (Sum.inl 0) (Sum.inr (-d₂)) :=
        adj_inl_inr.2 (by rw [sub_neg_eq_add, zero_add]; exact Finset.mem_coe.1 h₂)
      apply hP hv hw (fun h => hne (neg_inj.1 (Sum.inr_injective h)))
      rw [get_cyc, get_cyc]
      show (0 : G) - α (0 - -d₁) = 0 - α (0 - -d₂)
      rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add, he]
    · intro d₁ h₁ d₂ h₂ he
      have he' : α d₁ - d₁ = α d₂ - d₂ := he
      by_contra hne
      have hv : (cycGraph D).Adj (Sum.inr 0) (Sum.inl d₁) :=
        adj_inr_inl.2 (by rw [sub_zero]; exact Finset.mem_coe.1 h₁)
      have hw : (cycGraph D).Adj (Sum.inr 0) (Sum.inl d₂) :=
        adj_inr_inl.2 (by rw [sub_zero]; exact Finset.mem_coe.1 h₂)
      apply hP hv hw (fun h => hne (Sum.inl_injective h))
      rw [get_cyc, get_cyc]
      show d₁ - α (d₁ - 0) = d₂ - α (d₂ - 0)
      rw [sub_zero, sub_zero]
      calc d₁ - α d₁ = -(α d₁ - d₁) := by abel
        _ = -(α d₂ - d₂) := by rw [he']
        _ = d₂ - α d₂ := by abel
  · rintro ⟨hα, hβ⟩ u v w huv huw hvw
    rw [get_cyc, get_cyc]
    rcases u with x | y
    · rcases v with x' | y'
      · exact (not_adj_inl_inl huv).elim
      · rcases w with x'' | y''
        · exact (not_adj_inl_inl huw).elim
        · exact kap_ne_L hα (adj_inl_inr.1 huv) (adj_inl_inr.1 huw)
            (fun h => hvw (congrArg Sum.inr h))
    · rcases v with x' | y'
      · rcases w with x'' | y''
        · exact kap_ne_R hβ (adj_inr_inl.1 huv) (adj_inr_inl.1 huw)
            (fun h => hvw (congrArg Sum.inl h))
        · exact (not_adj_inr_inr huw).elim
      · exact (not_adj_inr_inr huv).elim

/-! ### (T1) The criterion -/

/-- (T1) Difference convention: for a proper base (`α`, `β` injective
on `D`), the colouring is valid (every 4-cycle rainbow) iff there is no bad pair. -/
theorem valid_iff_criterion (D : Finset G) (α : G → G) (hα : Set.InjOn α D)
    (hβ : Set.InjOn (fun d => α d - d) D) :
    (cycLabeling D α).IsRainbowFor (cycleGraph 4) ↔
      ¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ α d₁ - (α d₂ - d₂) ∈ D ∧ α d₂ - (α d₁ - d₁) ∈ D := by
  rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff]
  constructor
  · rintro hR ⟨d₁, h₁, d₂, h₂, hne, hm₁, hm₂⟩
    have hx : α d₁ ≠ α d₂ := fun h => hne (hα (Finset.mem_coe.2 h₁) (Finset.mem_coe.2 h₂) h)
    have hy : α d₁ - d₁ ≠ α d₂ - d₂ :=
      fun h => hne (hβ (Finset.mem_coe.2 h₁) (Finset.mem_coe.2 h₂) h)
    have hab : (cycGraph D).Adj (Sum.inl (α d₁)) (Sum.inr (α d₁ - d₁)) :=
      adj_inl_inr.2 (by rw [sub_sub_cancel]; exact h₁)
    have hbc : (cycGraph D).Adj (Sum.inr (α d₁ - d₁)) (Sum.inl (α d₂)) := adj_inr_inl.2 hm₂
    have hcd : (cycGraph D).Adj (Sum.inl (α d₂)) (Sum.inr (α d₂ - d₂)) :=
      adj_inl_inr.2 (by rw [sub_sub_cancel]; exact h₂)
    have hda : (cycGraph D).Adj (Sum.inr (α d₂ - d₂)) (Sum.inl (α d₁)) := adj_inr_inl.2 hm₁
    have hN := hR _ _ _ _ hab hbc hcd hda (fun h => hx (Sum.inl_injective h))
      (fun h => hy (Sum.inr_injective h))
    rw [get_cyc, get_cyc, get_cyc, get_cyc] at hN
    have e1 : cycCol α (Sum.inl (α d₁)) (Sum.inr (α d₁ - d₁)) = 0 := by
      show α d₁ - α (α d₁ - (α d₁ - d₁)) = 0
      rw [sub_sub_cancel, sub_self]
    have e3 : cycCol α (Sum.inl (α d₂)) (Sum.inr (α d₂ - d₂)) = 0 := by
      show α d₂ - α (α d₂ - (α d₂ - d₂)) = 0
      rw [sub_sub_cancel, sub_self]
    rw [e1, e3] at hN
    exact (List.nodup_cons.1 hN).1 (by simp)
  · intro hC a b c d hab hbc hcd hda hac hbd
    rw [get_cyc, get_cyc, get_cyc, get_cyc]
    rcases a with x₁ | y₁
    · rcases b with x₂ | y₂
      · exact (not_adj_inl_inl hab).elim
      · rcases c with x₃ | y₃
        · rcases d with x₄ | y₄
          · exact (not_adj_inl_inl hcd).elim
          · have hx : x₁ ≠ x₃ := fun h => hac (congrArg Sum.inl h)
            have hy : y₂ ≠ y₄ := fun h => hbd (congrArg Sum.inr h)
            obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_colours_ne hα hβ hC (adj_inl_inr.1 hab)
              (adj_inr_inl.1 hbc) (adj_inl_inr.1 hcd) (adj_inr_inl.1 hda) hx hy
            show [kap α x₁ y₂, kap α x₃ y₂, kap α x₃ y₄, kap α x₁ y₄].Nodup
            exact nodup4 n1 n2 n3 n4 n5 n6
        · exact (not_adj_inr_inr hbc).elim
    · rcases b with x₂ | y₂
      · rcases c with x₃ | y₃
        · exact (not_adj_inl_inl hbc).elim
        · rcases d with x₄ | y₄
          · have hx : x₂ ≠ x₄ := fun h => hbd (congrArg Sum.inl h)
            have hy : y₁ ≠ y₃ := fun h => hac (congrArg Sum.inr h)
            obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_colours_ne hα hβ hC (adj_inr_inl.1 hab)
              (adj_inl_inr.1 hda) (adj_inr_inl.1 hcd) (adj_inl_inr.1 hbc) hx hy
            show [kap α x₂ y₁, kap α x₂ y₃, kap α x₄ y₃, kap α x₄ y₁].Nodup
            exact nodup4 n3 n2 n1 (Ne.symm n6) (Ne.symm n5) (Ne.symm n4)
          · exact (not_adj_inr_inr hcd).elim
      · exact (not_adj_inr_inr hab).elim

end Erdos810.F5
