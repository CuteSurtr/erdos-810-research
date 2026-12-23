import F4Core
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Factorization.Basic

/-! # (P4): every large finite group has a large commutative subgroup

`largeCommSubgroups : LargeCommSubgroups`. Route (Lemma B / (B3)): if every commutative subgroup of `Γ` has
order `< m`, then every prime divisor of `#Γ` is `< m` (Cauchy), every Sylow subgroup `P` has `#P ≤ m · m!`
(a maximal abelian normal subgroup `A` of a p-group is self-centralizing, and `P / C_P(A) ↪ Sym(A)`), hence
`#Γ = ∏_p #Syl_p ≤ (m · m!)^m`.
-/

set_option autoImplicit false

namespace Erdos810.F4

open Subgroup

/-- In a finite p-group, a nontrivial normal subgroup contains a nontrivial central element. -/
theorem exists_center_mem_of_normal {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] (hN : N ≠ ⊥) :
    ∃ b ∈ N, b ≠ 1 ∧ b ∈ center P := by
  have hdvd : p ∣ Nat.card N := by
    haveI : Nontrivial N := (nontrivial_iff_ne_bot N).mpr hN
    obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp inferInstance
    exact hn.symm ▸ dvd_pow_self _ (ne_of_gt hn0)
  have h1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N :=
    MulAction.mem_fixedPoints.mpr fun g => smul_one g
  obtain ⟨b, hb, hb1⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd h1
  refine ⟨b, b.2, fun h => hb1 (Subtype.ext h.symm), ?_⟩
  rw [mem_center_iff]
  intro x
  have h2 := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hb (ConjAct.toConjAct x))
  rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at h2
  calc x * (b : P) = x * b * x⁻¹ * x := by group
    _ = b * x := by rw [h2]

/-- A commutative normal subgroup of maximal order in a finite p-group is self-centralizing. -/
theorem centralizer_le_of_max {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (hQ : IsPGroup p Q) (A : Subgroup Q) [A.Normal] (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hmax : ∀ B : Subgroup Q, B.Normal → (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
      Nat.card B ≤ Nat.card A) :
    centralizer (A : Set Q) ≤ A := by
  intro x hx
  by_contra hxA
  haveI hNn : ((centralizer (A : Set Q)).map (QuotientGroup.mk' A)).Normal :=
    (inferInstance : (centralizer (A : Set Q)).Normal).map _ (QuotientGroup.mk'_surjective A)
  have hNbot : (centralizer (A : Set Q)).map (QuotientGroup.mk' A) ≠ ⊥ := by
    intro h
    apply hxA
    have hm : QuotientGroup.mk' A x ∈ (centralizer (A : Set Q)).map (QuotientGroup.mk' A) :=
      mem_map_of_mem _ hx
    rw [h, mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hm
    exact hm
  obtain ⟨b, hbN, hb1, hbZ⟩ := exists_center_mem_of_normal (hQ.to_quotient A) _ hNbot
  obtain ⟨y, hyC, rfl⟩ := mem_map.mp hbN
  have hyA : y ∉ A := fun h => hb1 (by rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact h)
  have hZn : (zpowers (QuotientGroup.mk' A y)).Normal :=
    ⟨fun n hn g => by
      have hnZ : n ∈ center (Q ⧸ A) := (zpowers_le.mpr hbZ) hn
      rw [mem_center_iff] at hnZ
      rw [hnZ g, mul_inv_cancel_right]
      exact hn⟩
  obtain ⟨B, hB⟩ : ∃ B : Subgroup Q, B = (zpowers (QuotientGroup.mk' A y)).comap (QuotientGroup.mk' A) :=
    ⟨_, rfl⟩
  have hBn : B.Normal := by rw [hB]; exact hZn.comap _
  have hAB : A ≤ B := fun a ha => by
    rw [hB, mem_comap, QuotientGroup.mk'_apply A a, (QuotientGroup.eq_one_iff a).mpr ha]
    exact one_mem _
  have hyB : y ∈ B := by rw [hB]; exact mem_comap.mpr (mem_zpowers _)
  have key : ∀ u ∈ B, ∃ i : ℤ, ∃ a ∈ A, u = y ^ i * a := by
    intro u hu
    rw [hB] at hu
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (mem_comap.mp hu)
    refine ⟨i, (y ^ i)⁻¹ * u, ?_, (mul_inv_cancel_left (y ^ i) u).symm⟩
    rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at hi
    exact QuotientGroup.eq.mp hi
  have hyc : ∀ (i : ℤ), ∀ a ∈ A, Commute (y ^ i) a := fun i a ha =>
    ((mem_centralizer_iff.mp (zpow_mem hyC i)) a ha).symm
  have hBc : ∀ u ∈ B, ∀ v ∈ B, u * v = v * u := by
    intro u hu v hv
    obtain ⟨i, a1, ha1, rfl⟩ := key u hu
    obtain ⟨j, a2, ha2, rfl⟩ := key v hv
    have c : Commute (y ^ i * a1) (y ^ j * a2) :=
      Commute.mul_left (Commute.mul_right (Commute.zpow_zpow_self y i j) (hyc i a2 ha2))
        (Commute.mul_right (hyc j a1 ha1).symm (hAc a1 ha1 a2 ha2))
    exact c.eq
  have hAB' : A = B := eq_of_le_of_card_ge hAB (hmax B hBn hBc)
  exact hyA (by rw [hAB']; exact hyB)

/-- A finite p-group `Q` has a commutative subgroup `A` with `#Q ≤ #A · (#A)!`. -/
theorem pgroup_exists_comm_card {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (hQ : IsPGroup p Q) :
    ∃ A : Subgroup Q, (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Nat.card Q ≤ Nat.card A * (Nat.card A).factorial := by
  classical
  haveI : Finite (Subgroup Q) :=
    Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
  obtain ⟨A, ⟨hAn, hAc⟩, hmax⟩ := Set.exists_max_image
    {B : Subgroup Q | B.Normal ∧ ∀ x ∈ B, ∀ y ∈ B, x * y = y * x} (fun B => Nat.card B)
    (Set.toFinite _) ⟨⊥, inferInstance, fun x hx y hy => by rw [mem_bot] at hx hy; rw [hx, hy]⟩
  haveI := hAn
  have hcen := centralizer_le_of_max hQ A hAc (fun B hB hBc => hmax B ⟨hB, hBc⟩)
  refine ⟨A, hAc, ?_⟩
  let ψ : Q →* Equiv.Perm A := MonoidHom.comp (MulAut.toPerm A) (MulAut.conjNormal (H := A))
  have hker : ψ.ker ≤ A := by
    intro g hg
    apply hcen
    rw [mem_centralizer_iff]
    intro a ha
    have h1 : ψ g = 1 := MonoidHom.mem_ker.mp hg
    have h2 : g * a * g⁻¹ = a := by
      have := congrArg Subtype.val (Equiv.congr_fun h1 ⟨a, ha⟩)
      exact this
    calc a * g = g * a * g⁻¹ * g := by rw [h2]
      _ = g * a := by group
  have h1 : Nat.card Q = Nat.card ψ.ker * Nat.card ψ.range := by
    rw [← index_ker, card_mul_index]
  have h2 : Nat.card ψ.ker ≤ Nat.card A := card_le_of_le hker
  have h3 : Nat.card ψ.range ≤ (Nat.card A).factorial := by
    rw [← Nat.card_perm]
    exact card_le_card_group (H := ψ.range)
  rw [h1]
  exact Nat.mul_le_mul h2 h3

/-- (P4) PROVED: every sufficiently large finite group has a commutative subgroup of order `≥ m`;
explicitly `N = (m · m!)^m + 1` works. -/
theorem largeCommSubgroups : LargeCommSubgroups := by
  intro m
  refine ⟨(m * m.factorial) ^ m + 1, ?_⟩
  intro Γ _ _ hΓ
  classical
  by_contra hno
  push_neg at hno
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _)
    (hno ⊥ (fun x hx y hy => by rw [mem_bot] at hx hy; rw [hx, hy]))
  have hn0 : Nat.card Γ ≠ 0 := Nat.card_pos.ne'
  have hprime : ∀ p ∈ (Nat.card Γ).primeFactors, p < m := by
    intro p hp
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Γ) p (Nat.dvd_of_mem_primeFactors hp)
    have h := hno (zpowers x) (fun a ha b hb => by
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
      exact (Commute.zpow_zpow_self x i j).eq)
    rwa [Nat.card_zpowers, hx] at h
  have hsyl : ∀ p ∈ (Nat.card Γ).primeFactors,
      p ^ (Nat.card Γ).factorization p ≤ m * m.factorial := by
    intro p hp
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    obtain ⟨P⟩ : Nonempty (Sylow p Γ) := inferInstance
    rw [← P.card_eq_multiplicity]
    obtain ⟨A, hAc, hA⟩ := pgroup_exists_comm_card P.isPGroup'
    have hAm := hno (A.map (P : Subgroup Γ).subtype) (by
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
      exact congrArg Subtype.val (hAc x' hx' y' hy'))
    rw [card_map_of_injective (P : Subgroup Γ).subtype_injective] at hAm
    calc Nat.card P ≤ Nat.card A * (Nat.card A).factorial := hA
      _ ≤ m * m.factorial := Nat.mul_le_mul hAm.le (Nat.factorial_le hAm.le)
  have hcardpf : (Nat.card Γ).primeFactors.card ≤ m := by
    calc (Nat.card Γ).primeFactors.card ≤ (Finset.range m).card :=
          Finset.card_le_card (fun p hp => Finset.mem_range.mpr (hprime p hp))
      _ = m := Finset.card_range m
  have hle : Nat.card Γ ≤ (m * m.factorial) ^ m := by
    calc Nat.card Γ = ∏ p ∈ (Nat.card Γ).primeFactors, p ^ (Nat.card Γ).factorization p :=
          Nat.prod_primeFactors_pow_factorization hn0
      _ ≤ (m * m.factorial) ^ (Nat.card Γ).primeFactors.card :=
          Finset.prod_le_pow_card _ _ _ hsyl
      _ ≤ (m * m.factorial) ^ m :=
          Nat.pow_le_pow_right (Nat.mul_pos hm (Nat.factorial_pos m)) hcardpf
  have hge : (m * m.factorial) ^ m + 1 ≤ Nat.card Γ := by
    rw [Nat.card_eq_fintype_card]; exact hΓ
  exact absurd (lt_of_lt_of_le (Nat.lt_succ_self _) hge) (not_lt.mpr hle)

end Erdos810.F4
