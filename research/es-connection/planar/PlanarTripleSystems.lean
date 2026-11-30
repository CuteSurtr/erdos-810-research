import TripleSystems
import PlanarOmissionBound
import Mathlib.Data.Fintype.EquivFin

namespace PlanarTripleSystems

open ErdosSzekeres PolygonTransversals TenPointReduction PlanarLocalDeletion DeletionSystems TripleSystems

/-- Label an arbitrary core first; no ordering of the coordinates is assumed. -/
theorem label_core {α : Type*} [DecidableEq α] {W C : Finset α} (sub : C ⊆ W) (six : C.card = 6) :
    ∃ p : Fin W.card → α, Function.Injective p ∧ (ground W.card).image p = W ∧ (front W.card).image p = C := by
  classical
  let X := W \ C
  have split : W.card = 6+X.card := by
    have h := Finset.card_sdiff_add_card_eq_card sub
    change (W \ C).card + C.card = W.card at h
    change W.card = 6+(W \ C).card
    omega
  let ic : Fin 6 ≃ {x // x ∈ C} := (Fintype.equivFinOfCardEq (by simpa using six)).symm
  let ix : Fin X.card ≃ {x // x ∈ X} := (Fintype.equivFinOfCardEq (by simp)).symm
  let p (i : Fin W.card) : α := if h : i.val < 6 then (ic ⟨i.val,h⟩).val
    else (ix ⟨i.val-6,by have hi := i.isLt; omega⟩).val
  have left (i : Fin W.card) (h : i.val < 6) : p i = (ic ⟨i.val,h⟩).val := dif_pos h
  have right (i : Fin W.card) (h : ¬ i.val < 6) : p i = (ix ⟨i.val-6,by have hi:=i.isLt; omega⟩).val := dif_neg h
  have inj : Function.Injective p := by
    intro i j eq
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · rw [left i hi,left j hj] at eq
      have t := ic.injective (Subtype.ext eq)
      exact Fin.ext (congrArg (fun z : Fin 6 => z.val) t)
    · rw [left i hi,right j hj] at eq
      exact False.elim ((Finset.mem_sdiff.mp (ix _).property).2 (eq ▸ (ic _).property))
    · rw [right i hi,left j hj] at eq
      exact False.elim ((Finset.mem_sdiff.mp (ix _).property).2 (eq.symm ▸ (ic _).property))
    · rw [right i hi,right j hj] at eq
      have t := ix.injective (Subtype.ext eq)
      have vals : i.val-6 = j.val-6 := congrArg Fin.val t
      exact Fin.ext (by omega)
  have imageCore : (front W.card).image p = C := by
    ext z
    constructor
    · rintro h
      obtain ⟨i,inside,rfl⟩ := Finset.mem_image.mp h
      rw [left i (Finset.mem_filter.mp inside).2]
      exact (ic _).property
    · intro hz
      let j := ic.symm ⟨z,hz⟩
      let i : Fin W.card := ⟨j.val,by have := j.isLt; omega⟩
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,?_⟩
      rw [left i j.isLt]
      exact congrArg Subtype.val (ic.apply_symm_apply ⟨z,hz⟩)
  refine ⟨p,inj,?_,imageCore⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    by_cases hi : i.val < 6
    · rw [left i hi]; exact sub (ic _).property
    · rw [right i hi]; exact (Finset.mem_sdiff.mp (ix _).property).1
  · intro hz
    by_cases h : z ∈ C
    · rw [← imageCore] at h
      exact Finset.image_subset_image (Finset.subset_univ _) h
    · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨hz,h⟩
      let j := ix.symm ⟨z,hzX⟩
      let i : Fin W.card := ⟨j.val+6,by have := j.isLt; omega⟩
      have notCore : ¬ i.val < 6 := by change ¬ j.val+6 < 6; omega
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      rw [right i notCore]
      have index : (⟨i.val-6,by have := i.isLt; omega⟩ : Fin X.card) = j := by
        apply Fin.ext
        change (j.val+6)-6 = j.val
        omega
      simpa only [index] using congrArg Subtype.val (ix.apply_symm_apply ⟨z,hzX⟩)

theorem has_image {p : Fin n → Point} (inj : Function.Injective p) {Q : Finset (Fin n)} {k : Nat} :
    Has (P p) k Q ↔ HasConvexNGon k (Q.image p) := by
  classical
  constructor
  · rintro ⟨A,sub,sz,yes⟩
    exact ⟨A.image p,Finset.image_subset_image sub,(Finset.card_image_of_injective _ inj).trans sz,yes⟩
  · rintro ⟨A,sub,sz,yes⟩
    obtain ⟨B,inc,eq⟩ := Finset.subset_image_iff.mp sub
    exact ⟨B,inc,by simpa only [← eq,Finset.card_image_of_injective _ inj] using sz,by simpa only [P,eq] using yes⟩

private theorem omission_image {p : Fin n → Point} (inj : Function.Injective p) {W T : Finset (Fin n)}
    (om : omission (P p) W T) : omission ConvexPosition (W.image p) (T.image p) :=
  ⟨Finset.image_subset_image om.1,(Finset.card_image_of_injective _ inj).trans om.2.1,
   by simpa only [P,Finset.image_sdiff _ _ inj] using om.2.2⟩

noncomputable def model {W C : Finset Point} (gp : GeneralPosition W) (large : 7 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-2) W) (minimal : ∀ v ∈ W, HasConvexNGon (W.card-3) (W.erase v))
    (core : ¬ HasConvexNGon 5 C) (six : C.card=6) (p : Fin W.card → Point) (inj : Function.Injective p)
    (full : (ground W.card).image p = W) (frontEq : (front W.card).image p = C) : Model W.card := by
  classical
  let G := ground W.card
  let K := front W.card
  let Q := P p
  have fG : G.image p = W := full
  have gs : G.card = W.card := by simp [G,ground]
  have ks : K.card = 6 := by rw [← Finset.card_image_of_injective K inj,frontEq,six]
  have kp : ¬ Has Q 5 K := fun yes => core (frontEq ▸ (has_image inj).mp yes)
  have np : ¬ Has Q (G.card-2) G := by
    rw [gs]
    intro yes
    have h := (has_image (p := p) (Q := G) (k := W.card-2) inj).mp yes
    exact none (by rwa [fG] at h)
  have hereditary {A B : Finset (Fin W.card)} (sub : A ⊆ B) (h : Q B) : Q A :=
    ConvexPosition.mono h (Finset.image_subset_image sub)
  have four := pull_four p inj
  have five := pull_five p inj (show GeneralPosition ((Finset.univ : Finset (Fin W.card)).image p) by rwa [← full] at gp)
  have minP (v) (vh : v ∈ G) : Has Q (G.card-3) (G.erase v) := by
    apply (has_image inj).mpr
    rw [Finset.image_erase inj,fG,gs]
    exact minimal (p v) (full ▸ Finset.mem_image_of_mem _ vh)
  have meet (T) (om : omission Q G T) : admissible T :=
    two_core_vertices hereditary (Finset.subset_univ _) ks kp om
  refine ⟨fun q => decide (¬ Q q),fun t => decide (omission Q G t),
    fun e => decide (∃ t, omission Q G t ∧ e ⊆ t),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A two
    have size : (G \ A).card = G.card-2 := by rw [Finset.card_sdiff_of_subset (show A ⊆ G from Finset.subset_univ _),two]
    have bad : ¬ Q (G \ A) := fun good => np ⟨_,Finset.sdiff_subset,size,good⟩
    obtain ⟨q,sub,q4,no⟩ := four (G \ A) Finset.sdiff_subset (by omega) bad
    exact ⟨q,sub,q4,decide_eq_true no⟩
  · intro F sub f5
    have bad : ¬ Q F := fun good => kp ⟨F,sub,f5,good⟩
    obtain ⟨q,qs,q4,no⟩ := four F (Finset.subset_univ _) (by omega) bad
    exact ⟨q,qs,q4,decide_eq_true no⟩
  · intro a
    obtain ⟨t,om,inside⟩ := omission_at_every_vertex (by omega : 3 ≤ G.card) minP a (Finset.mem_univ _)
    exact ⟨t,om.2.1,meet t om,inside,decide_eq_true om⟩
  · intro F f5 q qs q4 bad
    obtain ⟨s,sub,sz,ne,no⟩ := five F (Finset.subset_univ _) f5 q qs q4 (of_decide_eq_true bad)
    exact ⟨s,sub,sz,ne,decide_eq_true no⟩
  · intro t _ picked q sub _
    have om := of_decide_eq_true picked
    exact decide_eq_false (not_not.mpr (hereditary sub om.2.2))
  · intro t picked e sub _
    exact decide_eq_true ⟨t,of_decide_eq_true picked,sub⟩
  · intro a _
    have wa : p a ∈ W := full ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
    obtain ⟨N,inc,n6,all⟩ := six_neighbours gp large none wa
    have sub : N ⊆ (G.erase a).image p := by rwa [Finset.image_erase inj,fG]
    obtain ⟨D,_,img⟩ := Finset.subset_image_iff.mp sub
    refine ⟨D,by rw [← Finset.card_image_of_injective D inj,img,n6],?_⟩
    intro x ne yes
    obtain ⟨t,om,atxt⟩ := of_decide_eq_true yes
    have ac : a ∈ t := atxt (by simp)
    have xc : x ∈ t := atxt (by simp)
    have physical := omission_image inj om
    rw [fG] at physical
    have px : p x ∈ N := all _ physical (Finset.mem_image_of_mem _ ac)
      (Finset.mem_erase.mpr ⟨fun eq => ne (inj eq),Finset.mem_image_of_mem _ xc⟩)
    rw [← img] at px
    obtain ⟨z,zd,eq⟩ := Finset.mem_image.mp px
    exact inj eq ▸ zd
  · intro A sub a2
    obtain ⟨D,_,small,all⟩ := three_partners_per_pair hereditary four five (by omega : 7 ≤ G.card) np
      (sub.trans (Finset.subset_univ K)) a2
    refine ⟨D,small,?_⟩
    intro x outside yes
    have xa : x ∉ A := fun mem => outside (sub mem)
    have om := of_decide_eq_true yes
    exact all _ om (Finset.subset_insert _ _) (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,xa⟩)

theorem model_of_obstruction {W : Finset Point} (gp : GeneralPosition W) (large : 7 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-2) W) (minimal : ∀ v ∈ W, HasConvexNGon (W.card-3) (W.erase v)) :
    Nonempty (Model W.card) := by
  classical
  have noOne : ¬ HasConvexNGon (W.card-1) W := by
    rintro ⟨Q,qW,qSize,cvx⟩
    obtain ⟨A,aq,size⟩ := Finset.exists_subset_card_eq (show W.card-2 ≤ Q.card by omega)
    exact none ⟨A,aq.trans qW,size,cvx.mono aq⟩
  obtain ⟨C,sub,six,core⟩ := six_point_core gp (by omega) noOne
  obtain ⟨p,inj,full,frontEq⟩ := label_core sub six
  exact ⟨model gp large none minimal core six p inj full frontEq⟩

end PlanarTripleSystems

assert_no_sorry PlanarTripleSystems.label_core
assert_no_sorry PlanarTripleSystems.has_image
assert_no_sorry PlanarTripleSystems.model_of_obstruction
#print axioms PlanarTripleSystems.label_core
#print axioms PlanarTripleSystems.has_image
#print axioms PlanarTripleSystems.model_of_obstruction
