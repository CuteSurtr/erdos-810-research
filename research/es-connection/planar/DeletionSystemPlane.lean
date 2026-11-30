import DeletionSystems
import SmallDeletionPlane
import TenPointPlane

namespace DeletionSystems

open ErdosSzekeres PolygonTransversals TenPointReduction TenPointPlane SmallDeletion Std.Sat

def P {n : Nat} (p : Fin n → Point) (s : Finset (Fin n)) : Prop := ConvexPosition (s.image p)

private theorem hereditary {p : Fin n → Point} {s t : Finset (Fin n)} (sub : s ⊆ t) (h : P p t) :
    P p s := ConvexPosition.mono h (Finset.image_subset_image sub)

theorem pull_four (p : Fin n → Point) (inj : Function.Injective p) :
    hasBadFour (P p) Finset.univ := by
  classical
  intro S _ lower nonconvex
  have card := Finset.card_image_of_injective S inj
  obtain ⟨Q,sub,q4,bad⟩ := plane_has_bad_four (S.image p) (S.image p) Finset.Subset.rfl
    (by omega) nonconvex
  obtain ⟨U,us,eq⟩ := Finset.subset_image_iff.mp sub
  refine ⟨U,us,?_,?_⟩
  · simpa only [← eq,Finset.card_image_of_injective _ inj] using q4
  · simpa only [P,eq] using bad

theorem pull_five (p : Fin n → Point) (inj : Function.Injective p)
    (gp : GeneralPosition (Finset.univ.image p)) : fiveCompanion (P p) Finset.univ := by
  classical
  intro F sub f5 Q qs q4 bad
  obtain ⟨R,rs,r4,ne,nonconvex⟩ := plane_five_companion gp
    (F.image p) (Finset.image_subset_image sub) (by simpa only [Finset.card_image_of_injective _ inj] using f5)
    (Q.image p) (Finset.image_subset_image qs) (by simpa only [Finset.card_image_of_injective _ inj] using q4) bad
  obtain ⟨U,us,eq⟩ := Finset.subset_image_iff.mp rs
  refine ⟨U,us,?_,?_,?_⟩
  · simpa only [← eq,Finset.card_image_of_injective _ inj] using r4
  · rintro rfl
    exact ne eq.symm
  · simpa only [P,eq] using nonconvex

private theorem erasedPair {n : Nat} (v w : Fin n) :
    (Finset.univ : Finset (Fin n)) \ {v,w} = withoutPair v w := by
  ext z
  simp [withoutPair,without]
  tauto

theorem no_single {p : Fin n → Point} (one : ∀ v, ¬ ConvexPosition ((without v).image p)) (large : 1 ≤ n) :
    ¬ Has (P p) (n-1) Finset.univ := by
  classical
  rintro ⟨Q,hq,card,good⟩
  have oneLeft : ((Finset.univ : Finset (Fin n)) \ Q).card = 1 := by
    rw [Finset.card_sdiff_of_subset hq,Finset.card_univ,Fintype.card_fin,card]
    omega
  obtain ⟨v,eq⟩ := Finset.card_eq_one.mp oneLeft
  have removed := Finset.sdiff_sdiff_eq_self hq
  rw [eq,Finset.sdiff_singleton_eq_erase] at removed
  exact one v (show P p (Finset.univ.erase v) from removed ▸ good)

def allPairs (p : Fin n → Point) := ∀ v, ∃ w ≠ v, ConvexPosition ((withoutPair v w).image p)

noncomputable def model {n : Nat} (large : 6 ≤ n) (p : Fin n → Point) (inj : Function.Injective p)
    (gp : GeneralPosition (Finset.univ.image p))
    (one : ∀ v, ¬ ConvexPosition ((without v).image p)) (two : allPairs p) : PairModel n := by
  classical
  let G : Finset (Fin n) := Finset.univ
  have card : G.card = n := by simp [G]
  have four := pull_four p inj
  have five := pull_five p inj gp
  have none : ¬ Has (P p) (G.card-1) G := by simpa only [card] using no_single one (by omega)
  refine ⟨fun q => decide (¬ P p q),fun t => decide (P p (G \ t)),?_,?_,?_,?_,?_⟩
  · intro v
    have size : (without v).card = n-1 := by simp [without]
    obtain ⟨q,sub,q4,bad⟩ := four (without v) (Finset.subset_univ _) (by omega) (one v)
    exact ⟨q,q4,fun hv => (Finset.mem_erase.mp (sub hv)).1 rfl,decide_eq_true bad⟩
  · intro v
    obtain ⟨w,ne,yes⟩ := two v
    exact ⟨{v,w},by simp [ne.symm],by simp,decide_eq_true (show P p (G \ {v,w}) by rw [erasedPair]; exact yes)⟩
  · intro v
    obtain ⟨D,_,bound,all⟩ := three_partners_per_vertex (P := P p) hereditary four five
      (by simpa using large) none (Finset.mem_univ v)
    refine ⟨D,bound,?_⟩
    intro w ne yes
    have cvx := of_decide_eq_true yes
    rw [show G \ {v,w} = withoutPair v w from erasedPair v w] at cvx
    exact all w ne cvx
  · intro F size q sub q4 bad
    obtain ⟨r,rs,r4,ne,fail⟩ := five F (Finset.subset_univ _) size q sub q4 (of_decide_eq_true bad)
    exact ⟨r,rs,r4,ne,decide_eq_true fail⟩
  · intro T _ yes Q _ sub
    exact decide_eq_false (not_not.mpr (hereditary sub (of_decide_eq_true yes)))

theorem covered_size {n : Nat} (large : 6 ≤ n) (p : Fin n → Point) (inj : Function.Injective p)
    (gp : GeneralPosition (Finset.univ.image p))
    (one : ∀ v, ¬ ConvexPosition ((without v).image p)) (two : allPairs p) : n ≤ 16 := by
  have card : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [← card]
  apply covered_by_pairs_card_le (P := P p) hereditary (pull_four p inj) (pull_five p inj gp) (by omega)
  · rw [card]
    exact no_single one (by omega)
  · intro v _
    obtain ⟨w,ne,good⟩ := two v
    exact ⟨w,Finset.mem_univ _,ne,good⟩

theorem indexed_of_refutation {n : Nat} (large : 6 ≤ n) (no : CNF.Unsat (formula n)) :
    IndexedDeletion n := by
  classical
  intro p hx gp one
  by_contra! two
  have inj : Function.Injective p := fun _ _ eq => hx.injective (congrArg (fun x : Point => x 0) eq)
  exact excludes_model no ⟨model large p inj gp one two⟩

theorem indexed_above_sixteen {n : Nat} (large : 17 ≤ n) : IndexedDeletion n := by
  classical
  intro p hx gp one
  by_contra! two
  have inj : Function.Injective p := fun _ _ eq => hx.injective (congrArg (fun x : Point => x 0) eq)
  have bound := covered_size (by omega) p inj gp one two
  omega

end DeletionSystems

assert_no_sorry DeletionSystems.pull_four
assert_no_sorry DeletionSystems.pull_five
assert_no_sorry DeletionSystems.no_single
assert_no_sorry DeletionSystems.model
assert_no_sorry DeletionSystems.covered_size
assert_no_sorry DeletionSystems.indexed_of_refutation
assert_no_sorry DeletionSystems.indexed_above_sixteen
#print axioms DeletionSystems.pull_four
#print axioms DeletionSystems.pull_five
#print axioms DeletionSystems.no_single
#print axioms DeletionSystems.model
#print axioms DeletionSystems.covered_size
#print axioms DeletionSystems.indexed_of_refutation
#print axioms DeletionSystems.indexed_above_sixteen

