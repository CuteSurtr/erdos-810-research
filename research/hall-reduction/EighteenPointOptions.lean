import EighteenPointLabels
import SixteenPointCertificate

/-! # Geometric meaning of the 222 possible exterior triples -/

set_option autoImplicit false
set_option maxRecDepth 65536
namespace Erdos810.EighteenSearch
open TripleIncidence TripleCertificate

abbrev Point := Fin 18
abbrev Edge := Finset Point
abbrev Family := Finset Edge

def baseEdge (i : ℕ) : Edge :=
  if i=0 then highRoot else
  let j : Fin 5 := ⟨((i-1)/2)%5,Nat.mod_lt _ (by decide)⟩
  if (i-1)%2=0 then firstArm j else secondArm j

def fixed : Family := ((List.range 11).map baseEdge).toFinset

theorem base_mem {G : Family} (norm : EighteenNormal G) (i : ℕ) : baseEdge i ∈ G := by
  unfold baseEdge
  split
  · exact norm.root
  · dsimp only; split
    · exact norm.first _
    · exact norm.second _

theorem fixed_subset {G : Family} (norm : EighteenNormal G) : fixed ⊆ G := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact base_mem norm i

def masks : Array Nat := (((include_str "eighteen/options.txt").trim.splitOn " ").filterMap String.toNat?).toArray
def edge (i : Nat) : Edge := points 18 (masks[i]?.getD 0)
def familyOf (ids : List Nat) : Family := (ids.map edge).toFinset
def choices : Family := familyOf (List.range masks.size)

def compatible : Family := (Finset.univ.powersetCard 3).filter (fun t ↦
  (fixed.filter (fun a ↦ 1 < (a ∩ t).card)).card=0 ∧
  ((fixed.powersetCard 3).filter (fun s ↦ ((insert t s).biUnion id).card<8)).card=0)

/-- Native computation verifies the list against the geometric restrictions on every triple. -/
theorem checked_options : compatible ⊆ choices := by native_decide

theorem eight_points {G A : Family} (free : SevenFourFree G) (sub : A ⊆ G) (four : A.card=4) :
    8 ≤ (A.biUnion id).card := by
  by_contra! small
  have inside : A ⊆ G.filter (· ⊆ A.biUnion id) := fun _ ht ↦ Finset.mem_filter.mpr
    ⟨sub ht,fun _ hx ↦ Finset.mem_biUnion.mpr ⟨_,ht,hx⟩⟩
  have a := Finset.card_le_card inside
  have b := free.card_filter_lt_four (by decide) (A.biUnion id) (by omega)
  exact (Nat.not_lt.mpr four.ge) (a.trans_lt b)

/-- The eleven prescribed members and the recorded options cover the entire family. -/
theorem covered {G : Family} (norm : EighteenNormal G) : G ⊆ fixed ∪ choices := by
  intro t ht
  by_cases old : t ∈ fixed
  · exact Finset.mem_union_left _ old
  apply Finset.mem_union_right
  apply checked_options
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,norm.uniform t ht⟩,?_,?_⟩
  · apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro a ha
    have lin := (degree_sequence_18_25 norm.free norm.uniform norm.size).1 a (fixed_subset norm ha)
    exact Nat.not_lt.mpr (lin t ht (fun eq ↦ old (eq ▸ ha)))
  · apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro s hs
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hs
    exact Nat.not_lt.mpr (eight_points norm.free (Finset.insert_subset ht (sub.trans (fixed_subset norm)))
      (by rw [Finset.card_insert_of_notMem (fun h ↦ old (sub h)),sz]))

end Erdos810.EighteenSearch

#assert_no_sorry Erdos810.EighteenSearch.checked_options Erdos810.EighteenSearch.covered
