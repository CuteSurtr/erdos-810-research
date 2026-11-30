import AnchorCoordinates
import Mathlib.Combinatorics.Colex

namespace OctagonAnchor

private def indexVal : I ↪ Nat := ⟨Fin.val, Fin.val_injective⟩

private theorem mask_sum (s : Finset I) : mask s = ∑ i ∈ s.map indexVal, 2^i := by
  simp [mask,Finset.sum_map,indexVal]

private theorem finite_bits (s : Finset I) : (mask s).bitIndices.toFinset = s.map indexVal := by
  rw [mask_sum,Finset.toFinset_bitIndices_twoPowSum]

theorem bit_count (s : Finset I) : (mask s).bitIndices.length = s.card := by
  rw [← List.toFinset_card_of_nodup (Nat.bitIndices_sorted.nodup),finite_bits,Finset.card_map]

theorem mask_identifies : Function.Injective mask := by
  intro s t eq
  apply Finset.map_injective indexVal
  rw [← finite_bits,eq,finite_bits]

theorem mask_bounded (s : Finset I) : mask s < 131072 := by
  have full : mask (Finset.univ : Finset I) < 131072 := by native_decide
  apply lt_of_le_of_lt _ full
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by intros; positivity)

theorem select_bits {m : Nat} {s : Finset I} (sub : ∀ i ∈ m.bitIndices, i ∈ (mask s).bitIndices) :
    ∃ q ⊆ s, mask q = m := by
  let q := s.filter (fun i => i.val ∈ m.bitIndices)
  have exactImage : q.map indexVal = m.bitIndices.toFinset := by
    ext i
    constructor
    · intro inside
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp inside
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
    · intro inside
      have inList := List.mem_toFinset.mp inside
      have member := List.mem_toFinset.mpr (sub i inList)
      rw [finite_bits] at member
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp member
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,inList⟩,rfl⟩
  exact ⟨q,Finset.filter_subset _ _,by rw [mask_sum,exactImage,Finset.twoPowSum_toFinset_bitIndices]⟩

/-- Four base-32 digits store the mask of one counterexample. Zero identifies a positive candidate. -/
def rejection (table : ByteArray) (m : Nat) : Nat :=
  let digit := fun j => ((table[4*m+j]?).getD 65).toNat-65
  digit 0 + 32*(digit 1 + 32*(digit 2 + 32*digit 3))

def includes (table : ByteArray) (a : Nat) (tag : UInt8) (s : Finset I) : Prop :=
  ∀ q ∈ s.powersetCard a, (table[mask q]?).getD 48 = tag
instance (t) (a) (v) (s) : Decidable (includes t a v s) := by unfold includes; infer_instance

def rowOk (labels witness : ByteArray) (positive : Finset Nat) (k a : Nat) (tag : UInt8) (m : Nat) : Prop :=
  if m.bitIndices.length = k then
    let b := rejection witness m
    if b = 0 then m ∈ positive
    else b.bitIndices.length = a ∧ (∀ i ∈ b.bitIndices, i ∈ m.bitIndices) ∧ (labels[b]?).getD 48 ≠ tag
  else True
instance (l w) (p) (k a) (v) (m) : Decidable (rowOk l w p k a v m) := by unfold rowOk; infer_instance

def allRows (labels witness : ByteArray) (positive : Finset Nat) (k a : Nat) (tag : UInt8) : Bool :=
  (List.range 131072).all (fun m => decide (rowOk labels witness positive k a tag m))

def positives (labels : ByteArray) (small : Finset (Finset I)) (k a : Nat) (tag : UInt8) : Prop :=
  ∀ s ∈ small, s.card=k ∧ includes labels a tag s
instance (l) (d) (k a) (v) : Decidable (positives l d k a v) := by unfold positives; infer_instance

theorem exact_bit_family {small : Finset (Finset I)} {data : ByteArray} {k a : Nat} {tag : UInt8}
    (yes : positives smallTable small k a tag)
    (closed : allRows smallTable data (small.image mask) k a tag = true) :
    ((Finset.univ : Finset I).powersetCard k).filter (includes smallTable a tag) = small := by
  ext s
  constructor
  · intro inside
    obtain ⟨family,good⟩ := Finset.mem_filter.mp inside
    have sz := (Finset.mem_powersetCard.mp family).2
    have ok : rowOk _ _ _ _ _ _ (mask s) := of_decide_eq_true
      (List.all_eq_true.mp closed _ (List.mem_range.mpr (mask_bounded s)))
    simp only [rowOk, bit_count, sz, if_true] at ok
    split at ok
    · obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp ok
      exact mask_identifies eq ▸ hq
    · obtain ⟨q,sub,eq⟩ := select_bits ok.2.1
      have card : q.card=a := by rw [← bit_count,eq]; exact ok.1
      exact False.elim (ok.2.2 (eq ▸ good q (Finset.mem_powersetCard.mpr ⟨sub,card⟩)))
  · intro hs
    have v := yes s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,v.1⟩,v.2⟩

end OctagonAnchor

assert_no_sorry OctagonAnchor.exact_bit_family
#print axioms OctagonAnchor.exact_bit_family
