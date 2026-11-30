import AnchorBits

namespace OctagonAnchor

def positiveAt (labels : ByteArray) (k a : Nat) (tag : UInt8) (s : Finset I) : Prop :=
  s.card = k ∧ ((s.powersetCard a).filter (fun q => (labels[mask q]?).getD 48 = tag)).card =
    (s.powersetCard a).card

instance (labels k a tag s) : Decidable (positiveAt labels k a tag s) := by
  unfold positiveAt
  infer_instance

def checkPositives (labels : ByteArray) (rows : Finset (Finset I)) (k a : Nat) (tag : UInt8) : Bool :=
  decide ((rows.filter (positiveAt labels k a tag)).card = rows.card)

theorem positive_of_check {labels rows k a tag} (checked : checkPositives labels rows k a tag = true) :
    positives labels rows k a tag := by
  intro s hs
  have row : positiveAt labels k a tag s := Finset.card_filter_eq_iff.mp (of_decide_eq_true checked) s hs
  exact ⟨row.1, Finset.card_filter_eq_iff.mp row.2⟩

theorem checked_gons {small data k}
    (yes : checkPositives smallTable small k 4 51 = true)
    (cover : allRows smallTable data (small.image mask) k 4 51 = true) :
    gons k = small := by
  calc
    gons k = ((Finset.univ : Finset I).powersetCard k).filter (includes smallTable 4 51) := by
      apply Finset.filter_congr
      intro s _
      rfl
    _ = small := exact_bit_family (positive_of_check yes) cover

theorem checked_chains {u small data k}
    (yes : checkPositives smallTable small k 3 (if u then 49 else 50) = true)
    (cover : allRows smallTable data (small.image mask) k 3 (if u then 49 else 50) = true) :
    chains u k = small := by
  calc
    chains u k = ((Finset.univ : Finset I).powersetCard k).filter
        (includes smallTable 3 (if u then 49 else 50)) := by
      apply Finset.filter_congr
      intro s _
      rfl
    _ = small := exact_bit_family (positive_of_check yes) cover

end OctagonAnchor
