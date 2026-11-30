import SixteenPointNormalization

/-! # The possible triples outside the four prescribed arms in standard position -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Erdos810.SixteenSearch

open TripleIncidence TripleCertificate

abbrev Point := Fin 16
abbrev Edge := Finset Point
abbrev Family := Finset Edge

def fixed : Family := Finset.univ.image (fun i : Fin 4 ↦ ({0,⟨i+1,by omega⟩,⟨9+i,by omega⟩} : Edge))

def allowed : Family := ((Finset.univ : Edge).powersetCard 3).filter (fun t ↦
  0 ∉ t ∧ 0 < (t.filter (fun x ↦ 9 ≤ x.val)).card ∧
  (fixed.filter (fun a ↦ 1 < (a ∩ t).card)).card = 0 ∧
  ((fixed.powersetCard 3).filter (fun s ↦ ((insert t s).biUnion id).card < 8)).card = 0)

/-- One row for each possible triple, in lexicographic order of its three points. -/
def masks : Array Nat := #[
  8198, 16390, 32774, 8202, 16394, 32778, 8210, 16402, 32786, 1058, 2082, 4130, 8226, 16418,
  32802, 1090, 2114, 4162, 8258, 16450, 32834, 1154, 2178, 4226, 8322, 16514, 32898, 1282,
  2306, 4354, 8450, 16642, 33026, 9218, 17410, 33794, 10242, 18434, 34818, 12290, 20482, 36866,
  24578, 40962, 49154, 8204, 16396, 32780, 8212, 16404, 32788, 548, 2084, 4132, 8228, 16420,
  32804, 580, 2116, 4164, 8260, 16452, 32836, 644, 2180, 4228, 8324, 16516, 32900, 772,
  2308, 4356, 8452, 16644, 33028, 8708, 16900, 33284, 10244, 18436, 34820, 12292, 20484, 36868,
  24580, 40964, 49156, 8216, 16408, 32792, 552, 1064, 4136, 8232, 16424, 32808, 584, 1096,
  4168, 8264, 16456, 32840, 648, 1160, 4232, 8328, 16520, 32904, 776, 1288, 4360, 8456,
  16648, 33032, 8712, 16904, 33288, 9224, 17416, 33800, 12296, 20488, 36872, 24584, 40968, 49160,
  560, 1072, 2096, 8240, 16432, 32816, 592, 1104, 2128, 8272, 16464, 32848, 656, 1168,
  2192, 8336, 16528, 32912, 784, 1296, 2320, 8464, 16656, 33040, 8720, 16912, 33296, 9232,
  17424, 33808, 10256, 18448, 34832, 24592, 40976, 49168, 608, 1120, 2144, 4192, 8288, 16480,
  32864, 672, 1184, 2208, 4256, 8352, 16544, 32928, 800, 1312, 2336, 4384, 8480, 16672,
  33056, 1568, 2592, 4640, 8736, 16928, 33312, 3104, 5152, 9248, 17440, 33824, 6176, 10272,
  18464, 34848, 12320, 20512, 36896, 24608, 40992, 49184, 704, 1216, 2240, 4288, 8384, 16576,
  32960, 832, 1344, 2368, 4416, 8512, 16704, 33088, 1600, 2624, 4672, 8768, 16960, 33344,
  3136, 5184, 9280, 17472, 33856, 6208, 10304, 18496, 34880, 12352, 20544, 36928, 24640, 41024,
  49216, 896, 1408, 2432, 4480, 8576, 16768, 33152, 1664, 2688, 4736, 8832, 17024, 33408,
  3200, 5248, 9344, 17536, 33920, 6272, 10368, 18560, 34944, 12416, 20608, 36992, 24704, 41088,
  49280, 1792, 2816, 4864, 8960, 17152, 33536, 3328, 5376, 9472, 17664, 34048, 6400, 10496,
  18688, 35072, 12544, 20736, 37120, 24832, 41216, 49408, 9728, 17920, 34304, 10752, 18944, 35328,
  12800, 20992, 37376, 25088, 41472, 49664, 11264, 19456, 35840, 13312, 21504, 37888, 25600, 41984,
  50176, 14336, 22528, 38912, 26624, 43008, 51200, 28672, 45056, 53248, 57344]

def edge (i : Nat) : Edge := points 16 (masks[i]?.getD 0)

def edges : List Edge := (List.range masks.size).map edge

/-- Four edges in a free family use at least eight points. -/
theorem eight_points {G A : Family} (free : SevenFourFree G) (sub : A ⊆ G) (four : A.card = 4) :
    8 ≤ (A.biUnion id).card := by
  by_contra! small
  have inside : A ⊆ G.filter (· ⊆ A.biUnion id) := fun _ ht ↦ Finset.mem_filter.mpr
    ⟨sub ht,fun _ hx ↦ Finset.mem_biUnion.mpr ⟨_,ht,hx⟩⟩
  have a := Finset.card_le_card inside
  have b := free.card_filter_lt_four (by decide) (A.biUnion id) (by omega)
  exact (Nat.not_lt.mpr four.ge) (a.trans_lt b)

/-- The concrete list contains each permitted triple once. -/
theorem checked_options : edges.Nodup ∧ edges.toFinset = allowed := by native_decide

/-- The prescribed arms and the remaining rows partition every normalized family. -/
theorem cover {G : Family} (normal : SixteenNormal G) : fixed ⊆ G ∧ (∀ t ∈ G, t ∉ fixed → t ∈ allowed) := by
  classical
  have base : fixed ⊆ G := by
    rintro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact normal.arms i
  refine ⟨base,?_⟩
  intro t ht out
  have disj := (degree_sequence_16_19 normal.free normal.uniform normal.size).1
  have zero : 0 ∉ t := by
    have inc : fixed ⊆ G.filter (fun a ↦ (0:Point) ∈ a) := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨base ha,?_⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      simp
    have ceil : (G.filter (fun a ↦ (0:Point) ∈ a)).card = 4 := by
      simpa only [Fin.val_zero,show 0<9 by decide,ite_true] using normal.degrees 0
    have equal := Finset.eq_of_subset_of_card_le inc (by rw [ceil]; decide)
    exact fun h ↦ out (equal ▸ Finset.mem_filter.mpr ⟨ht,h⟩)
  have low : ∃ x ∈ t, 9 ≤ x.val := by
    by_contra! none
    have hsum := degree_sum_on_triple (by decide : 12 ≤ 16) normal.uniform normal.free ht
    have val (x) (hx : x ∈ t) : degree G x = 4 := by simpa [none x hx] using normal.degrees x
    rw [Finset.sum_const_nat val,normal.uniform t ht] at hsum
    omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,normal.uniform t ht⟩,zero,
    Finset.card_pos.mpr (Finset.filter_nonempty_iff.mpr low),?_,?_⟩
  · apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro a ha
    exact Nat.not_lt.mpr (disj a (base ha) t ht (fun eq ↦ out (eq ▸ ha)))
  · apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro s hs
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hs
    exact Nat.not_lt.mpr (eight_points normal.free (Finset.insert_subset ht (sub.trans base))
      (by rw [Finset.card_insert_of_notMem (fun h ↦ out (sub h)),sz]))

def chosen (G : Family) (i : Nat) : Bool := decide (edge i ∈ G)

def row (v : Nat) := (List.range masks.size).filter (fun i ↦ (masks[i]?.getD 0).testBit v)

def target (v : Nat) := (if v < 9 then 4 else 3) - (fixed.filter (fun t ↦ (⟨v%16,Nat.mod_lt _ (by decide)⟩ : Point) ∈ t)).card

/-- Each residual row has exactly its prescribed number of incidences. -/
theorem row_count {G : Family} (normal : SixteenNormal G) (v : Point) :
    ((row v).filter (chosen G)).length = target v := by
  classical
  obtain ⟨base,coverG⟩ := cover normal
  have nd : (((row v).filter (chosen G)).map edge).Nodup := by
    have takeRow : (row v).Sublist (List.range masks.size) := List.filter_sublist
    have takeChosen : ((row v).filter (chosen G)).Sublist (row v) := List.filter_sublist
    exact List.Nodup.sublist ((takeChosen.trans takeRow).map edge) checked_options.1
  have valid (i : Nat) : v ∈ edge i ↔ (masks[i]?.getD 0).testBit v.val = true := by simp [edge,points]
  have eq : ((((row v).filter (chosen G)).map edge).toFinset) = (G \ fixed).filter (fun t ↦ v ∈ t) := by
    ext t
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,chosen,decide_eq_true_eq,row,List.mem_range,
      Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨i,⟨⟨bound,bit⟩,mem⟩,rfl⟩
      have inside : edge i ∈ allowed := by
        rw [← checked_options.2]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩)
      have zero := (Finset.mem_filter.mp inside).2.1
      have out : edge i ∉ fixed := by
        intro bad
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp bad
        exact zero (eq ▸ Finset.mem_insert_self ..)
      exact ⟨⟨mem,out⟩,(valid i).2 bit⟩
    · rintro ⟨⟨mem,out⟩,hit⟩
      have inside := coverG t mem out
      rw [← checked_options.2] at inside
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
      exact ⟨i,⟨⟨List.mem_range.mp hi,(valid i).1 hit⟩,mem⟩,rfl⟩
  have heq := congrArg Finset.card eq
  have part : (G \ fixed).filter (fun t ↦ v ∈ t) = (G.filter (fun t ↦ v ∈ t)) \ fixed.filter (fun t ↦ v ∈ t) := by
    ext t
    by_cases h : v ∈ t <;> simp [h]
  rw [List.toFinset_card_of_nodup nd,List.length_map,part] at heq
  have incl := Finset.filter_subset_filter (fun t ↦ v ∈ t) base
  rw [Finset.card_sdiff_of_subset incl] at heq
  have d := normal.degrees v
  change (G.filter (fun t ↦ v ∈ t)).card = _ at d
  simpa only [target,Nat.mod_eq_of_lt v.isLt,d] using heq

end Erdos810.SixteenSearch

#assert_no_sorry Erdos810.SixteenSearch.cover Erdos810.SixteenSearch.row_count
