import SixteenPointOptions
import HallKernel.Bits
import HallKernel.LratLoad

/-! # The sixteen-point option list, checked by the kernel

`SixteenPointOptions.checked_options` is proved there by native evaluation. Here the same
statement is proved by kernel evaluation of bit masks, and `row_count` is derived from it.
The definitions (`masks`, `edge`, `edges`, `fixed`, `allowed`, `row`, `target`, `chosen`)
and the theorem `cover` are those of `SixteenPointOptions`. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Sixteen

open TripleIncidence TripleCertificate SixteenSearch

/-- The masks of the four prescribed arms `{0, i+1, 9+i}`. -/
def arms : List Nat := [515, 1029, 2057, 4113]

/-- The masks of the unions of three arms. -/
def unions : List Nat := [3599, 5655, 6683, 7197]

/-- The conditions of `allowed`, on masks. -/
noncomputable def good (m : Nat) : Bool :=
  both (Nat.beq (pop 4 m) 3) (both (Nat.beq (Nat.mod m 2) 0)
    (both (Nat.ble 1 (pop 4 (Nat.land m 65024)))
      (both (allList (fun a => Nat.ble (pop 4 (Nat.land a m)) 1) arms)
        (allList (fun u => Nat.ble 8 (pop 4 (Nat.lor m u))) unions))))

theorem fixed_eq : fixed = (arms.map (points 16)).toFinset := by decide +kernel

private theorem arms_mem {x : Edge} : x ∈ fixed ↔ ∃ a ∈ arms, points 16 a = x := by
  rw [fixed_eq, List.mem_toFinset, List.mem_map]

private theorem arms_small : ∀ a ∈ arms, a < 2^16 := by decide

private theorem arms_union : ∀ a ∈ arms, ∀ b ∈ arms, ∀ c ∈ arms, a ≠ b → a ≠ c → b ≠ c →
    (a ||| (b ||| c)) ∈ unions := by decide

private theorem union_arms : ∀ u ∈ unions, ∃ a ∈ arms, ∃ b ∈ arms, ∃ c ∈ arms,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a ||| (b ||| c)) = u := by decide

private theorem triple_union (a b c : Nat) :
    ({points 16 a, points 16 b, points 16 c} : Finset Edge).biUnion id = points 16 (a ||| (b ||| c)) := by
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id, points_or]

theorem unions_of_fixed : ∀ s ∈ fixed.powersetCard 3, ∃ u ∈ unions, s.biUnion id = points 16 u := by
  intro s hs
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp card
  obtain ⟨a, ha, rfl⟩ := arms_mem.mp (sub (show x ∈ _ by simp))
  obtain ⟨b, hb, rfl⟩ := arms_mem.mp (sub (show y ∈ _ by simp))
  obtain ⟨c, hc, rfl⟩ := arms_mem.mp (sub (show z ∈ _ by simp))
  exact ⟨_, arms_union a ha b hb c hc (fun h => xy (h ▸ rfl)) (fun h => xz (h ▸ rfl))
    (fun h => yz (h ▸ rfl)), triple_union a b c⟩

theorem unions_from_fixed : ∀ u ∈ unions, ∃ s ∈ fixed.powersetCard 3, s.biUnion id = points 16 u := by
  intro u hu
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc, rfl⟩ := union_arms u hu
  have ne {p q : Nat} (hp : p ∈ arms) (hq : q ∈ arms) (h : p ≠ q) : points 16 p ≠ points 16 q :=
    fun e => h (points_injective (arms_small p hp) (arms_small q hq) e)
  refine ⟨{points 16 a, points 16 b, points 16 c}, ?_, triple_union a b c⟩
  rw [Finset.mem_powersetCard]
  refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, ne ha hb ab, ne ha hc ac, ne hb hc bc, rfl⟩⟩
  intro x hx
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact arms_mem.mpr ⟨a, ha, rfl⟩
  · exact arms_mem.mpr ⟨b, hb, rfl⟩
  · exact arms_mem.mpr ⟨c, hc, rfl⟩

private theorem high_points : points 16 65024 = Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val) := by
  decide +kernel

private theorem card_pop (m : Nat) : (points 16 m).card = pop 4 m := card_points_four 4 m

theorem good_iff (m : Nat) : good m = true ↔ points 16 m ∈ allowed := by
  have c1 : (Nat.beq (pop 4 m) 3 = true) ↔ (points 16 m).card = 3 := by
    rw [Nat.beq_eq, card_pop]
  have c2 : (Nat.beq (Nat.mod m 2) 0 = true) ↔ (0 : Fin 16) ∉ points 16 m := by
    rw [Nat.beq_eq, mem_points]
    change m % 2 = 0 ↔ ¬ m.testBit 0 = true
    rw [Nat.testBit_zero, decide_eq_true_eq]
    omega
  have c3 : (Nat.ble 1 (pop 4 (Nat.land m 65024)) = true) ↔
      0 < ((points 16 m).filter (fun x => 9 ≤ x.val)).card := by
    have : (points 16 m).filter (fun x => 9 ≤ x.val) = points 16 (Nat.land m 65024) := by
      rw [points_and, high_points]
      ext x
      simp
    rw [this, card_pop, Nat.ble_eq]
    exact Nat.succ_le_iff
  have c4 : (allList (fun a => Nat.ble (pop 4 (Nat.land a m)) 1) arms = true) ↔
      (fixed.filter (fun a ↦ 1 < (a ∩ points 16 m).card)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, allList_iff]
    constructor
    · intro h x hx
      rw [fixed_eq] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have := h a ha
      rw [Nat.ble_eq, ← card_pop, points_and] at this
      exact Nat.not_lt.mpr this
    · intro h a ha
      have mem : points 16 a ∈ fixed := by
        rw [fixed_eq]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have := h mem
      rw [Nat.ble_eq, ← card_pop, points_and]
      exact Nat.not_lt.mp this
  have c5 : (allList (fun u => Nat.ble 8 (pop 4 (Nat.lor m u))) unions = true) ↔
      ((fixed.powersetCard 3).filter (fun s ↦ ((insert (points 16 m) s).biUnion id).card < 8)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, allList_iff]
    constructor
    · intro h s hs
      obtain ⟨u, hu, eq⟩ := unions_of_fixed s hs
      have := h u hu
      rw [Nat.ble_eq, ← card_pop, points_lor] at this
      rw [Finset.biUnion_insert, eq]
      exact Nat.not_lt.mpr this
    · intro h u hu
      obtain ⟨s, hs, eq⟩ := unions_from_fixed u hu
      have := h hs
      rw [Finset.biUnion_insert, eq] at this
      rw [Nat.ble_eq, ← card_pop, points_lor]
      exact Nat.not_lt.mp this
  unfold good allowed
  rw [both_iff, both_iff, both_iff, both_iff, c1, c2, c3, c4, c5, Finset.mem_filter,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨Finset.subset_univ _, h1⟩, h2, h3, h4, h5⟩
  · rintro ⟨⟨_, h1⟩, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-- The listed masks, as a search tree. -/
noncomputable def optTab : Lrat.Tree := tree_of% masks

private theorem optTab_checked :
    allFrom (fun i => Bool.rec (Nat.beq (Lrat.Tree.get optTab i) (masks[i]?.getD 0)) true (Nat.ble 319 i)) 9 0
      = true := by decide +kernel

theorem optTab_eq {i : Nat} (hi : i < 319) : masks[i]?.getD 0 = optTab.get i := by
  have one := allFrom_below optTab_checked (i := i) (by omega)
  have below : Nat.ble 319 i = false := by
    cases t : Nat.ble 319 i with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true t) (by omega)
  simp only [below] at one
  exact (Nat.eq_of_beq_eq_true one).symm

/-- The option with the number `i`, through the search tree. -/
theorem edge_eq {i : Nat} (hi : i < 319) : edge i = points 16 (optTab.get i) := by
  unfold edge
  rw [optTab_eq hi]

/-- The listed masks, as a list. -/
def rows : List Nat := masks.toList

theorem edges_eq : edges = rows.map (points 16) := by
  unfold edges rows edge
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

private theorem rows_size : rows.length = 319 := by decide +kernel

private theorem rows_nodup : rows.Nodup := by decide +kernel

private theorem rows_good : allList (fun m => both (Nat.ble m 65535) (good m)) rows = true := by
  decide +kernel

private theorem rows_complete :
    allFrom (fun m => Bool.rec true (anyList (Nat.beq m) rows) (good m)) 16 0 = true := by
  decide +kernel

/-- The concrete list contains each permitted triple once. Same statement as
`SixteenSearch.checked_options`, without native evaluation. -/
theorem checked_options : edges.Nodup ∧ edges.toFinset = allowed := by
  have goodRows : ∀ m ∈ rows, m < 2^16 ∧ good m = true := by
    intro m hm
    have := both_iff.mp (allList_sound rows_good m hm)
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1), this.2⟩
  rw [edges_eq]
  refine ⟨List.Nodup.map_on ?_ rows_nodup, ?_⟩
  · intro a ha b hb h
    exact points_injective (goodRows a ha).1 (goodRows b hb).1 h
  · ext t
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact (good_iff m).mp (goodRows m hm).2
    · intro ht
      obtain ⟨m, small, rfl⟩ := exists_mask t
      have g := (good_iff m).mpr ht
      have h := allFrom_below rows_complete small
      simp only [g] at h
      obtain ⟨a, ha, eq⟩ := anyList_sound h
      exact ⟨m, Nat.eq_of_beq_eq_true eq ▸ ha, rfl⟩

/-- Each residual row has exactly its prescribed number of incidences. Same statement as
`SixteenSearch.row_count`. -/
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

end Erdos810.HallKernel.Sixteen

#print axioms Erdos810.HallKernel.Sixteen.checked_options
#print axioms Erdos810.HallKernel.Sixteen.row_count
