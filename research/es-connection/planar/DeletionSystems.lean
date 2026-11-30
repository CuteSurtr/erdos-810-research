import SmallDeletion
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Powerset

namespace DeletionSystems

open Std.Sat
abbrev Vert (n : Nat) := Fin n

def mask (s : Finset (Vert n)) : Nat := Finset.equivBitIndices.symm (s.image Fin.val)
def decode (n m : Nat) : Finset (Vert n) :=
  Finset.univ.filter fun i => decide (i.val ∈ Finset.equivBitIndices m)

@[simp] theorem back (s : Finset (Vert n)) : decode n (mask s) = s := by
  ext i
  simp [decode,mask]
  constructor
  · rintro ⟨j,hj,same⟩
    exact Fin.ext same ▸ hj
  · exact fun hi => ⟨i,hi,rfl⟩

/-- All k-subsets of a specified finite set, with reproducible numeric ordering. -/
def subsets (s : Finset (Vert n)) (k : Nat) : List (Finset (Vert n)) :=
  ((((s.powersetCard k).image mask).sort (· ≤ ·))).map (decode n)

@[simp] theorem mem_subsets {s q : Finset (Vert n)} {k : Nat} :
    q ∈ subsets s k ↔ q ⊆ s ∧ q.card = k := by
  simp only [subsets,List.mem_map,Finset.mem_sort,Finset.mem_image,Finset.mem_powersetCard]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    simpa using hu
  · intro h
    exact ⟨mask q,⟨q,h,rfl⟩,back q⟩

def members (s : Finset (Vert n)) := (List.finRange n).filter (fun i => decide (i ∈ s))
@[simp] theorem mem_members {i : Vert n} {s : Finset (Vert n)} : i ∈ members s ↔ i ∈ s := by
  simp [members,List.mem_finRange]

def badId (q : Finset (Vert n)) := 2*mask q
def pairId (q : Finset (Vert n)) := 2*mask q+1
def positive (xs : List Nat) : CNF.Clause Nat := xs.map (·,true)
def negative (xs : List Nat) : CNF.Clause Nat := xs.map (·,false)

structure PairModel (n : Nat) where
  bad : Finset (Vert n) → Bool
  pair : Finset (Vert n) → Bool
  single : ∀ v, ∃ q : Finset (Vert n), q.card = 4 ∧ v ∉ q ∧ bad q = true
  cover : ∀ v, ∃ t : Finset (Vert n), t.card = 2 ∧ v ∈ t ∧ pair t = true
  degree : ∀ v, ∃ D : Finset (Vert n), D.card ≤ 3 ∧ ∀ w ≠ v, pair {v,w} = true → w ∈ D
  five : ∀ F : Finset (Vert n), F.card = 5 → ∀ q ⊆ F, q.card = 4 → bad q = true →
    ∃ r ⊆ F, r.card = 4 ∧ r ≠ q ∧ bad r = true
  incompatible : ∀ t : Finset (Vert n), t.card = 2 → pair t = true →
    ∀ q : Finset (Vert n), q.card = 4 → q ⊆ Finset.univ \ t → bad q = false

def assignment (M : PairModel n) (i : Nat) : Bool :=
  if i%2 = 0 then M.bad (decode n (i/2)) else M.pair (decode n (i/2))

@[simp] theorem bad_value (M : PairModel n) (q : Finset (Vert n)) :
    assignment M (badId q) = M.bad q := by simp [assignment,badId]
@[simp] theorem pair_value (M : PairModel n) (q : Finset (Vert n)) :
    assignment M (pairId q) = M.pair q := by
  have half : (2*mask q+1)/2 = mask q := by omega
  have odd : (2*mask q+1)%2 = 1 := by omega
  simp [assignment,pairId,half,odd]

private theorem positive_ok {xs : List Nat} {a : Nat → Bool} (h : ∃ i ∈ xs, a i = true) :
    (positive xs).eval a = true := by
  obtain ⟨i,hi,yes⟩ := h
  exact List.any_eq_true.mpr ⟨(i,true),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [yes]⟩

private theorem negative_ok {xs : List Nat} {a : Nat → Bool} (h : ∃ i ∈ xs, a i = false) :
    (negative xs).eval a = true := by
  obtain ⟨i,hi,yes⟩ := h
  exact List.any_eq_true.mpr ⟨(i,false),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [yes]⟩

def vertexRules (v : Vert n) : CNF Nat :=
  let others := Finset.univ.erase v
  positive ((subsets others 4).map badId) ::
    positive (((subsets (Finset.univ : Finset (Vert n)) 2).filter fun t => decide (v ∈ t)).map pairId) ::
    ((subsets others 4).map fun B => negative ((members B).map fun w => pairId {v,w}))

def pairRules (t : Finset (Vert n)) : CNF Nat :=
  (subsets (Finset.univ \ t) 4).map fun q => [(pairId t,false),(badId q,false)]

def fiveRules (F : Finset (Vert n)) : CNF Nat :=
  let children := subsets F 4
  children.map fun q => (badId q,false) :: positive ((children.filter (· != q)).map badId)

def formula (n : Nat) : CNF Nat :=
  (List.finRange n).flatMap vertexRules ++
  (subsets (Finset.univ : Finset (Vert n)) 2).flatMap pairRules ++
  (subsets (Finset.univ : Finset (Vert n)) 5).flatMap fiveRules

theorem model_satisfies (M : PairModel n) : (formula n).eval (assignment M) = true := by
  apply List.all_eq_true.mpr
  intro cl hc
  rcases List.mem_append.mp hc with front | last
  · rcases List.mem_append.mp front with vertex | pairs
    · obtain ⟨v,_,vm⟩ := List.mem_flatMap.mp vertex
      rcases List.mem_cons.mp vm with rfl | rest
      · obtain ⟨q,card,away,yes⟩ := M.single v
        apply positive_ok
        refine ⟨badId q,List.mem_map.mpr ⟨q,mem_subsets.mpr ⟨?_,card⟩,rfl⟩,by simpa using yes⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun eq => away (eq ▸ hx),Finset.mem_univ _⟩
      · rcases List.mem_cons.mp rest with rfl | deg
        · obtain ⟨t,card,has,yes⟩ := M.cover v
          apply positive_ok
          exact ⟨pairId t,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨mem_subsets.mpr ⟨Finset.subset_univ _,card⟩,
            decide_eq_true has⟩,rfl⟩,by simpa using yes⟩
        · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp deg
          obtain ⟨sub,b4⟩ := mem_subsets.mp hB
          obtain ⟨D,d3,all⟩ := M.degree v
          obtain ⟨w,wb,wd⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < B.card by omega)
          have off : M.pair {v,w} = false := by
            cases h : M.pair {v,w} with
            | false => rfl
            | true => exact False.elim (wd (all w (Finset.mem_erase.mp (sub wb)).1 h))
          exact negative_ok ⟨pairId {v,w},List.mem_map.mpr ⟨w,mem_members.mpr wb,rfl⟩,by simpa using off⟩
    · obtain ⟨t,ht,pt⟩ := List.mem_flatMap.mp pairs
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp pt
      obtain ⟨sub,card⟩ := mem_subsets.mp hq
      cases h : M.pair t with
      | false => simp [h]
      | true => simp [h,M.incompatible t (mem_subsets.mp ht).2 h q card sub]
  · obtain ⟨F,hF,hc⟩ := List.mem_flatMap.mp last
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    cases val : M.bad q with
    | false => simp [val]
    | true =>
      obtain ⟨sub,card⟩ := mem_subsets.mp hq
      obtain ⟨r,rs,rc,ne,ok⟩ := M.five F (mem_subsets.mp hF).2 q sub card val
      have yes : (positive (((subsets F 4).filter (· != q)).map badId)).eval (assignment M) = true := by
        apply positive_ok
        exact ⟨badId r,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem_subsets.mpr ⟨rs,rc⟩,by simpa using ne⟩,rfl⟩,by simpa using ok⟩
      simp [val,yes]

theorem excludes_model (no : CNF.Unsat (formula n)) : ¬ Nonempty (PairModel n) := by
  rintro ⟨M⟩
  have h := no (assignment M)
  simp [model_satisfies M] at h

end DeletionSystems

assert_no_sorry DeletionSystems.model_satisfies
assert_no_sorry DeletionSystems.excludes_model
#print axioms DeletionSystems.model_satisfies
#print axioms DeletionSystems.excludes_model

