import DeletionSystems

namespace TripleSystems

open Std.Sat DeletionSystems

def front (n : Nat) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < 6)
def ground (n : Nat) : Finset (Fin n) := Finset.univ
def admissible (t : Finset (Fin n)) : Prop := 2 ≤ (front n ∩ t).card
instance (t : Finset (Fin n)) : Decidable (admissible t) := inferInstanceAs (Decidable (2 ≤ _))

def triples (n : Nat) := (subsets (ground n) 3).filter (fun t => decide (admissible t))
@[simp] theorem in_triples (t : Finset (Fin n)) :
    t ∈ triples n ↔ t.card = 3 ∧ admissible t := by simp [triples,ground]

def badKey (s : Finset (Fin n)) := 4*mask s
def takeKey (s : Finset (Fin n)) := 4*mask s+1
def nearKey (s : Finset (Fin n)) := 4*mask s+2

structure Model (n : Nat) where
  bad : Finset (Fin n) → Bool
  take : Finset (Fin n) → Bool
  near : Finset (Fin n) → Bool
  pairBad : ∀ A : Finset (Fin n), A.card = 2 →
    ∃ q ⊆ ground n \ A, q.card = 4 ∧ bad q = true
  coreBad : ∀ F ⊆ front n, F.card = 5 → ∃ q ⊆ F, q.card = 4 ∧ bad q = true
  cover : ∀ a, ∃ t : Finset (Fin n), t.card = 3 ∧ admissible t ∧ a ∈ t ∧ take t = true
  companion : ∀ F : Finset (Fin n), F.card = 5 → ∀ q ⊆ F, q.card = 4 → bad q = true →
    ∃ r ⊆ F, r.card = 4 ∧ r ≠ q ∧ bad r = true
  incompatible : ∀ t : Finset (Fin n), t.card = 3 → take t = true →
    ∀ q ⊆ ground n \ t, q.card = 4 → bad q = false
  link : ∀ t : Finset (Fin n), take t = true → ∀ e ⊆ t, e.card = 2 → near e = true
  degree : ∀ a ∈ front n, ∃ D : Finset (Fin n), D.card ≤ 6 ∧ ∀ x ≠ a, near {a,x} = true → x ∈ D
  partners : ∀ A ⊆ front n, A.card = 2 → ∃ D : Finset (Fin n), D.card ≤ 3 ∧
    ∀ x ∉ front n, take (insert x A) = true → x ∈ D

def valuation (m : Model n) (i : Nat) : Bool :=
  if i%4 = 0 then m.bad (decode n (i/4)) else if i%4 = 1 then m.take (decode n (i/4)) else m.near (decode n (i/4))

@[simp] theorem atBad (m : Model n) (s : Finset (Fin n)) :
    valuation m (badKey s) = m.bad s := by simp [valuation,badKey]
@[simp] theorem atTake (m : Model n) (s : Finset (Fin n)) :
    valuation m (takeKey s) = m.take s := by
  have mod : (4*mask s+1)%4 = 1 := by omega
  have div : (4*mask s+1)/4 = mask s := by omega
  simp [valuation,takeKey,mod,div]
@[simp] theorem atNear (m : Model n) (s : Finset (Fin n)) :
    valuation m (nearKey s) = m.near s := by
  have mod : (4*mask s+2)%4 = 2 := by omega
  have div : (4*mask s+2)/4 = mask s := by omega
  simp [valuation,nearKey,mod,div]

private theorem positive_of {a : Nat → Bool} {xs : List Nat} {v : Nat}
    (mem : v ∈ xs) (yes : a v = true) : (positive xs).eval a = true :=
  List.any_eq_true.mpr ⟨(v,true),List.mem_map.mpr ⟨v,mem,rfl⟩,by simp [yes]⟩

private theorem negative_of {a : Nat → Bool} {xs : List Nat} {v : Nat}
    (mem : v ∈ xs) (no : a v = false) : (negative xs).eval a = true :=
  List.any_eq_true.mpr ⟨(v,false),List.mem_map.mpr ⟨v,mem,rfl⟩,by simp [no]⟩

def requireBad (S : Finset (Fin n)) := positive ((subsets S 4).map badKey)
def coverRule (ts : List (Finset (Fin n))) (x : Fin n) :=
  positive ((ts.filter (fun t => decide (x ∈ t))).map takeKey)

def companionRules (F : Finset (Fin n)) : CNF Nat :=
  let children := subsets F 4
  children.map fun q => (badKey q,false) :: positive ((children.filter (· != q)).map badKey)

def tripleRules (t : Finset (Fin n)) : CNF Nat :=
  ((subsets (ground n \ t) 4).map fun q => [(takeKey t,false),(badKey q,false)]) ++
  ((subsets t 2).map fun e => [(takeKey t,false),(nearKey e,true)])

def degreeRules (a : Fin n) : CNF Nat :=
  (subsets ((ground n).erase a) 7).map fun S => negative ((members S).map fun x => nearKey {a,x})

def partnerRules (A : Finset (Fin n)) (fours : List (Finset (Fin n))) : CNF Nat :=
  fours.map fun S => negative ((members S).map fun x => takeKey (insert x A))

def required (n : Nat) : CNF Nat :=
  ((subsets (ground n) 2).map fun A => requireBad (ground n \ A)) ++
  ((subsets (front n) 5).map requireBad) ++
  (List.finRange n).map (coverRule (triples n))

def geometryRules (n : Nat) : CNF Nat :=
  (subsets (ground n) 5).flatMap companionRules ++ (triples n).flatMap tripleRules

def incidenceRules (n : Nat) : CNF Nat :=
  (members (front n)).flatMap degreeRules ++
  (subsets (front n) 2).flatMap (fun A => partnerRules A (subsets (ground n \ front n) 4))

def formula (n : Nat) := required n ++ geometryRules n ++ incidenceRules n

private theorem require_ok (m : Model n) {s : Finset (Fin n)}
    (h : ∃ q ⊆ s, q.card = 4 ∧ m.bad q = true) : (requireBad s).eval (valuation m) = true := by
  obtain ⟨q,sub,card,bad⟩ := h
  exact positive_of (List.mem_map.mpr ⟨q,mem_subsets.mpr ⟨sub,card⟩,rfl⟩) (by simpa using bad)

private theorem required_ok (m : Model n) (c : CNF.Clause Nat) (hc : c ∈ required n) : c.eval (valuation m) = true := by
  rcases List.mem_append.mp hc with initial | vertex
  · rcases List.mem_append.mp initial with pair | core
    · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp pair
      exact require_ok m (m.pairBad A (mem_subsets.mp ha).2)
    · obtain ⟨F,hF,rfl⟩ := List.mem_map.mp core
      exact require_ok m (m.coreBad F (mem_subsets.mp hF).1 (mem_subsets.mp hF).2)
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp vertex
    obtain ⟨t,card,adm,inside,yes⟩ := m.cover a
    exact positive_of (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨(in_triples t).mpr ⟨card,adm⟩,decide_eq_true inside⟩,rfl⟩)
      (by simpa using yes)

private theorem geometry_ok (m : Model n) (c : CNF.Clause Nat) (hc : c ∈ geometryRules n) : c.eval (valuation m) = true := by
  rcases List.mem_append.mp hc with fives | ts
  · obtain ⟨F,hF,cl⟩ := List.mem_flatMap.mp fives
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp cl
    cases h : m.bad q with
    | false => simp [h]
    | true =>
      obtain ⟨rq,sub,size,ne,yes⟩ := m.companion F (mem_subsets.mp hF).2 q (mem_subsets.mp hq).1 (mem_subsets.mp hq).2 h
      have witness : (positive (((subsets F 4).filter (· != q)).map badKey)).eval (valuation m) = true :=
        positive_of (List.mem_map.mpr ⟨rq,List.mem_filter.mpr ⟨mem_subsets.mpr ⟨sub,size⟩,by simpa using ne⟩,rfl⟩) (by simpa using yes)
      simp [witness]
  · obtain ⟨t,ht,cl⟩ := List.mem_flatMap.mp ts
    rcases List.mem_append.mp cl with inc | link
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inc
      cases yes : m.take t with
      | false => simp [yes]
      | true => simp [yes,m.incompatible t ((in_triples t).mp ht).1 yes q (mem_subsets.mp hq).1 (mem_subsets.mp hq).2]
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp link
      cases yes : m.take t with
      | false => simp [yes]
      | true => simp [yes,m.link t yes e (mem_subsets.mp he).1 (mem_subsets.mp he).2]

private theorem incidence_ok (m : Model n) (c : CNF.Clause Nat) (hc : c ∈ incidenceRules n) : c.eval (valuation m) = true := by
  rcases List.mem_append.mp hc with near | partners
  · obtain ⟨a,ha,cl⟩ := List.mem_flatMap.mp near
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp cl
    obtain ⟨D,d6,bound⟩ := m.degree a (mem_members.mp ha)
    obtain ⟨sub,size⟩ := mem_subsets.mp hS
    obtain ⟨x,hx,away⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < S.card by omega)
    have no : m.near {a,x} = false := by
      cases h : m.near {a,x} with
      | false => rfl
      | true => exact False.elim (away (bound x (Finset.mem_erase.mp (sub hx)).1 h))
    exact negative_of (List.mem_map.mpr ⟨x,mem_members.mpr hx,rfl⟩) (by simpa using no)
  · obtain ⟨A,hA,cl⟩ := List.mem_flatMap.mp partners
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp cl
    obtain ⟨D,d3,bound⟩ := m.partners A (mem_subsets.mp hA).1 (mem_subsets.mp hA).2
    obtain ⟨sub,size⟩ := mem_subsets.mp hS
    obtain ⟨x,hx,away⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < S.card by omega)
    have no : m.take (insert x A) = false := by
      cases h : m.take (insert x A) with
      | false => rfl
      | true => exact False.elim (away (bound x (Finset.mem_sdiff.mp (sub hx)).2 h))
    exact negative_of (List.mem_map.mpr ⟨x,mem_members.mpr hx,rfl⟩) (by simpa using no)

theorem satisfies (m : Model n) : (formula n).eval (valuation m) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  rcases List.mem_append.mp hc with front | back
  · rcases List.mem_append.mp front with h | h
    · exact required_ok m c h
    · exact geometry_ok m c h
  · exact incidence_ok m c back

theorem excludes (no : CNF.Unsat (formula n)) : ¬ Nonempty (Model n) := by
  rintro ⟨m⟩
  have h := no (valuation m)
  simp [satisfies m] at h

end TripleSystems

assert_no_sorry TripleSystems.satisfies
assert_no_sorry TripleSystems.excludes
#print axioms TripleSystems.satisfies
#print axioms TripleSystems.excludes
