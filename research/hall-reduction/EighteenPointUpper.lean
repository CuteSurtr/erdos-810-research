import EighteenPointOptions
import EighteenPointCertificate

/-! # The eighteen-point upper bound from a checked geometric encoding -/

set_option autoImplicit false
set_option maxRecDepth 65536
namespace Erdos810.EighteenSearch
open TripleIncidence Std.Sat

inductive Rule
  | incident (vertex : Nat) (ids : List Nat)
  | conflict (prescribed ids : List Nat)
  deriving Inhabited

def Rule.clause : Rule → CNF.Clause Nat
  | .incident _ ids => ids.map (·,true)
  | .conflict _ ids => ids.map (·,false)

def vertex (v : Nat) : Point := ⟨v%18,Nat.mod_lt _ (by decide)⟩

def allowedWithout (ids : List Nat) : Family := fixed ∪ (choices \ familyOf ids)

def conflictSet (base ids : List Nat) : Family := (base.map baseEdge).toFinset ∪ familyOf ids

def clash (F : Family) : Prop :=
  (∃ t ∈ F, ∃ u ∈ F, u≠t ∧ 1<(t∩u).card) ∨ (F.card=4 ∧ (F.biUnion id).card≤7)

instance (F : Family) : Decidable (clash F) := by unfold clash; infer_instance

def Rule.valid : Rule → Bool
  | .incident v ids => decide (((allowedWithout ids).filter (fun t ↦ vertex v∈t)).card < 4)
  | .conflict base ids => decide (clash (conflictSet base ids))

def selected (G : Family) (i : Nat) : Bool := decide (edge i∈G)

private theorem member_of_familyOf {ids : List Nat} {t : Edge} (mem : t∈familyOf ids) :
    ∃ i∈ids, edge i=t := List.mem_map.mp (List.mem_toFinset.mp mem)

private theorem incident_sound {G : Family} (norm : EighteenNormal G) (v : Nat) (ids : List Nat)
    (small : ((allowedWithout ids).filter (fun t ↦ vertex v∈t)).card<4) :
    (Rule.incident v ids).clause.eval (selected G)=true := by
  have hit : ∃ i∈ids, edge i∈G := by
    by_contra! miss
    have sub : G ⊆ allowedWithout ids := by
      intro t ht
      rcases Finset.mem_union.mp (covered norm ht) with old|option
      · exact Finset.mem_union_left _ old
      · apply Finset.mem_union_right
        refine Finset.mem_sdiff.mpr ⟨option,?_⟩
        intro hm
        obtain ⟨i,hi,rfl⟩ := member_of_familyOf hm
        exact miss i hi ht
    have atMost := Finset.card_le_card (Finset.filter_subset_filter (fun t ↦ vertex v∈t) sub)
    change degree G (vertex v) ≤ _ at atMost
    have h := (degree_sequence_18_25 norm.free norm.uniform norm.size).2.1 (vertex v)
    omega
  obtain ⟨i,hi,ht⟩ := hit
  apply List.any_eq_true.mpr
  exact ⟨(i,true),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [selected,ht]⟩

private theorem conflict_sound {G : Family} (norm : EighteenNormal G) (base ids : List Nat)
    (bad : clash (conflictSet base ids)) :
    (Rule.conflict base ids).clause.eval (selected G)=true := by
  have absent : ∃ i∈ids, edge i∉G := by
    by_contra! all
    have sub : conflictSet base ids ⊆ G := by
      intro t ht
      rcases Finset.mem_union.mp ht with h|h
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact base_mem norm i
      · obtain ⟨i,hi,rfl⟩ := member_of_familyOf h
        exact all i hi
    rcases bad with pair|⟨card,small⟩
    · obtain ⟨t,ht,u,hu,ut,bad⟩ := pair
      have bound := (degree_sequence_18_25 norm.free norm.uniform norm.size).1 t (sub ht) u (sub hu) ut
      omega
    · exact (not_le_of_gt (eight_points norm.free sub card)) small
  obtain ⟨i,hi,out⟩ := absent
  apply List.any_eq_true.mpr
  exact ⟨(i,false),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [selected,out]⟩

private def annotations : List (List Nat) :=
  (((include_str "eighteen/annotations.txt").splitOn "\n").filter (· != "")).map
    (fun r ↦ (r.splitOn " ").filterMap String.toNat?)

private def ruleFor (annotation : List Nat) (clause : CNF.Clause Nat) : Rule :=
  let ids := clause.map Prod.fst
  match annotation with
  | [0,v] => .incident v ids
  | 1 :: base => .conflict base ids
  | _ => .conflict [] []

def rules : List Rule := annotations.zipWith ruleFor EighteenCertificate.clauses

/-- Each actual input literal has its certified sign and every geometric witness is valid. -/
theorem checked_rules : EighteenCertificate.clauses = rules.map Rule.clause ∧ rules.all Rule.valid=true := by
  native_decide

attribute [local irreducible] choices fixed

private theorem rule_sound {G : Family} (norm : EighteenNormal G) (r : Rule) (valid : r.valid=true) :
    r.clause.eval (selected G)=true := by
  cases r with
  | incident v ids =>
    simp only [Rule.valid,decide_eq_true_eq] at valid
    exact incident_sound norm v ids valid
  | conflict b ids =>
    simp only [Rule.valid,decide_eq_true_eq] at valid
    exact conflict_sound norm b ids valid

private theorem satisfying_rules {G : Family} (norm : EighteenNormal G) (rs : List Rule)
    (valid : rs.all Rule.valid=true) : CNF.eval (selected G) (rs.map Rule.clause)=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact rule_sound norm r (List.all_eq_true.mp valid r hr)

attribute [local irreducible] rules EighteenCertificate.clauses

theorem no_eighteen_normal {G : Family} (norm : EighteenNormal G) : False := by
  have satisfying := satisfying_rules norm rules checked_rules.2
  have h := congrArg (CNF.eval (selected G)) checked_rules.1
  exact Bool.false_ne_true ((EighteenCertificate.unsat (selected G)).symm.trans (h.trans satisfying))

end Erdos810.EighteenSearch

namespace Erdos810.TripleIncidence

/-- A family of triples on eighteen points with no four inside any seven has at most twenty-four members. -/
theorem sevenFourNumber_eighteen_upper : sevenFourNumber 18 ≤ 24 := by
  have upper := sevenFourNumber_eighteen_range.2
  obtain ⟨H,card,uniform,free⟩ := exists_extremal_sevenFourNumber 18
  by_contra! large
  have size : H.card=25 := by omega
  obtain ⟨G,norm⟩ := exists_eighteen_normal free uniform size
  exact EighteenSearch.no_eighteen_normal norm

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.EighteenSearch.checked_rules Erdos810.EighteenSearch.no_eighteen_normal
  Erdos810.TripleIncidence.sevenFourNumber_eighteen_upper
