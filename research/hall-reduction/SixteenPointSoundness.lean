import SixteenPointRules

/-! # Every maximally labeled nineteen-triple family satisfies the certified core -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Erdos810.SixteenSearch

open TripleIncidence Std.Sat

private theorem threshold_value (G : Family) (v n k : Nat) :
    meaning G (threshold v n k) = decide (k ≤ (((row v).take n).filter (chosen G)).length) := by
  by_cases h : k=0
  · subst k; simp [threshold,meaning]
  by_cases zero : n=0
  · subst n; simp [threshold,meaning,h]
  simp [threshold,meaning,h,zero]

private theorem threshold_step (G : Family) (v i k : Nat) (bound : i < (row v).length) :
    meaning G (threshold v (i+1) (k+1)) =
      (meaning G (threshold v i (k+1)) ||
       (meaning G (.selected ((row v)[i]?.getD 0)) && meaning G (threshold v i k))) := by
  simp only [threshold_value]
  simp only [meaning,List.take_succ_eq_append_getElem bound,
    List.filter_append,List.length_append,List.getElem?_eq_getElem bound,Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  cases h : chosen G (row v)[i] with
  | false => simp [h]
  | true => simp [h]; omega

private theorem step_sound (G : Family) (v i k mode : Nat) (bound : i < (row v).length) :
    (Rule.step v i k mode).clause.eval (meaning G) = true := by
  have eq := threshold_step G v i k bound
  match mode with
  | 0 | 1 | 2 | _+3 =>
    simp only [Rule.clause,CNF.Clause.eval_cons,CNF.Clause.eval_nil] at *
    generalize meaning G (threshold v i (k+1)) = a at *
    generalize meaning G (threshold v i k) = b at *
    generalize meaning G (.selected ((row v)[i]?.getD 0)) = x at *
    generalize meaning G (threshold v (i+1) (k+1)) = c at *
    cases a <;> cases b <;> cases x <;> cases c <;> simp_all

private theorem finish_sound {G : Family} (normal : SixteenNormal G) (v : Nat) (upper : Bool)
    (bound : v < 16) : (Rule.finish v upper).clause.eval (meaning G) = true := by
  have cnt := row_count normal ⟨v,bound⟩
  change ((row v).filter (chosen G)).length = target v at cnt
  cases upper <;> simp [Rule.clause,CNF.Clause.eval,threshold_value,cnt]

private theorem prefix_later (G : Family) (k a i : Nat) (skipped : skips k a i = true)
    (before : prefixEqual G k a = true) : prefixEqual G k i = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have either : j < a ∨ moved k j = j := by
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp skipped j hj
  rcases either with earlier|fixed
  · exact List.all_eq_true.mp before j (List.mem_range.mpr earlier)
  · simp [fixed]

private theorem prefix_next (G : Family) (k i : Nat) (one : prefixEqual G k i = true)
    (same : chosen G i = chosen G (moved k i)) : prefixEqual G k (i+1) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj := List.mem_range.mp hj
  rcases Nat.lt_or_eq_of_le (by omega : j ≤ i) with lt|rfl
  · exact List.all_eq_true.mp one j (List.mem_range.mpr lt)
  · simp [same]

private theorem lex_sound {G : Family} (maximal : MaximalFamily G) (k start i mode : Nat)
    (valid : (Rule.lex k start i mode).valid = true) :
    (Rule.lex k start i mode).clause.eval (meaning G) = true := by
  have bounds : (k < 15 ∧ i < 319 ∧ start ≤ i) ∧ skips k start i = true := by
    simpa only [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] using valid
  obtain ⟨⟨kbound,ibound,_⟩,skip⟩ := bounds
  cases pre : prefixEqual G k start with
  | false =>
    have nz : start ≠ 0 := by rintro rfl; contradiction
    simp [Rule.clause,nz,CNF.Clause.eval,meaning,pre]
  | true =>
    have atI := prefix_later G k start i skip pre
    have order (y : chosen G (moved k i) = true) : chosen G i = true :=
      maximal_bit maximal ⟨k,kbound⟩ ibound atI y
    have next := prefix_next G k i atI
    match mode with
    | 0 | 1 | _+2 =>
      by_cases zero : start = 0 <;>
        cases hx : chosen G i <;> cases hy : chosen G (moved k i) <;>
          simp_all [Rule.clause,CNF.Clause.eval,meaning]

private theorem geometry_sound {G : Family} (normal : SixteenNormal G) (ids w : List Nat)
    (valid : geometryValid ids w) : (Rule.geometry ids w).clause.eval (meaning G) = true := by
  obtain ⟨linked,clash⟩ := valid
  have absent : ∃ i ∈ ids, chosen G i = false := by
    by_contra! all
    let F := (w.map witnessEdge).toFinset
    have sub : F ⊆ G := by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      by_cases base : j<4
      · simpa [witnessEdge,base] using normal.arms ⟨j,base⟩
      · have inside := (linked j hj).resolve_left base
        have lit : chosen G (j-4) = true := by simpa using all (j-4) inside
        simpa [witnessEdge,base,chosen] using lit
    rcases clash with pair | ⟨card,small⟩
    · obtain ⟨t,ht,s,hs,ne,bad⟩ := pair
      have lin := (degree_sequence_16_19 normal.free normal.uniform normal.size).1 t (sub ht) s (sub hs) ne
      omega
    · have large := eight_points normal.free sub card
      exact (not_le_of_gt large) small
  obtain ⟨i,hi,no⟩ := absent
  apply List.any_eq_true.mpr
  exact ⟨(.selected i,false),List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [meaning,no]⟩

private theorem rule_sound {G : Family} (maximal : MaximalFamily G) (r : Rule) (valid : r.valid = true) :
    r.clause.eval (meaning G) = true := by
  cases r with
  | constant b => cases b <;> rfl
  | step v i k mode => exact step_sound G v i k mode (of_decide_eq_true valid)
  | finish v upper => exact finish_sound maximal.1 v upper (of_decide_eq_true valid)
  | lex k a i mode => exact lex_sound maximal k a i mode valid
  | geometry ids w => exact geometry_sound maximal.1 ids w (of_decide_eq_true valid)

/-- The contradiction ties the LRAT input to the original extremal problem. -/
theorem no_sixteen_normal {G : Family} (normal : SixteenNormal G) : False := by
  obtain ⟨H,maximal⟩ := exists_maximal normal
  have satisfying : CNF.eval (meaning H) (witnesses.map Rule.clause) = true := by
    apply List.all_eq_true.mpr
    intro row h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact rule_sound maximal r (List.all_eq_true.mp checked_annotations.2 r hr)
  rw [← checked_annotations.1,CNF.eval_relabel,SixteenCertificate.core_unsat] at satisfying
  contradiction

end Erdos810.SixteenSearch

#assert_no_sorry Erdos810.SixteenSearch.no_sixteen_normal
