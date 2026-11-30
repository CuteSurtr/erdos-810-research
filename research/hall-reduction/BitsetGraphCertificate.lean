import MatrixCertificate

/-! # Checking a rainbow graph with bitsets of common neighbors

A bitset supplied for each vertex is checked against the packed edge matrix.
The intersection of two bitsets gives the vertices of their two-edge paths.
The colors on those paths need only be examined when there are at least two paths.
-/

namespace Erdos810.BitsetGraphCertificate
open MatrixCertificate

private def indices : ℕ → ℕ → Option (List ℕ)
  | 0, bits => if bits = 0 then some [] else none
  | fuel + 1, bits =>
    if bits = 0 then some []
    else
      let i := bits.log2
      (indices fuel (bits ^^^ 2^i)).map (i :: ·)

private theorem mem_indices {fuel bits x : ℕ} {xs : List ℕ}
    (h : indices fuel bits = some xs) (hx : bits.testBit x = true) : x ∈ xs := by
  induction fuel generalizing bits xs with
  | zero =>
    by_cases hb : bits = 0 <;> simp_all [indices]
  | succ fuel ih =>
    by_cases hb : bits = 0
    · simp_all
    · simp only [indices, if_neg hb] at h
      cases ht : indices fuel (bits ^^^ 2^bits.log2) with
      | none => simp [ht] at h
      | some tail =>
        simp only [ht, Option.map_some, Option.some.injEq] at h
        subst xs
        by_cases he : bits.log2 = x
        · exact List.mem_cons.mpr (Or.inl he.symm)
        · right
          apply ih ht
          simpa [Nat.testBit_xor, Nat.testBit_two_pow, he, Ne.symm he] using hx

private theorem fresh_nodup {n : ℕ} (mask : ℕ) (xs : List (Fin n))
    (h : freshColors mask xs = true) : xs.Nodup ∧ ∀ x ∈ xs, mask.testBit x.val = false := by
  induction xs generalizing mask with
  | nil => simp
  | cons x rest ih =>
    simp only [freshColors, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨pairwise, outside⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, pairwise⟩, ?_⟩
    · intro hx
      have := outside x hx
      simp [Nat.testBit_two_pow_self] at this
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using outside y hy)).1

variable {n : ℕ} [NeZero n] (rows masks : Array ℕ) (width : ℕ)

private def pathColors (a c b : Fin n) : List (Fin n) :=
  [label rows width a b, label rows width b c]

private def pathsValid (a c : Fin n) (vs : List (Fin n)) : Bool :=
  match vs with
  | [] | [_] => true
  | _ :: _ :: _ => freshColors 0 (vs.flatMap (pathColors rows width a c))

private theorem cycle_colors {a c b d : Fin n} {vs : List (Fin n)}
    (hb : b ∈ vs) (hd : d ∈ vs) (hbd : b ≠ d) (good : pathsValid rows width a c vs = true) :
    [label rows width a b, label rows width b c, label rows width c d, label rows width d a].Nodup := by
  let f := pathColors rows width a c
  have full : (vs.flatMap f).Nodup := by
    cases vs with
    | nil => simp at hb
    | cons i is =>
      cases is with
      | nil => simp_all
      | cons j js => exact (fresh_nodup _ _ good).1
  obtain ⟨each, pairs⟩ := List.pairwise_flatMap.mp full
  have sym : Symmetric (fun u v ↦ ∀ x ∈ f u, ∀ y ∈ f v, x ≠ y) :=
    fun _ _ h x hx y hy ↦ (h y hy x hx).symm
  have separated := List.Pairwise.forall sym pairs hb hd hbd
  have joined : (f b ++ (f d).reverse).Nodup :=
    List.nodup_append.mpr ⟨each b hb, List.nodup_reverse.mpr (each d hd),
      fun x hx y hy ↦ separated x hx y (List.mem_reverse.mp hy)⟩
  change [label rows width a b, label rows width b c, label rows width d c, label rows width a d].Nodup at joined
  simpa only [label, entry_comm rows width c d, entry_comm rows width d a] using joined

private def mask (a : Fin n) : ℕ := masks.getD a.val 0

private def pairOK (a c : Fin n) : Bool :=
  match indices n (mask masks a &&& mask masks c) with
  | none => false
  | some bs => pathsValid rows width a c (bs.map (Fin.ofNat n))

def rowOK (a : Fin n) : Bool :=
  (List.finRange n).all fun c ↦
    ((mask masks a).testBit c.val == decide ((graph n rows width).Adj a c)) &&
    (a == c || pairOK rows masks width a c)

theorem lower_bound {m : ℕ} (count : m ≤ edges n rows width)
    (check : ∀ a : Fin n, rowOK rows masks width a = true) : m ≤ maxRainbowC4Edges n := by
  have row := check
  simp only [rowOK, List.all_eq_true, List.mem_finRange, forall_true_left, Bool.and_eq_true,
    beq_iff_eq] at row
  have hit {a b : Fin n} (h : (graph n rows width).Adj a b) :
      (mask masks a).testBit b.val = true := by simpa [h] using (row a b).1
  apply MatrixCertificate.lower_bound rows width m count
  intro a
  simp only [MatrixCertificate.rowOK, List.all_eq_true, List.mem_finRange, forall_true_left]
  intro c
  by_cases hac : a = c
  · simp [hac]
  · have ok := (row a c).2
    simp only [beq_eq_false_iff_ne.mpr hac, Bool.false_or] at ok ⊢
    cases hi : indices n (mask masks a &&& mask masks c) with
    | none => simp [pairOK, hi] at ok
    | some ids =>
      simp only [pairOK, hi] at ok
      have inside {b : Fin n} (hb : b ∈ common rows width a c) : b ∈ ids.map (Fin.ofNat n) := by
        simp [common] at hb
        have hbit : (mask masks a &&& mask masks c).testBit b.val = true := by
          simp [Nat.testBit_and, hit hb.1, hit hb.2.symm]
        exact List.mem_map.mpr ⟨b.val, mem_indices hi hbit, Fin.ofNat_val_eq_self _⟩
      simp only [List.all_eq_true]
      intro b hb d hd
      by_cases hbd : b = d
      · simp [hbd]
      · simp only [beq_eq_false_iff_ne.mpr hbd, Bool.false_or, decide_eq_true_eq]
        exact cycle_colors rows width (inside hb) (inside hd) hbd ok

end Erdos810.BitsetGraphCertificate

#assert_no_sorry Erdos810.BitsetGraphCertificate.lower_bound
