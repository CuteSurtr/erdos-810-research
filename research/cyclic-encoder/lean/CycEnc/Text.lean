import CycEnc.Count
import CycEnc.Dimacs

/-!
# The DIMACS text of the formula

`text n k sym` is the text that the C program `cycenc n k sym` writes, with its two comment lines and its `p` line.
`readDimacs_text`: reading this text gives back exactly the clauses of `formula n k sym`.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- The first line. -/
def line1 (n : Nat) : List Char := 'c' :: (" map ".data ++ showNat n ++ ' ' :: showNat (orbs n))

/-- The second line. -/
def line2 (f : Formula) : List Char :=
  'c' :: (" keys ".data ++ showNat f.keys ++ " subsumed ".data ++ showNat f.subs ++ " lex ".data ++ showNat f.lex)

/-- The third line. -/
def line3 (f : Formula) : List Char := 'p' :: (" cnf ".data ++ showNat f.vars ++ ' ' :: showNat f.clauses.length)

/-- The three lines in front of the clauses. -/
def header (n : Nat) (f : Formula) : List Char := line1 n ++ '\n' :: (line2 f ++ '\n' :: (line3 f ++ ['\n']))

/-- A clause as a line of text. -/
def clauseLine (c : Cls) : String := String.mk (showClause c ++ ['\n'])

/-- The text of a formula with its header. -/
def Formula.text (n : Nat) (f : Formula) : String :=
  f.clauses.foldl (fun s c => s ++ clauseLine c) (String.mk (header n f))

/-- **The text that the C program `cycenc n k sym` writes.** -/
def text (n k sym : Nat) : String := (build n k sym).text n

/-! ## Reading the text -/

theorem foldl_text (cs : List Cls) : ∀ s : String,
    (cs.foldl (fun s c => s ++ clauseLine c) s).data = s.data ++ showCNF cs := by
  induction cs with
  | nil => intro s; simp [showCNF]
  | cons c cs ih =>
    intro s
    rw [List.foldl_cons, ih, showCNF_cons]
    simp [clauseLine, String.data_append, List.append_assoc]

theorem not_mem_line1 (n : Nat) : '\n' ∉ line1 n := by
  have h : ∀ m, '\n' ∉ showNat m := fun m => not_mem_showNat (by decide)
  simp [line1, h]

theorem not_mem_line2 (f : Formula) : '\n' ∉ line2 f := by
  have h : ∀ m, '\n' ∉ showNat m := fun m => not_mem_showNat (by decide)
  simp [line2, h]

theorem not_mem_line3 (f : Formula) : '\n' ∉ line3 f := by
  have h : ∀ m, '\n' ∉ showNat m := fun m => not_mem_showNat (by decide)
  simp [line3, h]

theorem readChars_header (n : Nat) (f : Formula) (b : List Char) : readChars (header n f ++ b) = readChars b := by
  have e : header n f ++ b = line1 n ++ '\n' :: (line2 f ++ '\n' :: (line3 f ++ '\n' :: b)) := by
    simp [header, List.append_assoc]
  have r1 : readLine (line1 n) = none := by simp [line1, readLine]
  have r2 : readLine (line2 f) = none := by simp [line2, readLine]
  have r3 : readLine (line3 f) = none := by simp [line3, readLine]
  rw [e, readChars_line _ _ (not_mem_line1 n), readChars_line _ _ (not_mem_line2 f),
    readChars_line _ _ (not_mem_line3 f), r1, r2, r3]
  rfl

theorem readDimacs_formula_text (n : Nat) (f : Formula) (h : ∀ c ∈ f.clauses, ∀ l ∈ c, l.1 ≠ 0) :
    readDimacs (f.text n) = f.clauses := by
  rw [readDimacs, Formula.text, foldl_text]
  show readChars (header n f ++ showCNF f.clauses) = _
  rw [readChars_header, readChars_showCNF _ h]

/-! ## Inverses modulo `n` -/

theorem bezout (a b : Nat) : ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Nat) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b ha ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - ((b / a : Nat) : Int) * x, x, ?_⟩
    rw [Nat.gcd_rec, ← h]
    have e : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
      exact_mod_cast (Nat.div_add_mod b a).symm
    generalize ((b / a : Nat) : Int) = q at *
    generalize ((b % a : Nat) : Int) = r at *
    rw [e, Int.mul_sub, Int.add_mul, ← Int.mul_assoc]
    omega

theorem exists_inverse {u n : Nat} (hn : 1 < n) (h : Nat.gcd u n = 1) : ∃ t, t < n ∧ u * t % n = 1 := by
  obtain ⟨x, y, e⟩ := bezout u n
  rw [h] at e
  have hn0 : (n : Int) ≠ 0 := by omega
  have h0 : 0 ≤ x % (n : Int) := Int.emod_nonneg x hn0
  have h1 : x % (n : Int) < n := Int.emod_lt_of_pos x (by omega)
  refine ⟨(x % (n : Int)).toNat, by omega, ?_⟩
  have hc : (((x % (n : Int)).toNat : Nat) : Int) = x % (n : Int) := Int.toNat_of_nonneg h0
  have hmod : ((u : Int) * (x % (n : Int))) % (n : Int) = 1 := by
    rw [Int.mul_emod, Int.emod_emod_of_dvd x (Int.dvd_refl _), ← Int.mul_emod]
    have : (u : Int) * x = 1 + (n : Int) * (-y) := by
      rw [Int.mul_neg]
      have : ((1 : Nat) : Int) = 1 := rfl
      omega
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [← hc] at hmod
  exact_mod_cast hmod

/-- The encoder finds the inverse of every unit. -/
theorem inverse_spec {n u : Nat} (hu : u ∈ units n) : u * inverse n u % n = 1 := by
  simp only [units, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
  obtain ⟨hlt, h2, hg, _⟩ := hu
  obtain ⟨t, ht, e⟩ := exists_inverse (show 1 < n by omega) hg
  have hs : ((List.range n).find? fun t => u * t % n == 1).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨t, List.mem_range.mpr ht, by simp [e]⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hs
  rw [inverse, hs, Option.getD_some]
  simpa using this

/-! ## The text of the formula -/

/-- All variable numbers are between 1 and the number in the header (`n = 1, 2` are exceptions: no orbits at all). -/
theorem formula_rng (n k sym : Nat) (hn : 3 ≤ n) : Rng (formula n k sym) (build n k sym).vars :=
  build_rng n k sym hn fun _ hu => inverse_spec hu

theorem rawKeys_small {n : Nat} (hn : n < 3) : rawKeys n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have h := rawKeys_range hq
  have h1 := h.da_pos
  have h2 := h.da_le
  unfold orbs at h2
  omega

theorem formula_pos (n k sym : Nat) : ∀ c ∈ formula n k sym, ∀ l ∈ c, l.1 ≠ 0 := by
  intro c hc l hl
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have h0 : orbs n = 0 := by unfold orbs; omega
    have ht : (table n).scan = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      have := mem_scan_table hq
      rw [rawKeys_small hn] at this
      exact absurd this (by simp)
    have hu : ∀ sym, (if sym / 2 % 2 = 1 then units n else []) = [] ∨
        ∀ u ∈ (if sym / 2 % 2 = 1 then units n else []), u ∈ units n := by
      intro sym
      right
      intro u hu
      split at hu
      · exact hu
      · exact absurd hu (by simp)
    have hl0 : ∀ us nv, (lexPart n us nv).1 = [] := by
      intro us
      induction us with
      | nil => exact fun _ => rfl
      | cons u us ih =>
        intro nv
        simp only [lexPart, orbitList, h0, List.range'_zero, lexChain, List.nil_append]
        exact ih nv
    simp only [formula, build, ht, List.filter_nil, keyPart, List.foldl_nil, List.reverse_nil, List.flatten_nil,
      orbitList, h0, List.range'_zero, orbitPart, List.nil_append, List.map_nil, ite_self, hl0, List.append_nil,
      cardPart] at hc
    split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [List.mem_singleton.mp hl]; decide
      · rw [List.mem_singleton.mp hl]; decide
    · split at hc
      · exact absurd hc (by simp)
      · exact absurd hc (by simp [cardRows])
  · have := (formula_rng n k sym hn c hc l hl).1
    omega

/-- **Reading the text gives back the clauses.** -/
theorem readDimacs_text (n k sym : Nat) : readDimacs (text n k sym) = formula n k sym :=
  readDimacs_formula_text n (build n k sym) (formula_pos n k sym)

/-- **Every normalised colouring satisfies the text.** -/
theorem Model.sat_text {n k sym : Nat} (M : Model n k sym) :
    ∃ a, CNF.eval a (readDimacs (text n k sym)) = true := by
  rw [readDimacs_text]
  exact M.sat fun _ hu => inverse_spec hu

end CycEnc

#print axioms CycEnc.inverse_spec
#print axioms CycEnc.formula_rng
#print axioms CycEnc.readDimacs_text
#print axioms CycEnc.Model.sat_text
