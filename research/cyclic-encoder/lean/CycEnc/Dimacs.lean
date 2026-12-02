import Std.Sat.CNF

/-!
# A reader and a printer for DIMACS text

`readDimacs` reads the clause lines of a DIMACS text: empty lines and lines that begin with `c` or `p` are skipped,
the other lines are cut at blanks, and every token that is a nonzero decimal number with an optional minus sign
becomes a literal.  (The closing `0` of a clause is no literal.  Variables keep their DIMACS numbers.)

`showCNF` prints clauses.  The main facts are that the reader is the inverse of the printer and that it works
line by line, so that text can be put together from pieces that end in a newline.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-! ## Reader -/

/-- Cut a list of characters at every `sep`; a last piece that is not followed by `sep` is kept unless it is
empty.  `acc` is the reversed beginning of the current piece. -/
def piecesFrom (sep : Char) : List Char → List Char → List (List Char)
  | acc, [] => if acc.isEmpty then [] else [acc.reverse]
  | acc, c :: cs => if c = sep then acc.reverse :: piecesFrom sep [] cs else piecesFrom sep (c :: acc) cs

/-- The lines of a text. -/
def lines (cs : List Char) : List (List Char) := piecesFrom '\n' [] cs

/-- The pieces of a line between blanks. -/
def words (cs : List Char) : List (List Char) := piecesFrom ' ' [] cs

/-- The value of a decimal digit. -/
def digit (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none

/-- Read decimal digits, continuing the number `n`. -/
def readNat : Nat → List Char → Option Nat
  | n, [] => some n
  | n, c :: cs => (digit c).bind fun d => readNat (10 * n + d) cs

/-- The variable of a literal must not be `0`. -/
def toLit (pol : Bool) (v : Nat) : Option (Literal Nat) := if v = 0 then none else some (v, pol)

/-- Read one token as a literal. -/
def readLit : List Char → Option (Literal Nat)
  | [] => none
  | c :: cs => if c = '-' then (readNat 0 cs).bind (toLit false) else (readNat 0 (c :: cs)).bind (toLit true)

/-- Read one line as a clause. -/
def readLine : List Char → Option (CNF.Clause Nat)
  | [] => none
  | c :: cs => if c = 'c' ∨ c = 'p' then none else some ((words (c :: cs)).filterMap readLit)

/-- The clauses of a list of characters in DIMACS format. -/
def readChars (cs : List Char) : CNF Nat := (lines cs).filterMap readLine

/-- The clauses of a DIMACS text. -/
def readDimacs (s : String) : CNF Nat := readChars s.data

/-! ## Printer -/

/-- A decimal digit as a character. -/
def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- The decimal digits of a number. -/
def showNat (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else showNat (n / 10) ++ [digitChar (n % 10)]
termination_by n

/-- A literal in DIMACS notation. -/
def showLit (l : Literal Nat) : List Char := if l.2 then showNat l.1 else '-' :: showNat l.1

/-- A clause in DIMACS notation, without newline. -/
def showClause : CNF.Clause Nat → List Char
  | [] => ['0']
  | l :: c => showLit l ++ ' ' :: showClause c

/-- A list of clauses in DIMACS notation, one per line. -/
def showCNF (f : CNF Nat) : List Char := f.flatMap fun c => showClause c ++ ['\n']

theorem showCNF_cons (c : CNF.Clause Nat) (f : CNF Nat) :
    showCNF (c :: f) = showClause c ++ '\n' :: showCNF f := by
  simp [showCNF, List.flatMap_cons]

theorem showCNF_append (f g : CNF Nat) : showCNF (f ++ g) = showCNF f ++ showCNF g := by
  simp [showCNF, List.flatMap_append]

/-! ## Cutting into pieces -/

theorem piecesFrom_append (sep : Char) (a b acc : List Char) :
    piecesFrom sep acc (a ++ sep :: b) = piecesFrom sep acc (a ++ [sep]) ++ piecesFrom sep [] b := by
  induction a generalizing acc with
  | nil => simp [piecesFrom]
  | cons c cs ih =>
    simp only [List.cons_append, piecesFrom]
    split
    · rw [ih, List.cons_append]
    · exact ih _

theorem piecesFrom_of_not_mem (sep : Char) (a acc : List Char) (h : sep ∉ a) (b : List Char) :
    piecesFrom sep acc (a ++ sep :: b) = (acc.reverse ++ a) :: piecesFrom sep [] b := by
  induction a generalizing acc with
  | nil => simp [piecesFrom]
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (by simp [e])
    have hcs : sep ∉ cs := fun e => h (by simp [e])
    simp only [List.cons_append, piecesFrom, if_neg hc]
    rw [ih _ hcs]
    simp

theorem piecesFrom_last (sep : Char) (a acc : List Char) (h : sep ∉ a) (hne : acc.reverse ++ a ≠ []) :
    piecesFrom sep acc a = [acc.reverse ++ a] := by
  induction a generalizing acc with
  | nil =>
    cases acc with
    | nil => simp at hne
    | cons x xs => simp [piecesFrom]
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (by simp [e])
    have hcs : sep ∉ cs := fun e => h (by simp [e])
    simp only [piecesFrom, if_neg hc]
    rw [ih _ hcs (by simp)]
    simp

/-- The reader works line by line. -/
theorem readChars_append (a b : List Char) :
    readChars (a ++ '\n' :: b) = readChars (a ++ ['\n']) ++ readChars b := by
  simp [readChars, lines, piecesFrom_append '\n' a b, List.filterMap_append]

/-- A single line in front. -/
theorem readChars_line (l b : List Char) (h : '\n' ∉ l) :
    readChars (l ++ '\n' :: b) = (readLine l).toList ++ readChars b := by
  simp only [readChars, lines, piecesFrom_of_not_mem '\n' l [] h b, List.reverse_nil, List.nil_append,
    List.filterMap_cons]
  cases readLine l <;> simp

/-! ## The reader is the inverse of the printer -/

theorem digitChar_toNat {d : Nat} (h : d < 10) : (digitChar d).toNat = 48 + d := by
  have : ∀ d : Fin 10, (digitChar d.1).toNat = 48 + d.1 := by decide
  exact this ⟨d, h⟩

theorem digit_digitChar {d : Nat} (h : d < 10) : digit (digitChar d) = some d := by
  simp only [digit, digitChar_toNat h]
  rw [if_pos (by omega)]
  congr 1
  omega

theorem readNat_append (n : Nat) (a b : List Char) :
    readNat n (a ++ b) = (readNat n a).bind fun m => readNat m b := by
  induction a generalizing n with
  | nil => simp [readNat]
  | cons c cs ih =>
    simp only [List.cons_append, readNat]
    cases digit c with
    | none => simp
    | some d => simp [ih]

theorem readNat_showNat (n : Nat) : readNat 0 (showNat n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [showNat]
    split
    · next h => simp [readNat, digit_digitChar h]
    · next h =>
      rw [readNat_append, ih (n / 10) (by omega)]
      have hd := digit_digitChar (Nat.mod_lt n (by decide : 10 > 0))
      simp only [Option.bind_some, readNat, hd]
      congr 1
      omega

/-- The characters of a printed number are digits. -/
theorem mem_showNat (n : Nat) : ∀ c ∈ showNat n, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [showNat]
    split
    · next h =>
      intro c hc
      rw [List.mem_singleton.mp hc, digitChar_toNat h]
      omega
    · next h =>
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · rw [List.mem_singleton.mp hc, digitChar_toNat (Nat.mod_lt n (by decide))]
        have := Nat.mod_lt n (by decide : 10 > 0)
        omega

theorem showNat_ne_nil (n : Nat) : showNat n ≠ [] := by
  rw [showNat]
  split <;> simp

theorem not_mem_showNat {n : Nat} {c : Char} (h : c.toNat < 48) : c ∉ showNat n := fun hc => by
  have := (mem_showNat n c hc).1
  omega

theorem blank_not_mem_showLit (l : Literal Nat) : ' ' ∉ showLit l := by
  unfold showLit
  split
  · exact not_mem_showNat (by decide)
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (by decide)
    · exact not_mem_showNat (by decide) h

theorem newline_not_mem_showLit (l : Literal Nat) : '\n' ∉ showLit l := by
  unfold showLit
  split
  · exact not_mem_showNat (by decide)
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (by decide)
    · exact not_mem_showNat (by decide) h

theorem newline_not_mem_showClause (c : CNF.Clause Nat) : '\n' ∉ showClause c := by
  induction c with
  | nil => decide
  | cons l c ih =>
    intro h
    simp only [showClause, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact newline_not_mem_showLit l h
    · exact absurd h (by decide)
    · exact ih h

theorem readLit_showLit (l : Literal Nat) (h : l.1 ≠ 0) : readLit (showLit l) = some l := by
  obtain ⟨v, pol⟩ := l
  have hv : v ≠ 0 := h
  cases pol with
  | true =>
    simp only [showLit, if_true]
    cases hs : showNat v with
    | nil => exact absurd hs (showNat_ne_nil v)
    | cons c cs =>
      have hc : c ≠ '-' := by
        rintro rfl
        have := (mem_showNat v '-' (by simp [hs])).1
        exact absurd this (by decide)
      simp only [readLit, if_neg hc]
      rw [← hs, readNat_showNat]
      simp [toLit, hv]
  | false =>
    simp only [showLit, Bool.false_eq_true, if_false, readLit, if_true, readNat_showNat]
    simp [toLit, hv]

theorem showLit_ne_nil (l : Literal Nat) : showLit l ≠ [] := by
  unfold showLit
  split
  · exact showNat_ne_nil _
  · simp

theorem words_showClause (c : CNF.Clause Nat) : words (showClause c) = c.map showLit ++ [['0']] := by
  induction c with
  | nil => decide
  | cons l c ih =>
    simp only [words, showClause] at ih ⊢
    rw [piecesFrom_of_not_mem ' ' _ _ (blank_not_mem_showLit l)]
    simp [ih]

/-- The first character of a printed clause is a digit or a minus sign. -/
theorem showClause_head (c : CNF.Clause Nat) : ∃ d cs, showClause c = d :: cs ∧ d ≠ 'c' ∧ d ≠ 'p' := by
  cases c with
  | nil => exact ⟨'0', [], rfl, by decide, by decide⟩
  | cons l c =>
    cases hs : showLit l with
    | nil => exact absurd hs (showLit_ne_nil l)
    | cons d ds =>
      refine ⟨d, ds ++ ' ' :: showClause c, by simp [showClause, hs], ?_⟩
      have hd : d ∈ showLit l := by simp [hs]
      unfold showLit at hd
      have key : d = '-' ∨ (48 ≤ d.toNat ∧ d.toNat ≤ 57) := by
        split at hd
        · exact Or.inr (mem_showNat _ d hd)
        · rcases List.mem_cons.mp hd with h | h
          · exact Or.inl h
          · exact Or.inr (mem_showNat _ d h)
      constructor
      · rintro rfl
        rcases key with h | h
        · exact absurd h (by decide)
        · exact absurd h.2 (by decide)
      · rintro rfl
        rcases key with h | h
        · exact absurd h (by decide)
        · exact absurd h.2 (by decide)

theorem filterMap_readLit (c : CNF.Clause Nat) (h : ∀ l ∈ c, l.1 ≠ 0) :
    (c.map showLit).filterMap readLit = c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.map_cons, List.filterMap_cons, readLit_showLit l (h l (by simp))]
    rw [ih fun m hm => h m (by simp [hm])]

theorem readLine_showClause (c : CNF.Clause Nat) (h : ∀ l ∈ c, l.1 ≠ 0) :
    readLine (showClause c) = some c := by
  obtain ⟨d, cs, hd, h1, h2⟩ := showClause_head c
  have hw := words_showClause c
  rw [hd] at hw ⊢
  simp only [readLine, h1, h2, or_self, if_false, hw]
  rw [List.filterMap_append, filterMap_readLit c h]
  have : List.filterMap readLit [['0']] = [] := by decide
  rw [this, List.append_nil]

/-- Reading what was printed gives back the clauses. -/
theorem readChars_showCNF (f : CNF Nat) (h : ∀ c ∈ f, ∀ l ∈ c, l.1 ≠ 0) : readChars (showCNF f) = f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [showCNF_cons, readChars_line _ _ (newline_not_mem_showClause c),
      readLine_showClause c (h c (by simp)), ih fun d hd => h d (by simp [hd])]
    rfl

end CycEnc
