import CycEnc.Witness

/-!
# Colourings for 3 to 36 vertices

Made by `src/make_colourings.py` from `data/colourings.tsv`.  Every list is checked in the kernel.
-/

set_option autoImplicit false

namespace CycEnc

def colouring3 : List (Nat × Nat) :=
  [(1, 0)]

theorem colouring3_ok : witnessOK 3 1 colouring3 = true := by decide +kernel

def colouring4 : List (Nat × Nat) :=
  [(1, 0)]

theorem colouring4_ok : witnessOK 4 1 colouring4 = true := by decide +kernel

def colouring5 : List (Nat × Nat) :=
  [(1, 0)]

theorem colouring5_ok : witnessOK 5 1 colouring5 = true := by decide +kernel

def colouring6 : List (Nat × Nat) :=
  [(2, 0)]

theorem colouring6_ok : witnessOK 6 1 colouring6 = true := by decide +kernel

def colouring7 : List (Nat × Nat) :=
  [(1, 0), (2, 5)]

theorem colouring7_ok : witnessOK 7 2 colouring7 = true := by decide +kernel

def colouring8 : List (Nat × Nat) :=
  [(1, 0), (2, 6)]

theorem colouring8_ok : witnessOK 8 2 colouring8 = true := by decide +kernel

def colouring9 : List (Nat × Nat) :=
  [(1, 0), (3, 7)]

theorem colouring9_ok : witnessOK 9 2 colouring9 = true := by decide +kernel

def colouring10 : List (Nat × Nat) :=
  [(1, 0), (2, 4), (3, 8)]

theorem colouring10_ok : witnessOK 10 3 colouring10 = true := by decide +kernel

def colouring11 : List (Nat × Nat) :=
  [(1, 0), (2, 4), (3, 8)]

theorem colouring11_ok : witnessOK 11 3 colouring11 = true := by decide +kernel

def colouring12 : List (Nat × Nat) :=
  [(1, 0), (2, 3), (5, 7)]

theorem colouring12_ok : witnessOK 12 3 colouring12 = true := by decide +kernel

def colouring13 : List (Nat × Nat) :=
  [(1, 0), (3, 11), (4, 10)]

theorem colouring13_ok : witnessOK 13 3 colouring13 = true := by decide +kernel

def colouring14 : List (Nat × Nat) :=
  [(1, 0), (2, 3), (5, 7)]

theorem colouring14_ok : witnessOK 14 3 colouring14 = true := by decide +kernel

def colouring15 : List (Nat × Nat) :=
  [(1, 0), (2, 10), (3, 4), (6, 9)]

theorem colouring15_ok : witnessOK 15 4 colouring15 = true := by decide +kernel

def colouring16 : List (Nat × Nat) :=
  [(1, 0), (2, 4), (3, 8), (7, 1)]

theorem colouring16_ok : witnessOK 16 4 colouring16 = true := by decide +kernel

def colouring17 : List (Nat × Nat) :=
  [(1, 0), (2, 3), (6, 10), (7, 13)]

theorem colouring17_ok : witnessOK 17 4 colouring17 = true := by decide +kernel

def colouring18 : List (Nat × Nat) :=
  [(1, 0), (2, 12), (4, 6), (5, 9), (6, 13)]

theorem colouring18_ok : witnessOK 18 5 colouring18 = true := by decide +kernel

def colouring19 : List (Nat × Nat) :=
  [(1, 0), (2, 11), (3, 16), (4, 6), (8, 12)]

theorem colouring19_ok : witnessOK 19 5 colouring19 = true := by decide +kernel

def colouring20 : List (Nat × Nat) :=
  [(1, 0), (5, 7), (6, 3), (8, 9), (9, 5)]

theorem colouring20_ok : witnessOK 20 5 colouring20 = true := by decide +kernel

def colouring21 : List (Nat × Nat) :=
  [(1, 0), (3, 12), (4, 1), (5, 10), (6, 8), (9, 16)]

theorem colouring21_ok : witnessOK 21 6 colouring21 = true := by decide +kernel

def colouring22 : List (Nat × Nat) :=
  [(1, 0), (2, 12), (3, 17), (5, 6), (9, 16)]

theorem colouring22_ok : witnessOK 22 5 colouring22 = true := by decide +kernel

def colouring23 : List (Nat × Nat) :=
  [(1, 0), (2, 10), (3, 7), (5, 16), (9, 6), (11, 14)]

theorem colouring23_ok : witnessOK 23 6 colouring23 = true := by decide +kernel

def colouring24 : List (Nat × Nat) :=
  [(1, 0), (2, 16), (3, 6), (4, 21), (9, 13), (11, 7)]

theorem colouring24_ok : witnessOK 24 6 colouring24 = true := by decide +kernel

def colouring25 : List (Nat × Nat) :=
  [(1, 0), (2, 12), (3, 18), (5, 9), (10, 6), (11, 2)]

theorem colouring25_ok : witnessOK 25 6 colouring25 = true := by decide +kernel

def colouring26 : List (Nat × Nat) :=
  [(1, 0), (2, 3), (5, 7), (7, 15), (9, 14), (10, 21)]

theorem colouring26_ok : witnessOK 26 6 colouring26 = true := by decide +kernel

def colouring27 : List (Nat × Nat) :=
  [(1, 0), (2, 12), (3, 7), (4, 23), (6, 17), (10, 5), (11, 25)]

theorem colouring27_ok : witnessOK 27 7 colouring27 = true := by decide +kernel

def colouring28 : List (Nat × Nat) :=
  [(1, 0), (2, 23), (3, 11), (4, 18), (8, 2), (11, 20), (13, 17)]

theorem colouring28_ok : witnessOK 28 7 colouring28 = true := by decide +kernel

def colouring29 : List (Nat × Nat) :=
  [(1, 0), (2, 24), (4, 14), (5, 12), (9, 1), (12, 15), (13, 2)]

theorem colouring29_ok : witnessOK 29 7 colouring29 = true := by decide +kernel

def colouring30 : List (Nat × Nat) :=
  [(2, 0), (3, 16), (4, 9), (5, 27), (10, 6), (12, 15), (14, 4)]

theorem colouring30_ok : witnessOK 30 7 colouring30 = true := by decide +kernel

def colouring31 : List (Nat × Nat) :=
  [(1, 0), (2, 6), (3, 11), (4, 20), (8, 25), (10, 5), (13, 23), (14, 15)]

theorem colouring31_ok : witnessOK 31 8 colouring31 = true := by decide +kernel

def colouring32 : List (Nat × Nat) :=
  [(1, 0), (2, 3), (5, 24), (6, 27), (8, 23), (9, 17), (11, 16), (13, 20)]

theorem colouring32_ok : witnessOK 32 8 colouring32 = true := by decide +kernel

def colouring33 : List (Nat × Nat) :=
  [(1, 0), (2, 3), (5, 24), (7, 27), (8, 23), (9, 18), (10, 14), (12, 17)]

theorem colouring33_ok : witnessOK 33 8 colouring33 = true := by decide +kernel

def colouring34 : List (Nat × Nat) :=
  [(1, 0), (2, 31), (3, 13), (6, 9), (7, 22), (8, 27), (9, 17), (13, 11)]

theorem colouring34_ok : witnessOK 34 8 colouring34 = true := by decide +kernel

def colouring35 : List (Nat × Nat) :=
  [(1, 0), (2, 15), (3, 25), (4, 31), (6, 14), (11, 12), (15, 6), (17, 3)]

theorem colouring35_ok : witnessOK 35 8 colouring35 = true := by decide +kernel

def colouring36 : List (Nat × Nat) :=
  [(1, 0), (2, 16), (3, 12), (5, 29), (6, 23), (10, 1), (11, 13), (16, 21), (17,
    25)]

theorem colouring36_ok : witnessOK 36 9 colouring36 = true := by decide +kernel

/-- The number of orbits of the colourings. -/
def kmax : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 5
  | 19 => 5
  | 20 => 5
  | 21 => 6
  | 22 => 5
  | 23 => 6
  | 24 => 6
  | 25 => 6
  | 26 => 6
  | 27 => 7
  | 28 => 7
  | 29 => 7
  | 30 => 7
  | 31 => 8
  | 32 => 8
  | 33 => 8
  | 34 => 8
  | 35 => 8
  | 36 => 9
  | _ => 0

/-- The colourings. -/
def colouring : Nat → List (Nat × Nat)
  | 3 => colouring3
  | 4 => colouring4
  | 5 => colouring5
  | 6 => colouring6
  | 7 => colouring7
  | 8 => colouring8
  | 9 => colouring9
  | 10 => colouring10
  | 11 => colouring11
  | 12 => colouring12
  | 13 => colouring13
  | 14 => colouring14
  | 15 => colouring15
  | 16 => colouring16
  | 17 => colouring17
  | 18 => colouring18
  | 19 => colouring19
  | 20 => colouring20
  | 21 => colouring21
  | 22 => colouring22
  | 23 => colouring23
  | 24 => colouring24
  | 25 => colouring25
  | 26 => colouring26
  | 27 => colouring27
  | 28 => colouring28
  | 29 => colouring29
  | 30 => colouring30
  | 31 => colouring31
  | 32 => colouring32
  | 33 => colouring33
  | 34 => colouring34
  | 35 => colouring35
  | 36 => colouring36
  | _ => []

theorem colouring_ok : ∀ n, 3 ≤ n → n ≤ 36 → witnessOK n (kmax n) (colouring n) = true := by
  intro n h1 h2
  have h : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15
    ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n =
    28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact colouring3_ok
  · exact colouring4_ok
  · exact colouring5_ok
  · exact colouring6_ok
  · exact colouring7_ok
  · exact colouring8_ok
  · exact colouring9_ok
  · exact colouring10_ok
  · exact colouring11_ok
  · exact colouring12_ok
  · exact colouring13_ok
  · exact colouring14_ok
  · exact colouring15_ok
  · exact colouring16_ok
  · exact colouring17_ok
  · exact colouring18_ok
  · exact colouring19_ok
  · exact colouring20_ok
  · exact colouring21_ok
  · exact colouring22_ok
  · exact colouring23_ok
  · exact colouring24_ok
  · exact colouring25_ok
  · exact colouring26_ok
  · exact colouring27_ok
  · exact colouring28_ok
  · exact colouring29_ok
  · exact colouring30_ok
  · exact colouring31_ok
  · exact colouring32_ok
  · exact colouring33_ok
  · exact colouring34_ok
  · exact colouring35_ok
  · exact colouring36_ok

end CycEnc

#print axioms CycEnc.colouring_ok
