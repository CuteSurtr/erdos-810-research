import CycEnc.Witness

/-!
# Colourings for 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 52, 56 vertices

Made by `src/make_colourings.py` from `data/colourings.tsv`.  Every list is checked in the kernel.
-/

set_option autoImplicit false

namespace CycEnc

def colouring37 : List (Nat × Nat) :=
  [(1, 0), (3, 19), (4, 24), (7, 13), (9, 5), (10, 1), (11, 22), (12, 30), (16,
    14)]

theorem colouring37_ok : witnessOK 37 9 colouring37 = true := by decide +kernel

def colouring38 : List (Nat × Nat) :=
  [(1, 0), (2, 31), (4, 15), (5, 24), (6, 28), (7, 9), (11, 18), (15, 3), (18,
    12)]

theorem colouring38_ok : witnessOK 38 9 colouring38 = true := by decide +kernel

def colouring39 : List (Nat × Nat) :=
  [(1, 0), (2, 12), (3, 19), (6, 17), (9, 4), (13, 33), (14, 2), (15, 37), (19,
    6)]

theorem colouring39_ok : witnessOK 39 9 colouring39 = true := by decide +kernel

def colouring40 : List (Nat × Nat) :=
  [(1, 0), (2, 15), (3, 32), (5, 28), (6, 11), (7, 24), (8, 4), (13, 8), (14,
    33), (17, 20)]

theorem colouring40_ok : witnessOK 40 10 colouring40 = true := by decide +kernel

def colouring41 : List (Nat × Nat) :=
  [(1, 0), (2, 32), (3, 11), (4, 23), (5, 29), (9, 10), (12, 7), (14, 18), (17,
    34), (20, 26)]

theorem colouring41_ok : witnessOK 41 10 colouring41 = true := by decide +kernel

def colouring42 : List (Nat × Nat) :=
  [(3, 0), (4, 15), (8, 38), (10, 13), (11, 33), (12, 36), (13, 29), (14, 32),
    (17, 6), (20, 12)]

theorem colouring42_ok : witnessOK 42 10 colouring42 = true := by decide +kernel

def colouring43 : List (Nat × Nat) :=
  [(3, 22), (5, 14), (7, 39), (11, 29), (12, 33), (14, 41), (15, 38), (16, 20),
    (17, 17), (20, 28)]

theorem colouring43_ok : witnessOK 43 10 colouring43 = true := by decide +kernel

def colouring44 : List (Nat × Nat) :=
  [(1, 0), (2, 17), (3, 5), (4, 22), (8, 1), (11, 6), (13, 29), (16, 25), (18,
    41), (19, 7)]

theorem colouring44_ok : witnessOK 44 10 colouring44 = true := by decide +kernel

def colouring47 : List (Nat × Nat) :=
  [(1, 0), (2, 36), (3, 8), (4, 18), (5, 32), (6, 44), (12, 10), (14, 33), (16,
    41), (18, 6), (23, 40)]

theorem colouring47_ok : witnessOK 47 11 colouring47 = true := by decide +kernel

def colouring48 : List (Nat × Nat) :=
  [(1, 0), (2, 27), (3, 9), (4, 39), (5, 24), (9, 21), (10, 2), (13, 31), (14,
    8), (20, 43), (22, 10)]

theorem colouring48_ok : witnessOK 48 11 colouring48 = true := by decide +kernel

def colouring52 : List (Nat × Nat) :=
  [(1, 0), (2, 41), (3, 33), (4, 19), (6, 26), (8, 11), (10, 50), (15, 46), (18,
    24), (21, 29), (23, 45), (24, 38)]

theorem colouring52_ok : witnessOK 52 12 colouring52 = true := by decide +kernel

def colouring56 : List (Nat × Nat) :=
  [(1, 0), (2, 48), (3, 40), (5, 33), (6, 20), (7, 16), (8, 29), (13, 10), (16,
    4), (17, 43), (21, 39), (23, 25), (24, 30)]

theorem colouring56_ok : witnessOK 56 13 colouring56 = true := by decide +kernel

end CycEnc

#print axioms CycEnc.colouring37_ok
#print axioms CycEnc.colouring38_ok
#print axioms CycEnc.colouring39_ok
#print axioms CycEnc.colouring40_ok
#print axioms CycEnc.colouring41_ok
#print axioms CycEnc.colouring42_ok
#print axioms CycEnc.colouring43_ok
#print axioms CycEnc.colouring44_ok
#print axioms CycEnc.colouring47_ok
#print axioms CycEnc.colouring48_ok
#print axioms CycEnc.colouring52_ok
#print axioms CycEnc.colouring56_ok
