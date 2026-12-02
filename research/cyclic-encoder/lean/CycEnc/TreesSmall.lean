import CycEnc.Trees

/-!
# Trees of the public refutations for 44 and 47 vertices

Made by `src/make_trees.py` from the public leaf records (bruteforce/results/PUSH/N44A/tree.json, PUSH/N44B/tree.json, PUSH/CERT/logs/proofs.jsonl).  The encoding is that of `expand`.
-/

set_option autoImplicit false

namespace CycEnc

def tree44_0 : List Nat := [
  1, 0, 3, 5, 7, 0, 0, 7, 0, 0, 5, 7, 0, 0, 7, 0, 9, 11, 13, 15, 0, 0, 15, 0, 0, 13, 15, 0, 0, 15, 0, 0, 11, 13,
  15, 0, 0, 15, 0, 0, 13, 15, 0, 0, 15, 0, 0]

/-- The tree for 44 vertices. -/
def tree44 : List Nat := tree44_0

def tree47_0 : List Nat := [
  3, 5, 7, 0, 0, 7, 0, 0, 5, 7, 0, 0, 7, 9, 11, 0, 0, 11, 0, 0, 9, 11, 13, 15, 0, 0, 15, 0, 0, 13, 15, 0, 0, 15,
  0, 0, 11, 13, 15, 17, 19, 0, 0, 19, 0, 0, 0, 15, 0, 0, 13, 15, 0, 0, 15, 0, 0]

/-- The tree for 47 vertices. -/
def tree47 : List Nat := tree47_0

theorem tree44_ok : treeOK 44 12 tree44 = true := by decide +kernel

theorem tree47_ok : treeOK 47 12 tree47 = true := by decide +kernel

end CycEnc

#print axioms CycEnc.tree44_ok
#print axioms CycEnc.tree47_ok
