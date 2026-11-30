import Cyc43.Generator

/-!
# Every forbidden difference comes from a four-cycle

`checkKey` tests one entry of the key data with numbers only; the theorem `keys_checked` is proved by evaluation in
the kernel, in 35 pieces.  `Valid` says what the test means.
-/

set_option autoImplicit false

namespace Cyc43

/-- The difference from `v` to `w` modulo 43. -/
def diff (v w : Nat) : Nat := (w + 43 - v) % 43

/-- The orbit of the pair `v, w` (the smaller of the two differences). -/
def orb (v w : Nat) : Nat := orbitOf (diff v w)

/-- The vertex from which the pair `v, w` is the edge `{i, i + orbit}`. -/
def bas (v w : Nat) : Nat := if diff v w ≤ 21 then v else w

/-- The vertices of the four-cycle of a key; number 4 is the starting vertex 0 again. -/
def vert (k : Key) (i : Nat) : Nat :=
  if i = 1 then k.v1 else if i = 2 then k.v2 else if i = 3 then k.v3 else 0

/-- The orbit of edge number `i` of the four-cycle. -/
def edgeOrb (k : Key) (i : Nat) : Nat := orb (vert k i) (vert k (i + 1))

/-- The base vertex of edge number `i` of the four-cycle. -/
def edgeBas (k : Key) (i : Nat) : Nat := bas (vert k i) (vert k (i + 1))

/-- Entry number `i` of the table of triples. -/
def tripleAt (i : Nat) : Nat := tripleTable / 2 ^ (16 * i) % 65536

/-- The orbit is one of the four orbits named in the key (0 does not count). -/
def named (k : Key) (d : Nat) : Bool :=
  Nat.beq d k.da || Nat.beq d k.db || (Nat.ble 1 d && (Nat.beq d k.o1 || Nat.beq d k.o2))

/-- The test of one key. -/
def checkKey (k : Key) : Bool :=
  Nat.ble 1 k.da && Nat.ble (k.da + 1) k.db && Nat.ble k.db 21 && Nat.ble k.dl 42 &&
  Nat.ble k.o1 21 && Nat.ble k.o2 21 && Nat.ble k.idx 9029 &&
  Nat.beq (tripleAt k.idx) (k.da + 32 * k.db + 1024 * k.dl) &&
  Nat.ble 1 k.v1 && Nat.ble 1 k.v2 && Nat.ble 1 k.v3 && Nat.ble k.v1 42 && Nat.ble k.v2 42 && Nat.ble k.v3 42 &&
  !Nat.beq k.v1 k.v2 && !Nat.beq k.v2 k.v3 && !Nat.beq k.v1 k.v3 &&
  Nat.ble k.ea 3 && Nat.ble k.eb 3 && !Nat.beq k.ea k.eb &&
  Nat.beq (edgeOrb k k.ea) k.da && Nat.beq (edgeOrb k k.eb) k.db &&
  Nat.beq ((edgeBas k k.ea + k.dl) % 43) (edgeBas k k.eb) &&
  named k (edgeOrb k 0) && named k (edgeOrb k 1) && named k (edgeOrb k 2) && named k (edgeOrb k 3)

/-! ## Evaluation in the kernel -/

theorem keyChunk0_ok : keyChunk0.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk1_ok : keyChunk1.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk2_ok : keyChunk2.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk3_ok : keyChunk3.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk4_ok : keyChunk4.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk5_ok : keyChunk5.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk6_ok : keyChunk6.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk7_ok : keyChunk7.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk8_ok : keyChunk8.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk9_ok : keyChunk9.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk10_ok : keyChunk10.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk11_ok : keyChunk11.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk12_ok : keyChunk12.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk13_ok : keyChunk13.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk14_ok : keyChunk14.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk15_ok : keyChunk15.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk16_ok : keyChunk16.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk17_ok : keyChunk17.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk18_ok : keyChunk18.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk19_ok : keyChunk19.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk20_ok : keyChunk20.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk21_ok : keyChunk21.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk22_ok : keyChunk22.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk23_ok : keyChunk23.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk24_ok : keyChunk24.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk25_ok : keyChunk25.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk26_ok : keyChunk26.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk27_ok : keyChunk27.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk28_ok : keyChunk28.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk29_ok : keyChunk29.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk30_ok : keyChunk30.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk31_ok : keyChunk31.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk32_ok : keyChunk32.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk33_ok : keyChunk33.all (fun n => checkKey (unpack n)) = true := by decide +kernel
theorem keyChunk34_ok : keyChunk34.all (fun n => checkKey (unpack n)) = true := by decide +kernel

/-- Every key passes the test. -/
theorem keys_checked : ∀ n ∈ keys, checkKey (unpack n) = true := by
  intro n hn
  simp only [keys, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact List.all_eq_true.mp keyChunk0_ok n h
  · exact List.all_eq_true.mp keyChunk1_ok n h
  · exact List.all_eq_true.mp keyChunk2_ok n h
  · exact List.all_eq_true.mp keyChunk3_ok n h
  · exact List.all_eq_true.mp keyChunk4_ok n h
  · exact List.all_eq_true.mp keyChunk5_ok n h
  · exact List.all_eq_true.mp keyChunk6_ok n h
  · exact List.all_eq_true.mp keyChunk7_ok n h
  · exact List.all_eq_true.mp keyChunk8_ok n h
  · exact List.all_eq_true.mp keyChunk9_ok n h
  · exact List.all_eq_true.mp keyChunk10_ok n h
  · exact List.all_eq_true.mp keyChunk11_ok n h
  · exact List.all_eq_true.mp keyChunk12_ok n h
  · exact List.all_eq_true.mp keyChunk13_ok n h
  · exact List.all_eq_true.mp keyChunk14_ok n h
  · exact List.all_eq_true.mp keyChunk15_ok n h
  · exact List.all_eq_true.mp keyChunk16_ok n h
  · exact List.all_eq_true.mp keyChunk17_ok n h
  · exact List.all_eq_true.mp keyChunk18_ok n h
  · exact List.all_eq_true.mp keyChunk19_ok n h
  · exact List.all_eq_true.mp keyChunk20_ok n h
  · exact List.all_eq_true.mp keyChunk21_ok n h
  · exact List.all_eq_true.mp keyChunk22_ok n h
  · exact List.all_eq_true.mp keyChunk23_ok n h
  · exact List.all_eq_true.mp keyChunk24_ok n h
  · exact List.all_eq_true.mp keyChunk25_ok n h
  · exact List.all_eq_true.mp keyChunk26_ok n h
  · exact List.all_eq_true.mp keyChunk27_ok n h
  · exact List.all_eq_true.mp keyChunk28_ok n h
  · exact List.all_eq_true.mp keyChunk29_ok n h
  · exact List.all_eq_true.mp keyChunk30_ok n h
  · exact List.all_eq_true.mp keyChunk31_ok n h
  · exact List.all_eq_true.mp keyChunk32_ok n h
  · exact List.all_eq_true.mp keyChunk33_ok n h
  · exact List.all_eq_true.mp keyChunk34_ok n h

end Cyc43
