import ErdosSzekeres.OrientationConvexity
import ErdosSzekeres.OrientationPackets
import ErdosSzekeres.OrientationObstructions
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Pairing
import Mathlib.Util.AssertNoSorry
import Std.Sat.CNF.Relabel

namespace SmallDeletion

open ErdosSzekeres Std.Sat

structure Quad (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  deriving DecidableEq

def Quad.ordered (q : Quad n) := q.a < q.b ∧ q.b < q.c ∧ q.c < q.d
instance (q : Quad n) : Decidable q.ordered := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def Quad.points (q : Quad n) : Finset (Fin n) := {q.a,q.b,q.c,q.d}

def quads (n : Nat) : List (Quad n) :=
  ((List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).flatMap fun c => (List.finRange n).map fun d => ⟨a,b,c,d⟩).filter
      (fun q => decide q.ordered)

@[simp] theorem mem_quads {q : Quad n} : q ∈ quads n ↔ q.ordered := by
  cases q
  simp [quads,List.mem_flatMap,List.mem_map,List.mem_finRange]

inductive Key (n : Nat) where
  | turn (a b c : Fin n)
  | bad (q : Quad n)
  | pair (v w : Fin n)
  deriving DecidableEq

def slots (q : Quad n) : List (Key n) :=
  [.turn q.a q.b q.c,.turn q.a q.b q.d,.turn q.a q.c q.d,.turn q.b q.c q.d,.bad q]

def valid : List Bool → Bool
  | [a,b,c,d,v] => decide (PacketValid a b c d ∧ (v = true ↔ ¬ QuadConvexSigns a b c d))
  | _ => false

def patterns : List (List Bool) :=
  (List.range 32).map fun m => (List.range 5).map fun j => m.testBit j

def forbid (keys : List α) (values : List Bool) : CNF.Clause α :=
  keys.zip (values.map (!·))

private theorem forbid_true {keys : List α} {values : List Bool} (a : α → Bool)
    (len : keys.length = values.length) (different : keys.map a ≠ values) :
    (forbid keys values).eval a = true := by
  induction keys generalizing values with
  | nil =>
    cases values <;> simp_all
  | cons k ks ih =>
    cases values with
    | nil => simp at len
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases h : a k = v
      · have tail : ks.map a ≠ vs := by simpa [h] using different
        have yes := ih len tail
        simp [forbid] at yes ⊢
        simp [yes]
      · cases hv : a k <;> cases v <;> simp_all [forbid]

def localRules (q : Quad n) : CNF (Key n) :=
  (patterns.filter (fun bs => !valid bs)).map (forbid (slots q))

private theorem local_ok {q : Quad n} {a : Key n → Bool} (yes : valid ((slots q).map a) = true) :
    (localRules q).eval a = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hc
  obtain ⟨member,invalid⟩ := List.mem_filter.mp hbs
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp member
  apply forbid_true a (by simp [slots])
  intro eq
  rw [← eq] at invalid
  simp [yes] at invalid

def avoiding (n : Nat) (v : Fin n) := (quads n).filter fun q => decide (v ∉ q.points)
def partners (v : Fin n) := (List.finRange n).filter (· != v)
def someYes (keys : List α) : CNF.Clause α := keys.map (·,true)

private theorem some_ok {keys : List α} {a : α → Bool} (yes : ∃ k ∈ keys, a k = true) :
    (someYes keys).eval a = true := by
  obtain ⟨k,hk,ok⟩ := yes
  exact List.any_eq_true.mpr ⟨(k,true),List.mem_map.mpr ⟨k,hk,rfl⟩,by simp [ok]⟩

def vertexRules (n : Nat) (v : Fin n) : CNF (Key n) :=
  someYes ((avoiding n v).map Key.bad) :: someYes ((partners v).map (Key.pair v)) ::
  ((partners v).flatMap fun w => ((avoiding n v).filter (fun q => decide (w ∉ q.points))).map
    fun q => [(Key.pair v w,false),(Key.bad q,false)])

def constraints (n : Nat) : CNF (Key n) :=
  (quads n).flatMap localRules ++ (List.finRange n).flatMap (vertexRules n)

def Key.tag : Key n → Nat
  | .turn .. => 0
  | .bad _ => 1
  | .pair .. => 2

def Key.payload : Key n → Nat
  | .turn a b c => Nat.pair (Nat.pair a b) c
  | .bad q => Nat.pair (Nat.pair q.a q.b) (Nat.pair q.c q.d)
  | .pair a b => Nat.pair a b

def Key.code (v : Key n) := 3*v.payload + v.tag

theorem code_injective {n : Nat} : Function.Injective (@Key.code n) := by
  intro a b same
  have bound (x : Key n) : x.tag < 3 := by cases x <;> simp [Key.tag]
  have ha := bound a
  have hb := bound b
  change 3*a.payload+a.tag = 3*b.payload+b.tag at same
  have tags : a.tag = b.tag := by omega
  have data : a.payload = b.payload := by omega
  rcases a with ⟨i,j,k⟩ | ⟨⟨i,j,k,l⟩⟩ | ⟨i,j⟩ <;>
    rcases b with ⟨a,b,c⟩ | ⟨⟨a,b,c,d⟩⟩ | ⟨a,b⟩ <;>
    simp_all [Key.tag,Key.payload,Nat.pair_eq_pair,Fin.ext_iff]

def numbered (F : CNF (Key n)) : CNF Nat := F.relabel Key.code

theorem unnumber {F : CNF (Key n)} (no : CNF.Unsat (numbered F)) : CNF.Unsat F :=
  (CNF.unsat_relabel_iff (fun _ _ h => code_injective h)).mp no

def without (v : Fin n) := (Finset.univ : Finset (Fin n)).erase v
def withoutPair (v w : Fin n) := (without v).erase w

noncomputable def assignment (p : Fin n → Point) : Key n → Bool := by
  classical
  exact fun
    | .turn a b c => decide (0 < orient (p a) (p b) (p c))
    | .bad q => decide (¬ ConvexPosition (q.points.image p))
    | .pair v w => decide (ConvexPosition ((withoutPair v w).image p))

theorem geometry_satisfies {n : Nat} (large : 5 ≤ n) (p : Fin n → Point)
    (hx : StrictMono (fun i => p i 0)) (gp : GeneralPosition (Finset.univ.image p))
    (one : ∀ v, ¬ ConvexPosition ((without v).image p))
    (two : ∀ v, ∃ w ≠ v, ConvexPosition ((withoutPair v w).image p)) :
    (constraints n).eval (assignment p) = true := by
  classical
  have inj : Function.Injective p := fun _ _ e => hx.injective (congrArg (fun z : Point => z 0) e)
  have turn (a b c : Fin n) (ab : a < b) (bc : b < c) : orient (p a) (p b) (p c) ≠ 0 :=
    (generalPosition_iff_orient_ne_zero _).mp gp (p a) (by simp) (p b) (by simp) (p c) (by simp)
      (fun e => ab.ne (inj e)) (fun e => (ab.trans bc).ne (inj e)) (fun e => bc.ne (inj e))
  apply List.all_eq_true.mpr
  intro cl hcl
  rcases List.mem_append.mp hcl with first | second
  · obtain ⟨q,hq,member⟩ := List.mem_flatMap.mp first
    obtain ⟨ab,bc,cd⟩ := mem_quads.mp hq
    apply List.all_eq_true.mp (local_ok (q := q) (a := assignment p) ?_) cl member
    have packet := packetValid_of_xordered (p q.a) (p q.b) (p q.c) (p q.d) (hx ab) (hx bc) (hx cd)
    have quad := convexPosition_four_iff_signs (p q.a) (p q.b) (p q.c) (p q.d)
      (turn _ _ _ ab bc) (turn _ _ _ ab (bc.trans cd)) (turn _ _ _ (ab.trans bc) cd) (turn _ _ _ bc cd)
    simp [valid,slots,assignment,Quad.points,packet,quad]
  · obtain ⟨v,_,member⟩ := List.mem_flatMap.mp second
    rcases List.mem_cons.mp member with rfl | rest
    · apply some_ok
      by_contra! missing
      apply one v
      apply convexPosition_image_of_increasing_quadruples p inj (without v)
      · simp [without,Finset.card_erase_of_mem]; omega
      intro i hi j hj k hk l hl ij jk kl
      let q : Quad n := ⟨i,j,k,l⟩
      have av : q ∈ avoiding n v := by
        apply List.mem_filter.mpr
        refine ⟨mem_quads.mpr ⟨ij,jk,kl⟩,decide_eq_true ?_⟩
        have h1 := (Finset.mem_erase.mp hi).1
        have h2 := (Finset.mem_erase.mp hj).1
        have h3 := (Finset.mem_erase.mp hk).1
        have h4 := (Finset.mem_erase.mp hl).1
        simp [q,Quad.points,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4]
      have h := missing (Key.bad q) (List.mem_map.mpr ⟨q,av,rfl⟩)
      simpa [assignment,q,Quad.points] using h
    · rcases List.mem_cons.mp rest with rfl | more
      · apply some_ok
        obtain ⟨w,ne,ok⟩ := two v
        exact ⟨.pair v w,List.mem_map.mpr ⟨w,by simp [partners,List.mem_finRange,ne],rfl⟩,by simp [assignment,ok]⟩
      · obtain ⟨w,_,mc⟩ := List.mem_flatMap.mp more
        obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mc
        obtain ⟨av,awayW⟩ := List.mem_filter.mp mq
        have awayV : v ∉ q.points := of_decide_eq_true (List.mem_filter.mp av).2
        by_cases ok : ConvexPosition ((withoutPair v w).image p)
        · have good : ConvexPosition (q.points.image p) := by
            apply ok.mono (Finset.image_subset_image ?_)
            intro x h
            exact Finset.mem_erase.mpr ⟨fun e => of_decide_eq_true awayW (e ▸ h),
              Finset.mem_erase.mpr ⟨fun e => awayV (e ▸ h),Finset.mem_univ _⟩⟩
          simp [assignment,good]
        · simp [assignment,ok]

theorem deletion {n : Nat} (large : 5 ≤ n) (no : CNF.Unsat (numbered (constraints n)))
    (p : Fin n → Point) (hx : StrictMono (fun i => p i 0)) (gp : GeneralPosition (Finset.univ.image p))
    (one : ∀ v, ¬ ConvexPosition ((without v).image p)) :
    ∃ v, ∀ w ≠ v, ¬ ConvexPosition ((withoutPair v w).image p) := by
  classical
  by_contra! all
  have yes := geometry_satisfies large p hx gp one all
  have wrong := unnumber no (assignment p)
  simp [yes] at wrong

end SmallDeletion

assert_no_sorry SmallDeletion.unnumber
assert_no_sorry SmallDeletion.geometry_satisfies
assert_no_sorry SmallDeletion.deletion
#print axioms SmallDeletion.unnumber
#print axioms SmallDeletion.geometry_satisfies
#print axioms SmallDeletion.deletion

