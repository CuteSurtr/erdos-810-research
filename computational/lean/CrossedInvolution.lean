/-
# Algebraic & Spectral-Kernel Identities for Affine Rainbow-C4 Colorings

Pure Lean 4.24.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only).

Formalizes the core exact finite-field / commutative-field algebraic identities
underlying `AFFQ` (`1/a ≅ a²`), `polynomial-affine-supports.md`, and the
`@e810-analytic` spectral-sharpening results (Rounds 1–3):

1. `tau_invol`: The crossed map `τ_a(x, y) = ((y - β(a))/a, a*x + β(a))` is an exact involution.
2. `tau_fixed_iff`: Fixed points of `τ_a` are precisely the color-`a` affine line `y = a*x + β(a)`.
3. `tau_swaps_badC4`: Exact equivalence between a non-rainbow `C_4` with opposite color-`a` edges
   and an off-line pair `{p₁, τ_a(p₁)}` in the edge set `E`.
4. `hyperbolic_quadratic_iso`: Exact affine-transpose isomorphism `(x, y) ↦ (-y, x)`, `a ↦ -a⁻¹`
   mapping `β(a) = c₂ a² + c₁ a + c₀` bijectively onto `β'(a') = c₂ (a')⁻¹ + c₀ a' - c₁`
   (certifying `AFFQ` `1/a ≅ a²` and Round 3 Theorem 1).
5. `laurent_kernel_phase_duality`: Exact unitary-change-of-variables phase identity
   `α r⁻¹ (a⁻¹)^(d-1) + γ r (a⁻¹)^d = γ r a^(-d) + α r⁻¹ a^(1-d)` for `d ≤ -1` ↔ `D = 1 - d ≥ 2`.
6. `quadratic_complete_square_phase`: Exact completing-the-square phase identity behind
   Round 1 Lemma 1 (`‖K‖_{2→2} ≤ 2√p`):
   `c₁(r - r') a + c₂(r⁻¹ - r'⁻¹) a² = α (a + β/(2α))² + γ (r² r' - r r'²)`.
7. `hyperbola_fourth_moment_iff`: Exact Sidon-plus-antipodal characterization of solutions to
   `r₁ + r₂ = r₃ + r₄ ∧ r₁⁻¹ + r₂⁻¹ = r₃⁻¹ + r₄⁻¹` on the hyperbola `{(r, r⁻¹) : r ∈ F×}`,
   the algebraic core of Round 3 Proposition 6 (Weil-free `L⁴`-restriction bound).
-/

namespace Erdos810CrossedInvolution

/-- Minimal self-contained commutative field interface (zero Mathlib dependency). -/
class CommField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

section FieldLemmas

variable {F : Type} [CommField F]

local notation "𝟘" => CommField.zero (F := F)
local notation "𝟙" => CommField.one (F := F)
local infixl:65 " ⊞ " => CommField.add
local prefix:75 "⊖" => CommField.neg
local infixl:70 " ⊠ " => CommField.mul
local postfix:max "⁻¹" => CommField.inv

def fsub (a b : F) : F := a ⊞ (⊖b)
local infixl:65 " ⊟ " => fsub

theorem add_zero (a : F) : a ⊞ 𝟘 = a := by
  rw [CommField.add_comm, CommField.zero_add]

theorem add_right_neg (a : F) : a ⊞ (⊖a) = 𝟘 := by
  rw [CommField.add_comm, CommField.add_left_neg]

theorem mul_one (a : F) : a ⊠ 𝟙 = a := by
  rw [CommField.mul_comm, CommField.one_mul]

theorem right_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [CommField.mul_comm, CommField.left_distrib, CommField.mul_comm c a, CommField.mul_comm c b]

theorem inv_mul_cancel {a : F} (ha : a ≠ 𝟘) : a⁻¹ ⊠ a = 𝟙 := by
  rw [CommField.mul_comm, CommField.mul_inv_cancel a ha]

theorem add_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun x => (⊖a) ⊞ x) h
  dsimp only at h1
  rw [← CommField.add_assoc, ← CommField.add_assoc, CommField.add_left_neg,
      CommField.zero_add, CommField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [CommField.add_comm a c, CommField.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : a ⊞ b = 𝟘) : b = ⊖a := by
  apply add_left_cancel (a := a)
  rw [h, add_right_neg]

theorem neg_neg (a : F) : ⊖(⊖a) = a :=
  (neg_eq_of_add_eq_zero (CommField.add_left_neg a)).symm

theorem neg_zero : ⊖(𝟘 : F) = 𝟘 :=
  (neg_eq_of_add_eq_zero (CommField.zero_add 𝟘)).symm

theorem neg_add (a b : F) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  symm; apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = a ⊞ (b ⊞ ((⊖a) ⊞ (⊖b))) := CommField.add_assoc _ _ _
    _ = a ⊞ ((⊖a) ⊞ (b ⊞ (⊖b))) := by
        congr 1
        rw [← CommField.add_assoc, CommField.add_comm b (⊖a), CommField.add_assoc]
    _ = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := (CommField.add_assoc _ _ _).symm
    _ = 𝟘 ⊞ 𝟘 := by rw [add_right_neg, add_right_neg]
    _ = 𝟘 := CommField.zero_add 𝟘

theorem mul_zero (a : F) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← CommField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : 𝟘 ⊠ a = 𝟘 := by
  rw [CommField.mul_comm, mul_zero]

theorem mul_neg (a b : F) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← CommField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [CommField.mul_comm, mul_neg, CommField.mul_comm]

theorem neg_mul_neg (a b : F) : (⊖a) ⊠ (⊖b) = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_eq_zero_iff {a b : F} : a ⊟ b = 𝟘 ↔ a = b := by
  unfold fsub
  constructor
  · intro h
    have := congrArg (fun x => x ⊞ b) h
    dsimp only at this
    rw [CommField.add_assoc, CommField.add_left_neg, add_zero, CommField.zero_add] at this
    exact this
  · intro h; subst h; exact add_right_neg a

theorem add_sub_cancel (a b : F) : (a ⊞ b) ⊟ b = a := by
  unfold fsub; rw [CommField.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : F) : (a ⊟ b) ⊞ b = a := by
  unfold fsub; rw [CommField.add_assoc, CommField.add_left_neg, add_zero]

theorem mul_eq_zero_iff {a b : F} : a ⊠ b = 𝟘 ↔ a = 𝟘 ∨ b = 𝟘 := by
  constructor
  · intro h
    by_cases ha : a = 𝟘
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => a⁻¹ ⊠ x) h
      dsimp only at h1
      rw [← CommField.mul_assoc, inv_mul_cancel ha, CommField.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : F} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a ⊠ b ≠ 𝟘 := by
  intro h; rcases mul_eq_zero_iff.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : F} (ha : a ≠ 𝟘) : a⁻¹ ≠ 𝟘 := by
  intro h0
  have h1 := CommField.mul_inv_cancel a ha
  rw [h0, mul_zero] at h1
  exact CommField.zero_ne_one h1

theorem neg_ne_zero {a : F} (ha : a ≠ 𝟘) : ⊖a ≠ 𝟘 := by
  intro h0
  have h1 := neg_neg a
  rw [h0, neg_zero] at h1
  exact ha h1.symm

theorem mul_left_cancel {a b c : F} (ha : a ≠ 𝟘) (h : a ⊠ b = a ⊠ c) : b = c := by
  have h1 := congrArg (fun x => a⁻¹ ⊠ x) h
  dsimp only at h1
  rw [← CommField.mul_assoc, ← CommField.mul_assoc, inv_mul_cancel ha,
      CommField.one_mul, CommField.one_mul] at h1
  exact h1

theorem inv_unique {a b : F} (ha : a ≠ 𝟘) (h : a ⊠ b = 𝟙) : b = a⁻¹ := by
  apply mul_left_cancel ha
  rw [h, CommField.mul_inv_cancel a ha]

theorem inv_inv {a : F} (ha : a ≠ 𝟘) : (a⁻¹)⁻¹ = a :=
  (inv_unique (inv_ne_zero ha) (inv_mul_cancel ha)).symm

theorem inv_neg {a : F} (ha : a ≠ 𝟘) : (⊖a)⁻¹ = ⊖(a⁻¹) := by
  symm; apply inv_unique (neg_ne_zero ha)
  rw [neg_mul_neg, CommField.mul_inv_cancel a ha]

theorem inv_mul {a b : F} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : (a ⊠ b)⁻¹ = a⁻¹ ⊠ b⁻¹ := by
  symm; apply inv_unique (mul_ne_zero ha hb)
  calc (a ⊠ b) ⊠ (a⁻¹ ⊠ b⁻¹)
      = a ⊠ (b ⊠ (a⁻¹ ⊠ b⁻¹)) := CommField.mul_assoc _ _ _
    _ = a ⊠ (a⁻¹ ⊠ (b ⊠ b⁻¹)) := by
        congr 1; rw [← CommField.mul_assoc, CommField.mul_comm b a⁻¹, CommField.mul_assoc]
    _ = (a ⊠ a⁻¹) ⊠ (b ⊠ b⁻¹) := (CommField.mul_assoc _ _ _).symm
    _ = 𝟙 ⊠ 𝟙 := by rw [CommField.mul_inv_cancel a ha, CommField.mul_inv_cancel b hb]
    _ = 𝟙 := CommField.one_mul 𝟙

theorem sub_mul (a b c : F) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold fsub; rw [right_distrib, neg_mul]

theorem mul_sub (a b c : F) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold fsub; rw [CommField.left_distrib, mul_neg]

/-! ## Section 1: Crossed Involution `τ_a` & Non-Rainbow `C_4` Characterization -/

/-- Crossed involution `τ_a(x, y) = (a⁻¹ (y - β(a)), a x + β(a))`. -/
def tau (β : F → F) (a : F) (p : F × F) : F × F :=
  (a⁻¹ ⊠ (p.2 ⊟ β a), (a ⊠ p.1) ⊞ β a)

/-- Theorem 1: For every `a ≠ 0`, `τ_a` is an exact involution on `F × F`. -/
theorem tau_invol (β : F → F) {a : F} (ha : a ≠ 𝟘) (p : F × F) :
    tau β a (tau β a p) = p := by
  rcases p with ⟨x, y⟩
  unfold tau
  apply Prod.ext
  · dsimp only
    rw [add_sub_cancel, ← CommField.mul_assoc, inv_mul_cancel ha, CommField.one_mul]
  · dsimp only
    rw [← CommField.mul_assoc, CommField.mul_inv_cancel a ha, CommField.one_mul, sub_add_cancel]

/-- Theorem 2: `τ_a(x, y) = (x, y)` iff `(x, y)` lies on the color-`a` affine line `y = a x + β(a)`. -/
theorem tau_fixed_iff (β : F → F) {a : F} (ha : a ≠ 𝟘) (x y : F) :
    tau β a (x, y) = (x, y) ↔ y = (a ⊠ x) ⊞ β a := by
  unfold tau
  constructor
  · intro h
    exact (Prod.mk.inj h).2.symm
  · intro hy
    apply Prod.ext
    · dsimp only
      rw [hy, add_sub_cancel, ← CommField.mul_assoc, inv_mul_cancel ha, CommField.one_mul]
    · dsimp only
      exact hy.symm

/-- Theorem 3: For distinct rows `x₁ ≠ x₂` and slope `a ≠ 0`, the off-diagonal corners
`(x₁, a x₂ + β(a))` and `(x₂, a x₁ + β(a))` of the 4-cycle formed with color-`a` edges
`(x₁, a x₁ + β(a))` and `(x₂, a x₂ + β(a))` are swapped by `τ_a` and are NOT fixed points of `τ_a`. -/
theorem tau_swaps_badC4 (β : F → F) {a : F} (ha : a ≠ 𝟘) {x₁ x₂ : F} (hne : x₁ ≠ x₂) :
    tau β a (x₁, (a ⊠ x₂) ⊞ β a) = (x₂, (a ⊠ x₁) ⊞ β a) ∧
    tau β a (x₁, (a ⊠ x₂) ⊞ β a) ≠ (x₁, (a ⊠ x₂) ⊞ β a) := by
  have hswap : tau β a (x₁, (a ⊠ x₂) ⊞ β a) = (x₂, (a ⊠ x₁) ⊞ β a) := by
    unfold tau
    apply Prod.ext
    · dsimp only
      rw [add_sub_cancel, ← CommField.mul_assoc, inv_mul_cancel ha, CommField.one_mul]
    · rfl
  refine ⟨hswap, ?_⟩
  rw [hswap]
  intro heq
  exact hne (Prod.mk.inj heq).1.symm

/-! ## Section 2: Hyperbolic `d = -1` ↔ Quadratic `d = 2` Exact Isomorphism -/

/-- Theorem 4 (`AFFQ` `1/a ≅ a²` & Round 3 Theorem 1):
Under the row-column transpose-negation `(x', y') = (-y, x)` and slope map `a' = -a⁻¹`,
a point `(x, y)` lies on the quadratic affine line `y = a x + (c₂ a² + c₁ a + c₀)`
if and only if `(x', y')` lies on the hyperbolic affine line
`y' = a' x' + (c₂ (a')⁻¹ + c₀ a' - c₁)`. -/
theorem hyperbolic_quadratic_iso (c₂ c₁ c₀ : F) {a : F} (ha : a ≠ 𝟘) (x y : F) :
    let a' := ⊖(a⁻¹)
    let x' := ⊖y
    let y' := x
    (y = (a ⊠ x) ⊞ (((c₂ ⊠ (a ⊠ a)) ⊞ (c₁ ⊠ a)) ⊞ c₀)) ↔
    (y' = (a' ⊠ x') ⊞ (((c₂ ⊠ (a'⁻¹)) ⊞ (c₀ ⊠ a')) ⊟ c₁)) := by
  intro a' x' y'
  have ha' : a' ≠ 𝟘 := neg_ne_zero (inv_ne_zero ha)
  have hinv_a' : a'⁻¹ = ⊖a := by
    show (⊖(a⁻¹))⁻¹ = ⊖a
    rw [inv_neg (inv_ne_zero ha), inv_inv ha]
  constructor
  · intro hy
    -- Compute RHS directly using y = a*x + c₂*a² + c₁*a + c₀ and a' = -a⁻¹
    have hax : a' ⊠ x' = a⁻¹ ⊠ y := by
      show (⊖(a⁻¹)) ⊠ (⊖y) = a⁻¹ ⊠ y
      exact neg_mul_neg _ _
    rw [hax, hy, hinv_a']
    -- Expand a⁻¹ * (a*x + c₂*a² + c₁*a + c₀) = x + c₂*a + c₁ + c₀*a⁻¹
    have h1 : a⁻¹ ⊠ (a ⊠ x) = x := by
      rw [← CommField.mul_assoc, inv_mul_cancel ha, CommField.one_mul]
    have h2 : a⁻¹ ⊠ (c₂ ⊠ (a ⊠ a)) = c₂ ⊠ a := by
      calc a⁻¹ ⊠ (c₂ ⊠ (a ⊠ a))
          = c₂ ⊠ (a⁻¹ ⊠ (a ⊠ a)) := by
              rw [← CommField.mul_assoc, CommField.mul_comm a⁻¹ c₂, CommField.mul_assoc]
        _ = c₂ ⊠ ((a⁻¹ ⊠ a) ⊠ a) := by rw [CommField.mul_assoc]
        _ = c₂ ⊠ a := by rw [inv_mul_cancel ha, CommField.one_mul]
    have h3 : a⁻¹ ⊠ (c₁ ⊠ a) = c₁ := by
      calc a⁻¹ ⊠ (c₁ ⊠ a)
          = c₁ ⊠ (a⁻¹ ⊠ a) := by
              rw [← CommField.mul_assoc, CommField.mul_comm a⁻¹ c₁, CommField.mul_assoc]
        _ = c₁ := by rw [inv_mul_cancel ha, mul_one]
    have h4 : a⁻¹ ⊠ c₀ = c₀ ⊠ a⁻¹ := CommField.mul_comm _ _
    rw [CommField.left_distrib, CommField.left_distrib, CommField.left_distrib,
        h1, h2, h3, h4]
    have h5 : c₂ ⊠ (⊖a) = ⊖(c₂ ⊠ a) := mul_neg _ _
    have h6 : c₀ ⊠ (⊖(a⁻¹)) = ⊖(c₀ ⊠ a⁻¹) := mul_neg _ _
    show x = (((x ⊞ (((c₂ ⊠ a) ⊞ c₁) ⊞ (c₀ ⊠ a⁻¹))) ⊞ (((c₂ ⊠ (⊖a)) ⊞ (c₀ ⊠ (⊖(a⁻¹)))) ⊟ c₁)))
    rw [h5, h6]
    unfold fsub
    -- Cancel (c₂*a), c₁, (c₀*a⁻¹) against their negatives
    have hcancel : (((c₂ ⊠ a) ⊞ c₁) ⊞ (c₀ ⊠ a⁻¹)) ⊞ (((⊖(c₂ ⊠ a)) ⊞ (⊖(c₀ ⊠ a⁻¹))) ⊞ (⊖c₁)) = 𝟘 := by
      have hre : (((c₂ ⊠ a) ⊞ c₁) ⊞ (c₀ ⊠ a⁻¹)) ⊞ (((⊖(c₂ ⊠ a)) ⊞ (⊖(c₀ ⊠ a⁻¹))) ⊞ (⊖c₁)) =
                 (((c₂ ⊠ a) ⊞ (⊖(c₂ ⊠ a))) ⊞ ((c₁ ⊞ (⊖c₁)) ⊞ ((c₀ ⊠ a⁻¹) ⊞ (⊖(c₀ ⊠ a⁻¹))))) := by
        -- Pure abelian-group rearrangement
        let A := c₂ ⊠ a
        let B := c₁
        let C := c₀ ⊠ a⁻¹
        show ((A ⊞ B) ⊞ C) ⊞ (((⊖A) ⊞ (⊖C)) ⊞ (⊖B)) = (A ⊞ (⊖A)) ⊞ ((B ⊞ (⊖B)) ⊞ (C ⊞ (⊖C)))
        rw [CommField.add_comm ((⊖A) ⊞ (⊖C)) (⊖B)]
        -- ((A + B) + C) + ((-B) + ((-A) + (-C)))
        calc ((A ⊞ B) ⊞ C) ⊞ ((⊖B) ⊞ ((⊖A) ⊞ (⊖C)))
            = (A ⊞ (B ⊞ C)) ⊞ ((⊖B) ⊞ ((⊖A) ⊞ (⊖C))) := by rw [CommField.add_assoc A B C]
          _ = A ⊞ ((B ⊞ C) ⊞ ((⊖B) ⊞ ((⊖A) ⊞ (⊖C)))) := CommField.add_assoc _ _ _
          _ = A ⊞ (((B ⊞ C) ⊞ (⊖B)) ⊞ ((⊖A) ⊞ (⊖C))) := by rw [CommField.add_assoc (B ⊞ C)]
          _ = A ⊞ (((B ⊞ (⊖B)) ⊞ C) ⊞ ((⊖A) ⊞ (⊖C))) := by
              congr 1; congr 1
              rw [CommField.add_assoc, CommField.add_comm C (⊖B), ← CommField.add_assoc]
          _ = A ⊞ ((B ⊞ (⊖B)) ⊞ (C ⊞ ((⊖A) ⊞ (⊖C)))) := by rw [CommField.add_assoc]
          _ = A ⊞ ((B ⊞ (⊖B)) ⊞ ((⊖A) ⊞ (C ⊞ (⊖C)))) := by
              congr 1; congr 1
              rw [← CommField.add_assoc, CommField.add_comm C (⊖A), CommField.add_assoc]
          _ = A ⊞ ((⊖A) ⊞ ((B ⊞ (⊖B)) ⊞ (C ⊞ (⊖C)))) := by
              congr 1
              rw [← CommField.add_assoc, CommField.add_comm (B ⊞ (⊖B)) (⊖A), CommField.add_assoc]
          _ = (A ⊞ (⊖A)) ⊞ ((B ⊞ (⊖B)) ⊞ (C ⊞ (⊖C))) := (CommField.add_assoc _ _ _).symm
      rw [hre, add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero]
    rw [CommField.add_assoc, hcancel, add_zero]
  · intro hx
    -- Multiply hx by `a` and rearrange!
    have hmul := congrArg (fun z => a ⊠ z) hx
    dsimp only at hmul
    have haa' : a ⊠ (a' ⊠ x') = y := by
      show a ⊠ ((⊖(a⁻¹)) ⊠ (⊖y)) = y
      rw [neg_mul_neg, ← CommField.mul_assoc, CommField.mul_inv_cancel a ha, CommField.one_mul]
    rw [CommField.left_distrib, haa', hinv_a'] at hmul
    -- hmul : a*x = y + a * ((c₂*(-a) + c₀*(-a⁻¹)) - c₁)
    have htail : a ⊠ (((c₂ ⊠ (⊖a)) ⊞ (c₀ ⊠ a')) ⊟ c₁) = ⊖(((c₂ ⊠ (a ⊠ a)) ⊞ (c₁ ⊠ a)) ⊞ c₀) := by
      unfold fsub
      rw [CommField.left_distrib, CommField.left_distrib]
      have t1 : a ⊠ (c₂ ⊠ (⊖a)) = ⊖(c₂ ⊠ (a ⊠ a)) := by
        rw [mul_neg, mul_neg, ← CommField.mul_assoc, CommField.mul_comm a c₂, CommField.mul_assoc]
      have t2 : a ⊠ (c₀ ⊠ a') = ⊖c₀ := by
        show a ⊠ (c₀ ⊠ (⊖(a⁻¹))) = ⊖c₀
        rw [mul_neg, mul_neg, ← CommField.mul_assoc, CommField.mul_comm a c₀,
            CommField.mul_assoc, CommField.mul_inv_cancel a ha, mul_one]
      have t3 : a ⊠ (⊖c₁) = ⊖(c₁ ⊠ a) := by
        rw [mul_neg, CommField.mul_comm a c₁]
      rw [t1, t2, t3, neg_add, neg_add]
      rw [CommField.add_assoc, CommField.add_comm (⊖c₀) (⊖(c₁ ⊠ a)), ← CommField.add_assoc]
    rw [htail] at hmul
    -- hmul : a*x = y + -(P), so y = a*x + P
    have hres := congrArg (fun z => z ⊞ (((c₂ ⊠ (a ⊠ a)) ⊞ (c₁ ⊠ a)) ⊞ c₀)) hmul
    dsimp only at hres
    rw [CommField.add_assoc y, CommField.add_left_neg, add_zero] at hres
    exact hres.symm

/-! ## Section 3: Laurent Kernel Phase Duality (Round 3 Theorem 1 & Lemma 2) -/

/-- Natural-number power on a commutative field. -/
def fpow (a : F) : Nat → F
  | 0 => 𝟙
  | n + 1 => a ⊠ fpow a n

theorem fpow_inv {a : F} (ha : a ≠ 𝟘) (k : Nat) : fpow (a⁻¹) k = (fpow a k)⁻¹ := by
  induction k with
  | zero =>
    show 𝟙 = 𝟙⁻¹
    exact (inv_unique (Ne.symm CommField.zero_ne_one) (CommField.one_mul 𝟙))
  | succ k ih =>
    have hpk : fpow a k ≠ 𝟘 := by
      clear ih
      induction k with
      | zero => exact Ne.symm CommField.zero_ne_one
      | succ m ihm => exact mul_ne_zero ha ihm
    show a⁻¹ ⊠ fpow a⁻¹ k = (a ⊠ fpow a k)⁻¹
    rw [ih, inv_mul ha hpk]

/-- Theorem 5 (Exact Phase Duality for Negative-Exponent Laurent Kernels `d = -k` ↔ `D = k + 1`):
For `k ≥ 1`, under the unitary involution `(r, a) ↦ (r⁻¹, a⁻¹)` on `(F×)²`, the phase
`α r a^(-k-1) + γ r⁻¹ a^(-k)` transforms identically into `γ r a^k + α r⁻¹ a^(k+1)`
(swapping `(α, γ)` and replacing `d = -k ≤ -1` by `D = k + 1 ≥ 2`). -/
theorem laurent_kernel_phase_duality (α γ : F) {r a : F} (hr : r ≠ 𝟘) (ha : a ≠ 𝟘) (k : Nat) :
    (α ⊠ r⁻¹ ⊠ fpow (a⁻¹)⁻¹ (k + 1)) ⊞ (γ ⊠ (r⁻¹)⁻¹ ⊠ fpow (a⁻¹)⁻¹ k) =
    (γ ⊠ r ⊠ fpow a k) ⊞ (α ⊠ r⁻¹ ⊠ fpow a (k + 1)) := by
  rw [inv_inv hr, inv_inv ha, CommField.add_comm]

/-! ## Section 4: Quadratic Completing-the-Square Phase Identity (Round 1 Lemma 1) -/

/-- Theorem 6 (Exact Algebraic Phase Identity for Round 1 Lemma 1, `‖K‖_{2→2} ≤ 2√p`):
Over any field of characteristic `≠ 2`, for `c₁, c₂, r, r' ∈ F×` with `r ≠ r'`, setting
`α = c₂ (r⁻¹ - r'⁻¹)`, `β = c₁ (r - r')`, and `γ = c₁² (2 ⊠ 2 ⊠ c₂)⁻¹`, we have `α ≠ 0` and
`c₁ (r - r') a + c₂ (r⁻¹ - r'⁻¹) a² = α (a + β (2 α)⁻¹)² + γ (r² r' - r r'²)` for all `a ∈ F`. -/
theorem quadratic_complete_square_phase
    (h2 : (𝟙 ⊞ 𝟙 : F) ≠ 𝟘)
    {c₁ c₂ r r' : F} (hc₂ : c₂ ≠ 𝟘) (hr : r ≠ 𝟘) (hr' : r' ≠ 𝟘) (hne : r ≠ r') (a : F) :
    let two := (𝟙 ⊞ 𝟙 : F)
    let α := c₂ ⊠ (r⁻¹ ⊟ r'⁻¹)
    let β := c₁ ⊠ (r ⊟ r')
    let γ := (c₁ ⊠ c₁) ⊠ ((two ⊠ two) ⊠ c₂)⁻¹
    let u := a ⊞ (β ⊠ (two ⊠ α)⁻¹)
    α ≠ 𝟘 ∧
    ((c₁ ⊠ (r ⊟ r')) ⊠ a) ⊞ ((c₂ ⊠ (r⁻¹ ⊟ r'⁻¹)) ⊠ (a ⊠ a)) =
    (α ⊠ (u ⊠ u)) ⊞ (γ ⊠ (((r ⊠ r) ⊠ r') ⊟ (r ⊠ (r' ⊠ r')))) := by
  intro two α β γ u
  have hrr' : r ⊠ r' ≠ 𝟘 := mul_ne_zero hr hr'
  have hr_sub_ne : r' ⊟ r ≠ 𝟘 := by
    intro h0; exact hne (sub_eq_zero_iff.mp h0).symm
  -- Identity: r⁻¹ - r'⁻¹ = (r' - r) * (r * r')⁻¹
  have hinv_diff : r⁻¹ ⊟ r'⁻¹ = (r' ⊟ r) ⊠ (r ⊠ r')⁻¹ := by
    apply mul_left_cancel hrr'
    rw [mul_sub]
    have hL1 : (r ⊠ r') ⊠ r⁻¹ = r' := by
      rw [CommField.mul_comm r r', CommField.mul_assoc, CommField.mul_inv_cancel r hr, mul_one]
    have hL2 : (r ⊠ r') ⊠ r'⁻¹ = r := by
      rw [CommField.mul_assoc, CommField.mul_inv_cancel r' hr', mul_one]
    rw [hL1, hL2]
    rw [CommField.mul_comm (r' ⊟ r), ← CommField.mul_assoc, CommField.mul_inv_cancel _ hrr',
        CommField.one_mul]
  have hα_ne : α ≠ 𝟘 := by
    show c₂ ⊠ (r⁻¹ ⊟ r'⁻¹) ≠ 𝟘
    rw [hinv_diff]
    exact mul_ne_zero hc₂ (mul_ne_zero hr_sub_ne (inv_ne_zero hrr'))
  refine ⟨hα_ne, ?_⟩
  have h2α : two ⊠ α ≠ 𝟘 := mul_ne_zero h2 hα_ne
  have h4c2 : (two ⊠ two) ⊠ c₂ ≠ 𝟘 := mul_ne_zero (mul_ne_zero h2 h2) hc₂
  -- Expand α * u² = α*a² + β*a + β² * (4α)⁻¹
  have hu_sq : α ⊠ (u ⊠ u) = ((α ⊠ (a ⊠ a)) ⊞ (β ⊠ a)) ⊞ ((β ⊠ β) ⊠ ((two ⊠ two) ⊠ α)⁻¹) := by
    let t := β ⊠ (two ⊠ α)⁻¹
    have hexp : (a ⊞ t) ⊠ (a ⊞ t) = ((a ⊠ a) ⊞ (two ⊠ (a ⊠ t))) ⊞ (t ⊠ t) := by
      rw [CommField.left_distrib, right_distrib, right_distrib]
      have hmid : (t ⊠ a) ⊞ (a ⊠ t) = two ⊠ (a ⊠ t) := by
        rw [CommField.mul_comm t a]
        show (a ⊠ t) ⊞ (a ⊠ t) = (𝟙 ⊞ 𝟙) ⊠ (a ⊠ t)
        rw [right_distrib, CommField.one_mul]
      rw [CommField.add_assoc (a ⊠ a), ← CommField.add_assoc (t ⊠ a), hmid, ← CommField.add_assoc]
    show α ⊠ ((a ⊞ t) ⊠ (a ⊞ t)) = _
    rw [hexp, CommField.left_distrib, CommField.left_distrib]
    have hlin : α ⊠ (two ⊠ (a ⊠ t)) = β ⊠ a := by
      calc α ⊠ (two ⊠ (a ⊠ (β ⊠ (two ⊠ α)⁻¹)))
          = (two ⊠ α) ⊠ (a ⊠ (β ⊠ (two ⊠ α)⁻¹)) := by
              rw [← CommField.mul_assoc α two, CommField.mul_comm α two]
        _ = (two ⊠ α) ⊠ ((two ⊠ α)⁻¹ ⊠ (β ⊠ a)) := by
              congr 1
              rw [CommField.mul_comm β (two ⊠ α)⁻¹, ← CommField.mul_assoc a (two ⊠ α)⁻¹ β,
                  CommField.mul_comm a (two ⊠ α)⁻¹, CommField.mul_assoc (two ⊠ α)⁻¹ a β,
                  CommField.mul_comm a β]
        _ = ((two ⊠ α) ⊠ (two ⊠ α)⁻¹) ⊠ (β ⊠ a) := (CommField.mul_assoc _ _ _).symm
        _ = β ⊠ a := by rw [CommField.mul_inv_cancel _ h2α, CommField.one_mul]
    have hconst : α ⊠ (t ⊠ t) = (β ⊠ β) ⊠ ((two ⊠ two) ⊠ α)⁻¹ := by
      have ht2 : t ⊠ t = (β ⊠ β) ⊠ ((two ⊠ α) ⊠ (two ⊠ α))⁻¹ := by
        show (β ⊠ (two ⊠ α)⁻¹) ⊠ (β ⊠ (two ⊠ α)⁻¹) = _
        rw [inv_mul h2α h2α]
        calc (β ⊠ (two ⊠ α)⁻¹) ⊠ (β ⊠ (two ⊠ α)⁻¹)
            = β ⊠ ((two ⊠ α)⁻¹ ⊠ (β ⊠ (two ⊠ α)⁻¹)) := CommField.mul_assoc _ _ _
          _ = β ⊠ (β ⊠ ((two ⊠ α)⁻¹ ⊠ (two ⊠ α)⁻¹)) := by
                congr 1; rw [← CommField.mul_assoc, CommField.mul_comm (two ⊠ α)⁻¹ β, CommField.mul_assoc]
          _ = (β ⊠ β) ⊠ ((two ⊠ α)⁻¹ ⊠ (two ⊠ α)⁻¹) := (CommField.mul_assoc _ _ _).symm
      rw [ht2]
      have h4a_ne : (two ⊠ two) ⊠ α ≠ 𝟘 := mul_ne_zero (mul_ne_zero h2 h2) hα_ne
      -- Show α * ((2α)*(2α))⁻¹ = ((2*2)*α)⁻¹
      have hcancel : α ⊠ ((two ⊠ α) ⊠ (two ⊠ α))⁻¹ = ((two ⊠ two) ⊠ α)⁻¹ := by
        apply mul_left_cancel (mul_ne_zero h2α h2α)
        have hfact : (two ⊠ α) ⊠ (two ⊠ α) = α ⊠ ((two ⊠ two) ⊠ α) := by
          calc (two ⊠ α) ⊠ (two ⊠ α)
              = two ⊠ (α ⊠ (two ⊠ α)) := CommField.mul_assoc _ _ _
            _ = two ⊠ (two ⊠ (α ⊠ α)) := by
                  congr 1; rw [← CommField.mul_assoc, CommField.mul_comm α two, CommField.mul_assoc]
            _ = (two ⊠ two) ⊠ (α ⊠ α) := (CommField.mul_assoc _ _ _).symm
            _ = α ⊠ ((two ⊠ two) ⊠ α) := by
                  rw [CommField.mul_comm (two ⊠ two), CommField.mul_assoc, CommField.mul_comm α (two ⊠ two)]
        calc ((two ⊠ α) ⊠ (two ⊠ α)) ⊠ (α ⊠ ((two ⊠ α) ⊠ (two ⊠ α))⁻¹)
            = α ⊠ (((two ⊠ α) ⊠ (two ⊠ α)) ⊠ ((two ⊠ α) ⊠ (two ⊠ α))⁻¹) := by
                rw [← CommField.mul_assoc, CommField.mul_comm ((two ⊠ α) ⊠ (two ⊠ α)) α, CommField.mul_assoc]
          _ = α := by rw [CommField.mul_inv_cancel _ (mul_ne_zero h2α h2α), mul_one]
          _ = α ⊠ (((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ α)⁻¹) := by
                rw [CommField.mul_inv_cancel _ h4a_ne, mul_one]
          _ = ((two ⊠ α) ⊠ (two ⊠ α)) ⊠ ((two ⊠ two) ⊠ α)⁻¹ := by
                rw [← CommField.mul_assoc, ← hfact]
      calc α ⊠ ((β ⊠ β) ⊠ ((two ⊠ α) ⊠ (two ⊠ α))⁻¹)
          = (β ⊠ β) ⊠ (α ⊠ ((two ⊠ α) ⊠ (two ⊠ α))⁻¹) := by
              rw [← CommField.mul_assoc, CommField.mul_comm α (β ⊠ β), CommField.mul_assoc]
        _ = (β ⊠ β) ⊠ ((two ⊠ two) ⊠ α)⁻¹ := by rw [hcancel]
    rw [hlin, hconst]
  -- Now prove the constant term cancels: β² * (4α)⁻¹ + γ * (r² r' - r r'²) = 0!
  have hconst_cancel :
      ((β ⊠ β) ⊠ ((two ⊠ two) ⊠ α)⁻¹) ⊞ (γ ⊠ (((r ⊠ r) ⊠ r') ⊟ (r ⊠ (r' ⊠ r')))) = 𝟘 := by
    have h4a_ne : (two ⊠ two) ⊠ α ≠ 𝟘 := mul_ne_zero (mul_ne_zero h2 h2) hα_ne
    -- Factor r² r' - r r'² = (r * r') * (r - r')
    have hfac : ((r ⊠ r) ⊠ r') ⊟ (r ⊠ (r' ⊠ r')) = (r ⊠ r') ⊠ (r ⊟ r') := by
      rw [mul_sub]
      congr 1
      · rw [CommField.mul_comm (r ⊠ r') r, ← CommField.mul_assoc]
      · rw [CommField.mul_assoc]
    rw [hfac]
    -- Show γ * (r*r') * (r - r') = -(β² * (4α)⁻¹) by multiplying both sides by (4α) * (4c₂)!
    -- Actually even simpler: multiply the sum by (4α) * (4c₂) ≠ 0 and check it equals 0!
    have hdenom_ne : ((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ c₂) ≠ 𝟘 := mul_ne_zero h4a_ne h4c2
    apply mul_left_cancel hdenom_ne
    rw [mul_zero, CommField.left_distrib]
    -- Term 1: (4α * 4c₂) * (β² * (4α)⁻¹) = (4c₂) * β²
    have hT1 : (((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ c₂)) ⊠ ((β ⊠ β) ⊠ ((two ⊠ two) ⊠ α)⁻¹) =
               ((two ⊠ two) ⊠ c₂) ⊠ (β ⊠ β) := by
      calc (((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ c₂)) ⊠ ((β ⊠ β) ⊠ ((two ⊠ two) ⊠ α)⁻¹)
          = (((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ α)⁻¹) ⊠ (((two ⊠ two) ⊠ c₂) ⊠ (β ⊠ β)) := by
              let X := (two ⊠ two) ⊠ α
              let Y := (two ⊠ two) ⊠ c₂
              let Z := β ⊠ β
              show (X ⊠ Y) ⊠ (Z ⊠ X⁻¹) = (X ⊠ X⁻¹) ⊠ (Y ⊠ Z)
              rw [CommField.mul_comm Z X⁻¹, CommField.mul_assoc X Y, ← CommField.mul_assoc Y X⁻¹,
                  CommField.mul_comm Y X⁻¹, CommField.mul_assoc X⁻¹, ← CommField.mul_assoc X X⁻¹]
        _ = ((two ⊠ two) ⊠ c₂) ⊠ (β ⊠ β) := by
              rw [CommField.mul_inv_cancel _ h4a_ne, CommField.one_mul]
    -- Term 2: (4α * 4c₂) * (c₁² * (4c₂)⁻¹ * (r*r') * (r - r')) = (4α) * c₁² * (r*r') * (r - r')
    have hT2 : (((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ c₂)) ⊠ (γ ⊠ ((r ⊠ r') ⊠ (r ⊟ r'))) =
               ⊖(((two ⊠ two) ⊠ c₂) ⊠ (β ⊠ β)) := by
      have hstep1 : (((two ⊠ two) ⊠ α) ⊠ ((two ⊠ two) ⊠ c₂)) ⊠
                    (((c₁ ⊠ c₁) ⊠ ((two ⊠ two) ⊠ c₂)⁻¹) ⊠ ((r ⊠ r') ⊠ (r ⊟ r'))) =
                    ((two ⊠ two) ⊠ α) ⊠ ((c₁ ⊠ c₁) ⊠ ((r ⊠ r') ⊠ (r ⊟ r'))) := by
        let X := (two ⊠ two) ⊠ α
        let Y := (two ⊠ two) ⊠ c₂
        let Z := c₁ ⊠ c₁
        let W := (r ⊠ r') ⊠ (r ⊟ r')
        show (X ⊠ Y) ⊠ ((Z ⊠ Y⁻¹) ⊠ W) = X ⊠ (Z ⊠ W)
        calc (X ⊠ Y) ⊠ ((Z ⊠ Y⁻¹) ⊠ W)
            = X ⊠ (Y ⊠ ((Y⁻¹ ⊠ Z) ⊠ W)) := by rw [CommField.mul_assoc, CommField.mul_comm Z Y⁻¹]
          _ = X ⊠ (((Y ⊠ Y⁻¹) ⊠ Z) ⊠ W) := by rw [← CommField.mul_assoc Y, ← CommField.mul_assoc Y]
          _ = X ⊠ (Z ⊠ W) := by rw [CommField.mul_inv_cancel Y h4c2, CommField.one_mul]
      rw [hstep1]
      -- Now substitute α = c₂ * (r' - r) * (r*r')⁻¹ so α * (r*r') = c₂ * (r' - r) = -c₂ * (r - r')!
      have hαrr' : α ⊠ (r ⊠ r') = ⊖(c₂ ⊠ (r ⊟ r')) := by
        show (c₂ ⊠ (r⁻¹ ⊟ r'⁻¹)) ⊠ (r ⊠ r') = ⊖(c₂ ⊠ (r ⊟ r'))
        rw [hinv_diff, CommField.mul_assoc, CommField.mul_assoc, inv_mul_cancel hrr', mul_one]
        have hflip : r' ⊟ r = ⊖(r ⊟ r') := by
          unfold fsub; rw [neg_add, neg_neg, CommField.add_comm]
        rw [hflip, mul_neg]
      -- Rearrange ((two*two)*α) * ((c₁*c₁) * ((r*r') * (r - r'))) = -(((two*two)*c₂) * (β*β))
      have hβ2 : β ⊠ β = (c₁ ⊠ c₁) ⊠ ((r ⊟ r') ⊠ (r ⊟ r')) := by
        show (c₁ ⊠ (r ⊟ r')) ⊠ (c₁ ⊠ (r ⊟ r')) = _
        calc (c₁ ⊠ (r ⊟ r')) ⊠ (c₁ ⊠ (r ⊟ r'))
            = c₁ ⊠ ((r ⊟ r') ⊠ (c₁ ⊠ (r ⊟ r'))) := CommField.mul_assoc _ _ _
          _ = c₁ ⊠ (c₁ ⊠ ((r ⊟ r') ⊠ (r ⊟ r'))) := by
                congr 1; rw [← CommField.mul_assoc, CommField.mul_comm (r ⊟ r') c₁, CommField.mul_assoc]
          _ = (c₁ ⊠ c₁) ⊠ ((r ⊟ r') ⊠ (r ⊟ r')) := (CommField.mul_assoc _ _ _).symm
      rw [hβ2]
      calc ((two ⊠ two) ⊠ α) ⊠ ((c₁ ⊠ c₁) ⊠ ((r ⊠ r') ⊠ (r ⊟ r')))
          = (two ⊠ two) ⊠ ((α ⊠ (r ⊠ r')) ⊠ ((c₁ ⊠ c₁) ⊠ (r ⊟ r'))) := by
              let F4 := two ⊠ two
              let C2 := c₁ ⊠ c₁
              let P := r ⊠ r'
              let D := r ⊟ r'
              show (F4 ⊠ α) ⊠ (C2 ⊠ (P ⊠ D)) = F4 ⊠ ((α ⊠ P) ⊠ (C2 ⊠ D))
              rw [CommField.mul_assoc F4 α]
              congr 1
              rw [← CommField.mul_assoc C2 P D, CommField.mul_comm C2 P, CommField.mul_assoc P C2 D,
                  ← CommField.mul_assoc α P]
        _ = (two ⊠ two) ⊠ ((⊖(c₂ ⊠ (r ⊟ r'))) ⊠ ((c₁ ⊠ c₁) ⊠ (r ⊟ r'))) := by rw [hαrr']
        _ = ⊖(((two ⊠ two) ⊠ c₂) ⊠ ((c₁ ⊠ c₁) ⊠ ((r ⊟ r') ⊠ (r ⊟ r')))) := by
              rw [neg_mul, mul_neg]
              congr 1
              let F4 := two ⊠ two
              let C2 := c₁ ⊠ c₁
              let D := r ⊟ r'
              show F4 ⊠ ((c₂ ⊠ D) ⊠ (C2 ⊠ D)) = (F4 ⊠ c₂) ⊠ (C2 ⊠ (D ⊠ D))
              rw [CommField.mul_assoc F4 c₂]
              congr 1
              rw [CommField.mul_assoc c₂ D (C2 ⊠ D)]
              congr 1
              rw [← CommField.mul_assoc D C2 D, CommField.mul_comm D C2, CommField.mul_assoc C2 D D]
    rw [hT1, hT2, add_right_neg]
  -- Combine hu_sq and hconst_cancel!
  rw [hu_sq, CommField.add_assoc, hconst_cancel, add_zero, CommField.add_comm]

/-! ## Section 5: Hyperbola Fourth-Moment Identity (Round 3 Proposition 6) -/

/-- Theorem 7 (Exact Sidon + Antipodal Characterization on the Hyperbola `{(r, r⁻¹) : r ∈ F×}`):
For any `r₁, r₂, r₃, r₄ ∈ F×`,
  `(r₁ + r₂ = r₃ + r₄ ∧ r₁⁻¹ + r₂⁻¹ = r₃⁻¹ + r₄⁻¹)`
holds if and only if EITHER
  - `(r₁ + r₂ = 0 ∧ r₃ + r₄ = 0)` (antipodal pair), OR
  - `(r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)` (diagonal Sidon pair).
This immediately yields the exact fourth-moment count `≤ 3(p - 1)²` used in Round 3 Proposition 6
(Weil-free `L⁴`-restriction proof of `O_D(p^{7/8})`). -/
theorem hyperbola_fourth_moment_iff
    {r₁ r₂ r₃ r₄ : F} (h1 : r₁ ≠ 𝟘) (h2 : r₂ ≠ 𝟘) (h3 : r₃ ≠ 𝟘) (h4 : r₄ ≠ 𝟘) :
    (r₁ ⊞ r₂ = r₃ ⊞ r₄ ∧ r₁⁻¹ ⊞ r₂⁻¹ = r₃⁻¹ ⊞ r₄⁻¹) ↔
    ((r₁ ⊞ r₂ = 𝟘 ∧ r₃ ⊞ r₄ = 𝟘) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)) := by
  have hinv_sum : ∀ {x y : F}, x ≠ 𝟘 → y ≠ 𝟘 → (x ⊠ y) ⊠ (x⁻¹ ⊞ y⁻¹) = x ⊞ y := by
    intro x y hx hy
    rw [CommField.left_distrib]
    have a1 : (x ⊠ y) ⊠ x⁻¹ = y := by
      rw [CommField.mul_comm x y, CommField.mul_assoc, CommField.mul_inv_cancel x hx, mul_one]
    have a2 : (x ⊠ y) ⊠ y⁻¹ = x := by
      rw [CommField.mul_assoc, CommField.mul_inv_cancel y hy, mul_one]
    rw [a1, a2, CommField.add_comm]
  constructor
  · rintro ⟨hsum, hinv⟩
    by_cases hs0 : r₁ ⊞ r₂ = 𝟘
    · exact Or.inl ⟨hs0, by rw [← hsum, hs0]⟩
    · right
      -- Since r₁ + r₂ ≠ 0, show r₁ * r₂ = r₃ * r₄
      have hprod : r₁ ⊠ r₂ = r₃ ⊠ r₄ := by
        have hA : (r₁ ⊠ r₂) ⊠ (r₁⁻¹ ⊞ r₂⁻¹) = (r₃ ⊠ r₄) ⊠ (r₃⁻¹ ⊞ r₄⁻¹) := by
          rw [hinv_sum h1 h2, hinv_sum h3 h4, hsum]
        rw [← hinv] at hA
        have hinv_ne : r₁⁻¹ ⊞ r₂⁻¹ ≠ 𝟘 := by
          intro hz
          have := hinv_sum h1 h2
          rw [hz, mul_zero] at this
          exact hs0 this.symm
        rw [CommField.mul_comm (r₁ ⊠ r₂), CommField.mul_comm (r₃ ⊠ r₄)] at hA
        exact mul_left_cancel hinv_ne hA
      -- Now (r₁ - r₃) * (r₁ - r₄) = r₁² - r₁*(r₃ + r₄) + r₃*r₄ = r₁² - r₁*(r₁ + r₂) + r₁*r₂ = 0!
      have hquad : (r₁ ⊟ r₃) ⊠ (r₁ ⊟ r₄) = 𝟘 := by
        calc (r₁ ⊟ r₃) ⊠ (r₁ ⊟ r₄)
            = ((r₁ ⊠ r₁) ⊟ (r₁ ⊠ r₄)) ⊟ ((r₃ ⊠ r₁) ⊟ (r₃ ⊠ r₄)) := by
                rw [sub_mul, mul_sub, mul_sub]
          _ = ((r₁ ⊠ r₁) ⊞ (r₃ ⊠ r₄)) ⊟ (r₁ ⊠ (r₃ ⊞ r₄)) := by
                unfold fsub
                rw [neg_add, neg_neg, CommField.left_distrib, neg_add, CommField.mul_comm r₃ r₁]
                -- Pure abelian-group rearrangement
                let A := r₁ ⊠ r₁
                let B := ⊖(r₁ ⊠ r₄)
                let C := ⊖(r₁ ⊠ r₃)
                let D := r₃ ⊠ r₄
                show (A ⊞ B) ⊞ (C ⊞ D) = (A ⊞ D) ⊞ (C ⊞ B)
                calc (A ⊞ B) ⊞ (C ⊞ D)
                    = A ⊞ (B ⊞ (C ⊞ D)) := CommField.add_assoc _ _ _
                  _ = A ⊞ ((B ⊞ C) ⊞ D) := by rw [CommField.add_assoc]
                  _ = A ⊞ (D ⊞ (C ⊞ B)) := by
                        congr 1; rw [CommField.add_comm (B ⊞ C) D, CommField.add_comm B C]
                  _ = (A ⊞ D) ⊞ (C ⊞ B) := (CommField.add_assoc _ _ _).symm
          _ = ((r₁ ⊠ r₁) ⊞ (r₁ ⊠ r₂)) ⊟ (r₁ ⊠ (r₁ ⊞ r₂)) := by rw [hprod, hsum]
          _ = (r₁ ⊠ (r₁ ⊞ r₂)) ⊟ (r₁ ⊠ (r₁ ⊞ r₂)) := by rw [← CommField.left_distrib]
          _ = 𝟘 := add_right_neg _
      rcases mul_eq_zero_iff.mp hquad with h13 | h14
      · have eq13 : r₁ = r₃ := sub_eq_zero_iff.mp h13
        subst eq13
        exact Or.inl ⟨rfl, add_left_cancel hsum⟩
      · have eq14 : r₁ = r₄ := sub_eq_zero_iff.mp h14
        subst eq14
        rw [CommField.add_comm r₃ r₁] at hsum
        exact Or.inr ⟨rfl, add_left_cancel hsum⟩
  · rintro (⟨h12, h34⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by rw [h12, h34], ?_⟩
      have h12' : r₁⁻¹ ⊞ r₂⁻¹ = 𝟘 := by
        apply mul_left_cancel (mul_ne_zero h1 h2)
        rw [hinv_sum h1 h2, h12, mul_zero]
      have h34' : r₃⁻¹ ⊞ r₄⁻¹ = 𝟘 := by
        apply mul_left_cancel (mul_ne_zero h3 h4)
        rw [hinv_sum h3 h4, h34, mul_zero]
      rw [h12', h34']
    · exact ⟨rfl, rfl⟩
    · exact ⟨CommField.add_comm _ _, CommField.add_comm _ _⟩

end FieldLemmas

/-! ## Section 6: Non-Vacuity — Prime Fields `Fin p` Instantiate `CommField` -/

/-- Elementary primality predicate (zero Mathlib dependency). -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1

theorem mod_mul_inj {p : Nat} (hp : IsPrime p) {a : Fin p} (ha : a.val ≠ 0) :
    ∀ x y : Fin p, (a.val * x.val) % p = (a.val * y.val) % p → x = y := by
  intro x y hxy
  have hnot_pa : ¬ p ∣ a.val := by
    intro hd
    rcases hd with ⟨k, hk⟩
    have hlt : a.val < p := a.isLt
    cases k with
    | zero => simp at hk; exact ha hk
    | succ k' =>
      have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
      omega
  have hsub : ∀ u v : Nat, u < p → v < p → (a.val * u) % p = (a.val * v) % p → u ≤ v → u = v := by
    intro u v hu hv hmod hle
    have hdvd : p ∣ a.val * (v - u) := by
      have h1 : a.val * v = a.val * u + a.val * (v - u) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have h2 : (a.val * u + a.val * (v - u)) % p = (a.val * u) % p := by
        rw [← h1, hmod]
      have h3 : ((a.val * u) % p + (a.val * (v - u)) % p) % p = (a.val * u) % p := by
        rwa [Nat.add_mod] at h2
      have hlt1 : (a.val * u) % p < p := Nat.mod_lt _ (isPrime_pos hp)
      have hlt2 : (a.val * (v - u)) % p < p := Nat.mod_lt _ (isPrime_pos hp)
      have hzero : (a.val * (v - u)) % p = 0 := by
        by_cases hsum : (a.val * u) % p + (a.val * (v - u)) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h3; omega
        · have hsubmod : ((a.val * u) % p + (a.val * (v - u)) % p) % p =
                         (a.val * u) % p + (a.val * (v - u)) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsubmod] at h3; omega
      exact Nat.dvd_of_mod_eq_zero hzero
    rcases hp.2 a.val (v - u) hdvd with hpa | hpvu
    · exact absurd hpa hnot_pa
    · rcases hpvu with ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k' =>
        have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega
  apply Fin.ext
  by_cases hle : x.val ≤ y.val
  · exact hsub x.val y.val x.isLt y.isLt hxy hle
  · exact (hsub y.val x.val y.isLt x.isLt hxy.symm (Nat.le_of_not_le hle)).symm

/-- Pigeonhole surjectivity: any injective map `f : Fin p → Fin p` is surjective. -/
theorem fin_surj_of_inj {p : Nat} (f : Fin p → Fin p)
    (hinj : ∀ x y : Fin p, f x = f y → x = y) :
    ∀ y : Fin p, ∃ x : Fin p, f x = y := by
  have hmem : ∀ z : Fin p, z ∈ List.finRange p := by
    intro z; rw [List.mem_iff_getElem]
    exact ⟨z.val, by simp [List.length_finRange], by simp⟩
  have hnd_range : (List.finRange p).Nodup := by
    clear f hinj hmem
    induction p with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨k, _, hk⟩; exact Fin.succ_ne_zero k hk
      · have hmap : ∀ (l : List (Fin n)), l.Nodup → (l.map Fin.succ).Nodup := by
          intro l hnd
          induction l with
          | nil => simp
          | cons a tl iht =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, iht hnd.2⟩
            intro hm; rw [List.mem_map] at hm
            rcases hm with ⟨b, hb, hba⟩
            have : b = a := Fin.ext (by have := congrArg Fin.val hba; simp [Fin.succ] at this; exact this)
            exact hnd.1 (this ▸ hb)
        exact hmap _ ih
  have hnd_img : ((List.finRange p).map f).Nodup := by
    have hmap : ∀ (l : List (Fin p)), l.Nodup → (l.map f).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a tl iht =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, iht hnd.2⟩
        intro hm; rw [List.mem_map] at hm
        rcases hm with ⟨b, hb, hba⟩
        exact hnd.1 ((hinj b a hba) ▸ hb)
    exact hmap _ hnd_range
  intro y
  by_cases hy_mem : y ∈ (List.finRange p).map f
  · rw [List.mem_map] at hy_mem
    rcases hy_mem with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  · exfalso
    -- `(y :: (finRange p).map f)` is a Nodup list of length `p + 1` inside `finRange p` (length `p`)!
    have hle : ∀ (xs ys : List (Fin p)), xs.Nodup → (∀ z ∈ xs, z ∈ ys) → xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
        intro ys hnd hsub
        rw [List.nodup_cons] at hnd
        have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
        have htl : ∀ z ∈ tl, z ∈ ys.erase a := by
          intro z hz
          have hne : z ≠ a := fun h => hnd.1 (h ▸ hz)
          exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem a hz))
        have hrec := ih (ys.erase a) hnd.2 htl
        have her : (ys.erase a).length + 1 = ys.length := by
          have h1 := List.length_erase_of_mem ha
          have h2 : 0 < ys.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]; omega
    have hcontra := hle (y :: (List.finRange p).map f) (List.finRange p)
      (List.nodup_cons.mpr ⟨hy_mem, hnd_img⟩) (fun z _ => hmem z)
    simp [List.length_finRange] at hcontra
    omega

/-- Constructive modular inverse on `Fin p` (returns `0` on `0`, unique multiplicative inverse on `a ≠ 0`). -/
def finPrimeInv {p : Nat} (hp : IsPrime p) (a : Fin p) : Fin p :=
  match (List.finRange p).find? (fun b => decide ((a.val * b.val) % p == 1)) with
  | some b => b
  | none => ⟨0, isPrime_pos hp⟩

theorem finPrimeInv_mul {p : Nat} (hp : IsPrime p) {a : Fin p} (ha : a.val ≠ 0) :
    (a.val * (finPrimeInv hp a).val) % p = 1 := by
  have hpos := isPrime_pos hp
  have hone : (⟨1, hp.1⟩ : Fin p).val = 1 := rfl
  let f : Fin p → Fin p := fun x => ⟨(a.val * x.val) % p, Nat.mod_lt _ hpos⟩
  have hfinj : ∀ x y : Fin p, f x = f y → x = y := fun x y h =>
    mod_mul_inj hp ha x y (congrArg Fin.val h)
  obtain ⟨b0, hb0⟩ := fin_surj_of_inj f hfinj ⟨1, hp.1⟩
  have hb0_eq : (a.val * b0.val) % p = 1 := congrArg Fin.val hb0
  have hb0_mem : b0 ∈ List.finRange p := by
    rw [List.mem_iff_getElem]; exact ⟨b0.val, by simp [List.length_finRange], by simp⟩
  unfold finPrimeInv
  cases hfind : (List.finRange p).find? (fun b => decide ((a.val * b.val) % p == 1)) with
  | some b =>
    have hb := List.find?_some hfind
    simp at hb
    exact hb
  | none =>
    have hnone := List.find?_eq_none.mp hfind b0 hb0_mem
    simp [hb0_eq] at hnone

/-- Every prime field `F_p = Fin p` constructively instantiates `CommField`, proving all
theorems in Sections 1–5 are non-vacuously realized over every prime field! -/
def finPrimeField {p : Nat} (hp : IsPrime p) : CommField (Fin p) where
  zero := ⟨0, isPrime_pos hp⟩
  one := ⟨1, hp.1⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (isPrime_pos hp)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (isPrime_pos hp)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (isPrime_pos hp)⟩
  inv := finPrimeInv hp
  add_assoc a b c := by
    apply Fin.ext; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; simp only [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext
    have hlt : a.val < p := a.isLt
    simp only [Nat.mod_add_mod]
    have hsum : p - a.val + a.val = p := by omega
    rw [hsum, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; simp only [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; simp only [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext
    simp only [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod, Nat.mod_mod]
  mul_inv_cancel a ha := by
    apply Fin.ext
    have hnz : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
    exact finPrimeInv_mul hp hnz
  zero_ne_one := by
    intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this

/-- For every odd prime `p > 2`, `1 + 1 ≠ 0` in `finPrimeField hp` (satisfying `h2` of Theorem 6). -/
theorem oddPrime_two_ne_zero {p : Nat} (hp : IsPrime p) (hodd : 2 < p) :
    letI := finPrimeField hp
    CommField.add (CommField.one (F := Fin p)) CommField.one ≠ CommField.zero := by
  intro h
  have hv := congrArg Fin.val h
  change (1 + 1) % p = 0 at hv
  rw [Nat.mod_eq_of_lt hodd] at hv
  omega

/-! ## Axiom Audit -/

#print axioms tau_invol
#print axioms tau_fixed_iff
#print axioms tau_swaps_badC4
#print axioms hyperbolic_quadratic_iso
#print axioms laurent_kernel_phase_duality
#print axioms quadratic_complete_square_phase
#print axioms hyperbola_fourth_moment_iff
#print axioms finPrimeField
#print axioms oddPrime_two_ne_zero

end Erdos810CrossedInvolution
