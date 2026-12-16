import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #128+ Circle-Back Upgrade — Arkin–Hoggatt–Strauss Quadruples & Euler Rational Quintuples

Pure discrete (`ℕ` / `ℤ` / `ℚ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade
of Peg Board #128 (Diophantine `m`-tuples):
  1. **Arkin–Hoggatt–Strauss (1979) Universal Quadruple Extension (`arkin_hoggatt_strauss_quadruple`):**
     EVERY positive Diophantine triple `0 < a < b < c` (`ab + 1 = r²`, `ac + 1 = s²`, `bc + 1 = t²`)
     extends constructively to a Diophantine quadruple `{a, b, c, d₊}` via
       `d₊ = a + b + c + 2abc + 2rst`,
     with exact square witnesses `(at + rs)²`, `(bs + rt)²`, `(cr + st)²` and strict `c < d₊`!
  2. **Dual Regular Companion `d₋` & `S_4`-Symmetric Regularity Law (`regular_quadruple_symmetric_eq`):**
     Over `ℤ`, both `d₊` and `d₋ = a + b + c + 2abc - 2rst` satisfy all three square conditions,
     Vieta's sum/product laws, and the `S_4`-symmetric Dujella–Gibbs quartic equation
       `(a + b + c + d)² = 4 * (ab + ac + ad + bc + bd + cd + abcd + 1)`.
  3. **Euler's Universal Rational Diophantine Quintuple Theorem (`euler_rational_quintuple`):**
     Every positive Diophantine triple `{a, b, c}` extends constructively over `ℚ` to a **5-tuple**
     `{a, b, c, d₊, e}` with
       `e = 4 * r * s * t * u * v * w / (a * b * c * d₊ - 1)²`
     (for `(1, 3, 8, 120)` this recovers Euler's classic `e = 777480 / 8288641`!).
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades

/-- Two natural numbers form a Diophantine `D(1)`-pair if `a * b + 1` is a perfect square. -/
def IsDiophPairNat (a b : ℕ) : Prop :=
  ∃ r : ℕ, a * b + 1 = r ^ 2

/-- Strictly increasing positive Diophantine triple in `ℕ`. -/
def IsDiophTripleNat (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ IsDiophPairNat a b ∧ IsDiophPairNat a c ∧ IsDiophPairNat b c

/-- Strictly increasing positive Diophantine quadruple in `ℕ`. -/
def IsDiophQuadrupleNat (a b c d : ℕ) : Prop :=
  IsDiophTripleNat a b c ∧ c < d ∧
    IsDiophPairNat a d ∧ IsDiophPairNat b d ∧ IsDiophPairNat c d

/-- Explicit Arkin–Hoggatt–Strauss 4th element `d₊ = a + b + c + 2abc + 2rst`. -/
def ahsDPlus (a b c r s t : ℕ) : ℕ :=
  a + b + c + 2 * a * b * c + 2 * r * s * t

/-- **Arkin–Hoggatt–Strauss (1979) Exact Square Identities (Pure `ℕ`):**
for `ab + 1 = r²`, `ac + 1 = s²`, `bc + 1 = t²`, the element `d₊ = a + b + c + 2abc + 2rst`
satisfies all three Diophantine pair equations simultaneously with explicit witnesses! -/
theorem ahs_dPlus_squares_nat {a b c r s t : ℕ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    a * ahsDPlus a b c r s t + 1 = (a * t + r * s) ^ 2 ∧
    b * ahsDPlus a b c r s t + 1 = (b * s + r * t) ^ 2 ∧
    c * ahsDPlus a b c r s t + 1 = (c * r + s * t) ^ 2 := by
  unfold ahsDPlus
  refine ⟨?_, ?_, ?_⟩
  · calc a * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1
        = a ^ 2 * (b * c + 1) + 2 * a * r * s * t + (a * b + 1) * (a * c + 1) := by ring
      _ = a ^ 2 * t ^ 2 + 2 * a * r * s * t + r ^ 2 * s ^ 2 := by rw [hr, hs, ht]
      _ = (a * t + r * s) ^ 2 := by ring
  · calc b * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1
        = b ^ 2 * (a * c + 1) + 2 * b * r * s * t + (a * b + 1) * (b * c + 1) := by ring
      _ = b ^ 2 * s ^ 2 + 2 * b * r * s * t + r ^ 2 * t ^ 2 := by rw [hr, hs, ht]
      _ = (b * s + r * t) ^ 2 := by ring
  · calc c * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1
        = c ^ 2 * (a * b + 1) + 2 * c * r * s * t + (a * c + 1) * (b * c + 1) := by ring
      _ = c ^ 2 * r ^ 2 + 2 * c * r * s * t + s ^ 2 * t ^ 2 := by rw [hr, hs, ht]
      _ = (c * r + s * t) ^ 2 := by ring

/-- **Peg Board #128+ Main Theorem 1 — Arkin–Hoggatt–Strauss (1979) Universal Extension:**
EVERY positive Diophantine triple `{a, b, c}` extends constructively to a strictly increasing
Diophantine quadruple `{a, b, c, d}`! -/
theorem arkin_hoggatt_strauss_quadruple {a b c : ℕ} (htriple : IsDiophTripleNat a b c) :
    ∃ d : ℕ, IsDiophQuadrupleNat a b c d := by
  have ⟨ha, _, _, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ := htriple
  have hsq := ahs_dPlus_squares_nat hr hs ht
  refine ⟨ahsDPlus a b c r s t, htriple, ?_, ⟨_, hsq.1⟩, ⟨_, hsq.2.1⟩, ⟨_, hsq.2.2⟩⟩
  unfold ahsDPlus
  calc c < a + b + c := by linarith
    _ ≤ a + b + c + 2 * a * b * c := Nat.le_add_right _ _
    _ ≤ a + b + c + 2 * a * b * c + 2 * r * s * t := Nat.le_add_right _ _

/-- Dual regular integer element `d₋ = a + b + c + 2abc - 2rst` over `ℤ`. -/
def ahsDMinusInt (a b c r s t : ℤ) : ℤ :=
  a + b + c + 2 * a * b * c - 2 * r * s * t

/-- Positive regular integer element `d₊ = a + b + c + 2abc + 2rst` over `ℤ`. -/
def ahsDPlusInt (a b c r s t : ℤ) : ℤ :=
  a + b + c + 2 * a * b * c + 2 * r * s * t

/-- **Dual Regular Companion Squares & Vieta–Dujella `S_4`-Symmetric Quartic Law (Over `ℤ`):**
both `d₊` and `d₋` satisfy all three square equations AND the symmetric quartic identity
  `(a + b + c + d)² = 4 * (ab + ac + ad + bc + bd + cd + abcd + 1)`! -/
theorem ahs_dual_and_regular_symmetric_eq {a b c r s t : ℤ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    let dp := ahsDPlusInt a b c r s t
    let dm := ahsDMinusInt a b c r s t
    (a * dm + 1 = (a * t - r * s) ^ 2 ∧
     b * dm + 1 = (b * s - r * t) ^ 2 ∧
     c * dm + 1 = (c * r - s * t) ^ 2) ∧
    dp + dm = 2 * (a + b + c + 2 * a * b * c) ∧
    dp * dm = (a + b + c) ^ 2 - 4 * (a * b + a * c + b * c + 1) ∧
    (a + b + c + dp) ^ 2 = 4 * (a * b + a * c + a * dp + b * c + b * dp + c * dp + a * b * c * dp + 1) ∧
    (a + b + c + dm) ^ 2 = 4 * (a * b + a * c + a * dm + b * c + b * dm + c * dm + a * b * c * dm + 1) := by
  dsimp only
  unfold ahsDPlusInt ahsDMinusInt
  have hprod : (r * s * t) ^ 2 = (a * b + 1) * (a * c + 1) * (b * c + 1) := by
    calc (r * s * t) ^ 2 = r ^ 2 * s ^ 2 * t ^ 2 := by ring
      _ = (a * b + 1) * (a * c + 1) * (b * c + 1) := by rw [hr, hs, ht]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · calc a * (a + b + c + 2 * a * b * c - 2 * r * s * t) + 1
        = a ^ 2 * (b * c + 1) - 2 * a * r * s * t + (a * b + 1) * (a * c + 1) := by ring
      _ = a ^ 2 * t ^ 2 - 2 * a * r * s * t + r ^ 2 * s ^ 2 := by rw [hr, hs, ht]
      _ = (a * t - r * s) ^ 2 := by ring
  · calc b * (a + b + c + 2 * a * b * c - 2 * r * s * t) + 1
        = b ^ 2 * (a * c + 1) - 2 * b * r * s * t + (a * b + 1) * (b * c + 1) := by ring
      _ = b ^ 2 * s ^ 2 - 2 * b * r * s * t + r ^ 2 * t ^ 2 := by rw [hr, hs, ht]
      _ = (b * s - r * t) ^ 2 := by ring
  · calc c * (a + b + c + 2 * a * b * c - 2 * r * s * t) + 1
        = c ^ 2 * (a * b + 1) - 2 * c * r * s * t + (a * c + 1) * (b * c + 1) := by ring
      _ = c ^ 2 * r ^ 2 - 2 * c * r * s * t + s ^ 2 * t ^ 2 := by rw [hr, hs, ht]
      _ = (c * r - s * t) ^ 2 := by ring
  · ring
  · calc (a + b + c + 2 * a * b * c + 2 * r * s * t) * (a + b + c + 2 * a * b * c - 2 * r * s * t)
        = (a + b + c + 2 * a * b * c) ^ 2 - 4 * (r * s * t) ^ 2 := by ring
      _ = (a + b + c + 2 * a * b * c) ^ 2 - 4 * ((a * b + 1) * (a * c + 1) * (b * c + 1)) := by rw [hprod]
      _ = (a + b + c) ^ 2 - 4 * (a * b + a * c + b * c + 1) := by ring
  · nlinarith [hprod]
  · nlinarith [hprod]

/-- Two rational numbers form a rational Diophantine `D(1)`-pair if `x * y + 1` is a rational square. -/
def IsDiophPairRat (x y : ℚ) : Prop :=
  ∃ q : ℚ, x * y + 1 = q ^ 2

/-- Euler's explicit 5th rational element for an Arkin–Hoggatt–Strauss quadruple `{a, b, c, d₊}`. -/
def eulerFifthElement (a b c r s t : ℚ) : ℚ :=
  let d := a + b + c + 2 * a * b * c + 2 * r * s * t
  let u := a * t + r * s
  let v := b * s + r * t
  let w := c * r + s * t
  4 * r * s * t * u * v * w / (a * b * c * d - 1) ^ 2

/-- **Four Exact Euler Cross-Difference Identities (Pure Commutative Ring Algebra over `ℚ`):**
these four polynomial identities directly generate all four rational squares for Euler's 5th element! -/
theorem euler_four_cross_identities {a b c r s t : ℚ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2) :
    let d := a + b + c + 2 * a * b * c + 2 * r * s * t
    let u := a * t + r * s
    let v := b * s + r * t
    let w := c * r + s * t
    a * t * v * w - r * s * u = a * b * c * d - 1 ∧
    b * s * u * w - r * t * v = a * b * c * d - 1 ∧
    c * r * u * v - s * t * w = a * b * c * d - 1 ∧
    u * v * w - d * r * s * t = a * b * c * d - 1 := by
  dsimp only
  have hr2 : r ^ 2 = a * b + 1 := hr.symm
  have hs2 : s ^ 2 = a * c + 1 := hs.symm
  have ht2 : t ^ 2 = b * c + 1 := ht.symm
  have hr3 : r ^ 3 = r * (a * b + 1) := by rw [pow_succ, hr2]; ring
  have hs3 : s ^ 3 = s * (a * c + 1) := by rw [pow_succ, hs2]; ring
  have ht3 : t ^ 3 = t * (b * c + 1) := by rw [pow_succ, ht2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring_nf; simp only [ht3, hr2, hs2, ht2]; ring
  · ring_nf; simp only [hs3, hr2, hs2, ht2]; ring
  · ring_nf; simp only [hr3, hr2, hs2, ht2]; ring
  · ring_nf; simp only [hr3, hs3, ht3, hr2, hs2, ht2]; ring

/-- **Peg Board #128+ Main Theorem 2 — Euler's Universal Rational Diophantine Quintuple:**
for EVERY rational triple `(a, b, c)` with `ab + 1 = r²`, `ac + 1 = s²`, `bc + 1 = t²` and
`a * b * c * d₊ ≠ 1` (automatically satisfied for EVERY positive integer triple `0 < a < b < c`!),
`e = eulerFifthElement a b c r s t` satisfies ALL FOUR rational Diophantine pair conditions with
`a, b, c, d₊` simultaneously! -/
theorem euler_rational_quintuple {a b c r s t : ℚ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hne : a * b * c * (a + b + c + 2 * a * b * c + 2 * r * s * t) - 1 ≠ 0) :
    let d := a + b + c + 2 * a * b * c + 2 * r * s * t
    let e := eulerFifthElement a b c r s t
    IsDiophPairRat a e ∧ IsDiophPairRat b e ∧ IsDiophPairRat c e ∧ IsDiophPairRat d e := by
  dsimp only
  set d := a + b + c + 2 * a * b * c + 2 * r * s * t
  set u := a * t + r * s
  set v := b * s + r * t
  set w := c * r + s * t
  set D := a * b * c * d - 1
  have hD : D ≠ 0 := hne
  obtain ⟨h1, h2, h3, h4⟩ := euler_four_cross_identities hr hs ht
  change a * t * v * w - r * s * u = D at h1
  change b * s * u * w - r * t * v = D at h2
  change c * r * u * v - s * t * w = D at h3
  change u * v * w - d * r * s * t = D at h4
  refine ⟨⟨(a * t * v * w + r * s * u) / D, ?_⟩,
          ⟨(b * s * u * w + r * t * v) / D, ?_⟩,
          ⟨(c * r * u * v + s * t * w) / D, ?_⟩,
          ⟨(u * v * w + d * r * s * t) / D, ?_⟩⟩
  · unfold eulerFifthElement
    change a * (4 * r * s * t * u * v * w / D ^ 2) + 1 = ((a * t * v * w + r * s * u) / D) ^ 2
    field_simp [hD]
    rw [← h1]; ring
  · unfold eulerFifthElement
    change b * (4 * r * s * t * u * v * w / D ^ 2) + 1 = ((b * s * u * w + r * t * v) / D) ^ 2
    field_simp [hD]
    rw [← h2]; ring
  · unfold eulerFifthElement
    change c * (4 * r * s * t * u * v * w / D ^ 2) + 1 = ((c * r * u * v + s * t * w) / D) ^ 2
    field_simp [hD]
    rw [← h3]; ring
  · unfold eulerFifthElement
    change d * (4 * r * s * t * u * v * w / D ^ 2) + 1 = ((u * v * w + d * r * s * t) / D) ^ 2
    field_simp [hD]
    rw [← h4]; ring

/-- **Concrete Witness Check — Fermat's `{1, 3, 8, 120}` & Euler's `777480 / 8288641`:**
explicit verification that `ahsDPlus` yields `120` and `eulerFifthElement` yields `777480 / 8288641`! -/
theorem fermat_euler_quintuple_witness :
    ahsDPlus 1 3 8 2 3 5 = 120 ∧
    eulerFifthElement 1 3 8 2 3 5 = 777480 / 8288641 := by
  constructor
  · rfl
  · norm_num [eulerFifthElement]

end ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades
