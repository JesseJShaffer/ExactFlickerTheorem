import Goldbach.Research.CubicRSC.OperationalBlockSums
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Operational Power Ladder (`2 / 3 / 4 / 5 / 6`): `x2HalfSum` `T`-Shells, `yTrim` Restore Laws & Newton-Shadow Pell Form

Pure discrete (`ℕ` / `ℤ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) extension of
`Goldbach.Research.CubicRSC.OperationalBlockSums` formalizing Jesse's uncollapsed operational
power-sum ladder built from the single degree-2 triangular sum `T(m + 1) := x2HalfSum (m + 1) = ∑_{j=0}^m j`:

1. **Exact `T`-Shell Step Identities (`2, 3, 4, 5, 6`):**
   - Degree `2`: `(m + 1)^2 - m^2 = 2m + 1`
   - Degree `3`: `(m + 1)^3 - m^3 = 6 T(m + 1) + 1`
   - Degree `4`: `(m + 1)^4 - m^4 = (2m + 1)(4 T(m + 1) + 1)`
   - Degree `5`: `(m + 1)^5 - m^5 = 20 T(m + 1)^2 + 10 T(m + 1) + 1`
   - Degree `6`: `(m + 1)^6 - m^6 = (2m + 1)(12 T(m + 1)^2 + 8 T(m + 1) + 1)`.
2. **Exact Operational Difference-of-Powers Sums (`B ≤ A`) & `60 = 2 · 30`-Ruler Coupling:**
   - Telescopes all five shells over `Ico B A`, and eliminates `∑ T` between Degree `5` and Degree `3`
     to lock `3(A^5 - B^5) + 2(A - B) = 60 * ∑ T(m + 1)^2 + 5(A^3 - B^3)`.
3. **Symmetric `yTrim` Restore Laws (`2, 3, 5`), Twin-Sum `A^2 + B^2` & Direct Triangular-Sum `X^3`:**
   - Connects Jesse's `(A + B)^2` `yTrim` form directly to `yTrim_identity`, proves
     `A^2 + B^2 + A = T(A - B + 1) + T(A + B + 1)`, proves `X^3 + X^2 = 2 ∑_{k=T(X)}^{T(X+1)} k`,
     and proves the exact Degree `3` and Degree `5` `yTrim` block & restore laws (showing the Degree `3`
     Eisenstein quadratic `S^2 - Sy + y^2` reappearing inside Degree `5`).
4. **Waring / Newton-Girard Sum-of-Powers (`2, 3, 5`) & Newton-Shadow Pell Form (`X^{2a} - y^{2b+1}`):**
   - Subtraction-free `ℕ` sum-of-powers and difference-of-powers identities, plus the integral
     Newton-Shadow Pell reduction `y = D T^2 ⇒ X^{2a} - y^{2b+1} = (X^a)^2 - D (y^b T)^2`.
5. **Tetrahedral & Simplex Pyramid Bridge (`tetraSum`, `1–4–1` Cube Dissection, Square Pyramid, Nicomachus & Degree-5 Simplex):**
   - Defines `tetraSum n := ∑_{m=0}^n T(m + 1)` (pure operational triangular pyramid, matching
     `PythagoreanPentagonalAndCubicSpawningBridge.tetNum n = n(n+1)(n+2)/6` and `Nat.choose (n + 2) 3`),
     proves the direct all-`X` twin of `X^2 = 2 T(X) + X`: `X^3 = 6 * tetraSum (X - 1) + X`,
     the `1–4–1` tetrahedral cube dissection `X^3 = tetraSum X + 4 * tetraSum (X - 1) + tetraSum (X - 2)`,
     the square pyramid `∑ k^2 = tetraSum X + tetraSum (X - 1)`, Nicomachus `∑ k^3 = T(X + 1)^2`,
     and the Degree-5 centered simplex continuation `X^5 = 120 * (X + 2).choose 5 + 30 * tetraSum (X - 1) + X`.
6. **General Two-Sided `[L₀ + y, U₀ - y]` Symmetric `yTrim` Laws (`2 / 3 / 5`, Pure Subtraction-Free `ℕ`):**
   - Degree `2` unified trimmed & restored law on `Icc (L₀ + y) (U₀ - y)` (`L₀ + 2*y ≤ U₀`) with both
     direct specializations `[A + y, A + B - y]` (endpoint sum `2A + B` → `(A + B)^2 - A^2`) and
     `[B + y, A - y]` (endpoint sum `A + B` → `A^2 - B^2`).
   - Degrees `3` and `5` two-sided `T`-shell difference & restore laws on `Ico (L₀ + y) (U₀ - y)`.
   - Degrees `3` and `5` odd-power sum twins preserving the invariant endpoint sum `S = L₀ + U₀`.
-/

namespace ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

open Finset
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar

/-! ### Section 1: Fundamental `T(m + 1)` Identity & Degree `2 / 3 / 4 / 5 / 6` Shell Steps -/

/-- Exact doubled triangular sum: `2 * x2HalfSum (m + 1) = m * (m + 1)`. -/
theorem two_mul_x2HalfSum_succ (m : ℕ) : 2 * x2HalfSum (m + 1) = m * (m + 1) := by
  have h := two_mul_x2HalfSum_add_self (m + 1)
  nlinarith

/-- Degree `2` shell step: `(m + 1)^2 = m^2 + (2m + 1)`. -/
theorem sq_succ_eq_add_odd (m : ℕ) : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring

/-- Degree `3` `T`-shell step (linear in `T(m + 1)`): `(m + 1)^3 = m^3 + (6 T(m + 1) + 1)`. -/
theorem cube_succ_eq_add_tShell (m : ℕ) :
    (m + 1) ^ 3 = m ^ 3 + (6 * x2HalfSum (m + 1) + 1) := by
  have ht := two_mul_x2HalfSum_succ m
  nlinarith

/-- Degree `4` `T`-shell step (`(2m + 1)` times linear in `T(m + 1)`). -/
theorem fourth_succ_eq_add_odd_tShell (m : ℕ) :
    (m + 1) ^ 4 = m ^ 4 + (2 * m + 1) * (4 * x2HalfSum (m + 1) + 1) := by
  have ht := two_mul_x2HalfSum_succ m
  nlinarith

/-- Degree `5` `T`-shell step (pure quadratic in `T(m + 1)`):
`(m + 1)^5 = m^5 + (20 T(m + 1)^2 + 10 T(m + 1) + 1)`. -/
theorem fifth_succ_eq_add_tShell (m : ℕ) :
    (m + 1) ^ 5 = m ^ 5 + (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1) := by
  have ht := two_mul_x2HalfSum_succ m
  have ht2 : 4 * x2HalfSum (m + 1) ^ 2 = (m * (m + 1)) ^ 2 := by nlinarith
  nlinarith

/-- Degree `6` `T`-shell step (`(2m + 1)` times quadratic in `T(m + 1)`). -/
theorem sixth_succ_eq_add_odd_tShell (m : ℕ) :
    (m + 1) ^ 6 = m ^ 6 + (2 * m + 1) * (12 * x2HalfSum (m + 1) ^ 2 + 8 * x2HalfSum (m + 1) + 1) := by
  have ht := two_mul_x2HalfSum_succ m
  have ht2 : 4 * x2HalfSum (m + 1) ^ 2 = (m * (m + 1)) ^ 2 := by nlinarith
  nlinarith

/-! ### Section 2: General `Ico` Power Telescope & `60 = 2 · 30`-Ruler `5 ↔ 3` Coupling -/

/-- Pure-`ℕ` telescoping sum over `Ico B A` for any step law `f (m + 1) = f m + g m`. -/
theorem sum_Ico_of_step {f g : ℕ → ℕ} (hstep : ∀ m, f (m + 1) = f m + g m)
    {B A : ℕ} (hBA : B ≤ A) :
    f B + ∑ m ∈ Finset.Ico B A, g m = f A := by
  induction A with
  | zero =>
    have hB : B = 0 := Nat.le_zero.mp hBA
    subst hB
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hBA with rfl | hlt
    · simp
    · have hBk : B ≤ k := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hBk, ← add_assoc, ih hBk, hstep k]

/-- Degree `2` operational difference of squares (`B ≤ A`). -/
theorem sq_diff_eq_odd_sum {B A : ℕ} (hBA : B ≤ A) :
    A ^ 2 - B ^ 2 = ∑ m ∈ Finset.Ico B A, (2 * m + 1) :=
  Nat.sub_eq_of_eq_add
    ((sum_Ico_of_step (f := fun m => m ^ 2) sq_succ_eq_add_odd hBA).symm.trans (add_comm _ _))

/-- Degree `3` operational difference of cubes (`B ≤ A`). -/
theorem cube_diff_eq_tShell_sum {B A : ℕ} (hBA : B ≤ A) :
    A ^ 3 - B ^ 3 = 6 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1)) + (A - B) := by
  have htel := sum_Ico_of_step (f := fun m => m ^ 3) cube_succ_eq_add_tShell hBA
  have hrew : ∑ m ∈ Finset.Ico B A, (6 * x2HalfSum (m + 1) + 1) =
      6 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1)) + (A - B) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  rw [hrew] at htel
  exact Nat.sub_eq_of_eq_add (htel.symm.trans (add_comm _ _))

/-- Degree `4` operational difference of fourth powers (`B ≤ A`). -/
theorem fourth_diff_eq_odd_tShell_sum {B A : ℕ} (hBA : B ≤ A) :
    A ^ 4 - B ^ 4 = ∑ m ∈ Finset.Ico B A, (2 * m + 1) * (4 * x2HalfSum (m + 1) + 1) :=
  Nat.sub_eq_of_eq_add
    ((sum_Ico_of_step (f := fun m => m ^ 4) fourth_succ_eq_add_odd_tShell hBA).symm.trans (add_comm _ _))

/-- Degree `5` operational difference of fifth powers (`B ≤ A`). -/
theorem fifth_diff_eq_tShell_sum {B A : ℕ} (hBA : B ≤ A) :
    A ^ 5 - B ^ 5 =
      20 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1) ^ 2) +
        10 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1)) + (A - B) := by
  have htel := sum_Ico_of_step (f := fun m => m ^ 5) fifth_succ_eq_add_tShell hBA
  have hrew : ∑ m ∈ Finset.Ico B A, (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1) =
      20 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1) ^ 2) +
        10 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1)) + (A - B) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  rw [hrew] at htel
  exact Nat.sub_eq_of_eq_add (htel.symm.trans (add_comm _ _))

/-- Degree `6` operational difference of sixth powers (`B ≤ A`). -/
theorem sixth_diff_eq_odd_tShell_sum {B A : ℕ} (hBA : B ≤ A) :
    A ^ 6 - B ^ 6 =
      ∑ m ∈ Finset.Ico B A, (2 * m + 1) * (12 * x2HalfSum (m + 1) ^ 2 + 8 * x2HalfSum (m + 1) + 1) :=
  Nat.sub_eq_of_eq_add
    ((sum_Ico_of_step (f := fun m => m ^ 6) sixth_succ_eq_add_odd_tShell hBA).symm.trans (add_comm _ _))

/-- **Exact `60 = 2 · 30`-Ruler `5 ↔ 3 ↔ 1` Coupling:** eliminating `∑ T` between `A^5 - B^5` and
`A^3 - B^3` produces `60` times the sum of squared triangular numbers `T(m + 1)^2`. -/
theorem fifth_cube_sixty_ruler_coupling {B A : ℕ} (hBA : B ≤ A) :
    3 * (A ^ 5 - B ^ 5) + 2 * (A - B) =
      60 * (∑ m ∈ Finset.Ico B A, x2HalfSum (m + 1) ^ 2) + 5 * (A ^ 3 - B ^ 3) := by
  have h3 := cube_diff_eq_tShell_sum hBA
  have h5 := fifth_diff_eq_tShell_sum hBA
  linarith

/-- Single-variable `60`-ruler identity (`B = 0`): `3 X^5 + 2 X = 60 ∑_{m < X} T(m+1)^2 + 5 X^3`. -/
theorem fifth_cube_sixty_ruler_single (X : ℕ) :
    3 * X ^ 5 + 2 * X =
      60 * (∑ m ∈ Finset.range X, x2HalfSum (m + 1) ^ 2) + 5 * X ^ 3 := by
  have h := fifth_cube_sixty_ruler_coupling (Nat.zero_le X)
  simpa only [zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    Nat.sub_zero, Nat.Ico_zero_eq_range] using h

/-! ### Section 3: Symmetric `yTrim` Restore Laws (`2, 3, 5`), Sum of Squares & Triangular `X^3` -/

/-- Exact link between Jesse's `(A + B)^2` `yTrim` identity, the trimmed semiprime rectangle
`S * (S - 2 * y)`, and `OperationalBlockSums.yTrim_identity`. -/
theorem sq_yTrim_restore_and_rect {S y : ℕ} (hy : 2 * y ≤ S) :
    2 * yTrimSum S y + 2 * y * S = S ^ 2 + S ∧
    2 * yTrimSum S y = S * (S - 2 * y) + S := by
  have hid := yTrim_identity (show 2 * y ≤ S + 1 by linarith)
  have hsq : S ^ 2 = S * S := by ring
  have hsub : S * (S - 2 * y) + 2 * y * S = S ^ 2 := by
    have h1 := Nat.sub_add_cancel hy
    have h2 : S * ((S - 2 * y) + 2 * y) = S * S := congrArg (S * ·) h1
    rw [mul_add] at h2
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Pure uncollapsed twin-sum formula for Sum of Squares (`B ≤ A`):
`A^2 + B^2 + A = T(A - B + 1) + T(A + B + 1)`. -/
theorem sum_sq_twin_halfSum {B A : ℕ} (hBA : B ≤ A) :
    A ^ 2 + B ^ 2 + A = x2HalfSum (A - B + 1) + x2HalfSum (A + B + 1) := by
  have h1 := two_mul_x2HalfSum_succ (A - B)
  have h2 := two_mul_x2HalfSum_succ (A + B)
  have hsub : (A - B) + B = A := Nat.sub_add_cancel hBA
  nlinarith

/-- Direct Difference-of-Squares `yTrim` formula for every single cube:
`X^3 + X^2 = 2 * ∑_{k = T(X)}^{T(X + 1)} k` (equivalently `X^3 = T(X + 1)^2 - T(X)^2`). -/
theorem cube_eq_triangular_yTrim_sum (X : ℕ) :
    X ^ 3 + X ^ 2 = 2 * (∑ k ∈ Finset.Icc (x2HalfSum X) (x2HalfSum (X + 1)), k) ∧
    x2HalfSum (X + 1) ^ 2 = x2HalfSum X ^ 2 + X ^ 3 := by
  have h1 := two_mul_x2HalfSum_add_self X
  have h2 := two_mul_x2HalfSum_succ X
  have hle : x2HalfSum X ≤ x2HalfSum (X + 1) := by nlinarith
  have hdiff_T : x2HalfSum (X + 1) - x2HalfSum X = X := by
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have hsum_T : x2HalfSum (X + 1) + x2HalfSum X = X ^ 2 := by nlinarith
  have hsq_diff : x2HalfSum (X + 1) ^ 2 = x2HalfSum X ^ 2 + X ^ 3 := by
    have hprod : (x2HalfSum (X + 1) - x2HalfSum X) * (x2HalfSum (X + 1) + x2HalfSum X) = X ^ 3 := by
      rw [hdiff_T, hsum_T]; ring
    have heq := Nat.sub_add_cancel hle
    nlinarith
  have htrap := trapezoidSum_eq_sq_diff (show x2HalfSum X ≤ x2HalfSum (X + 1) + 1 by linarith)
  rw [trapezoidSum, Finset.Ico_add_one_right_eq_Icc] at htrap
  have hlen : x2HalfSum (X + 1) + 1 - x2HalfSum X = X + 1 := by
    have := Nat.sub_add_cancel hle
    have hle1 : x2HalfSum X ≤ x2HalfSum (X + 1) + 1 := by linarith
    have := Nat.sub_add_cancel hle1
    linarith
  rw [hlen] at htrap
  have hTsq : (x2HalfSum (X + 1) + 1) * (x2HalfSum (X + 1) + 1) =
      x2HalfSum (X + 1) ^ 2 + 2 * x2HalfSum (X + 1) + 1 := by ring
  have hXsq : x2HalfSum X * x2HalfSum X = x2HalfSum X ^ 2 := by ring
  refine ⟨by nlinarith, hsq_diff⟩

/-- **Degree `3` Symmetric `yTrim` Block & Restore Law (`2 * y ≤ S`):**
The `y`-trimmed `T`-shell equals `(S - y)^3 - y^3`, and restoring `3Sy(S - y) + 2y^3` recovers `S^3`. -/
theorem cube_yTrim_block_and_restore {S y : ℕ} (hy : 2 * y ≤ S) :
    (∑ m ∈ Finset.Ico y (S - y), (6 * x2HalfSum (m + 1) + 1)) = (S - y) ^ 3 - y ^ 3 ∧
    (∑ m ∈ Finset.Ico y (S - y), (6 * x2HalfSum (m + 1) + 1)) + 3 * S * y * (S - y) + 2 * y ^ 3 = S ^ 3 := by
  have hy_le : y ≤ S - y := Nat.le_sub_of_add_le (by linarith)
  have htel := sum_Ico_of_step (f := fun m => m ^ 3) cube_succ_eq_add_tShell hy_le
  have hblock : (∑ m ∈ Finset.Ico y (S - y), (6 * x2HalfSum (m + 1) + 1)) = (S - y) ^ 3 - y ^ 3 :=
    (Nat.sub_eq_of_eq_add (htel.symm.trans (add_comm _ _))).symm
  have hSy : (S - y) + y = S := Nat.sub_add_cancel (by linarith)
  have halg : (S - y) ^ 3 + 3 * S * y * (S - y) + y ^ 3 = S ^ 3 := by
    rw [← hSy, Nat.add_sub_cancel]; ring
  refine ⟨hblock, ?_⟩
  linarith

/-- **Degree `5` Symmetric `yTrim` Block & Restore Law (`2 * y ≤ S`):**
The `y`-trimmed quadratic `T`-shell equals `(S - y)^5 - y^5`, and restoring
`5 S y (S - y) (S^2 - S y + y^2) + 2 y^5` (containing the Degree-3 Eisenstein factor!) recovers `S^5`. -/
theorem fifth_yTrim_block_and_restore {S y : ℕ} (hy : 2 * y ≤ S) :
    (∑ m ∈ Finset.Ico y (S - y), (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1)) =
      (S - y) ^ 5 - y ^ 5 ∧
    (∑ m ∈ Finset.Ico y (S - y), (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1)) +
      5 * S * y * (S - y) * ((S - y) ^ 2 + y * (S - y) + y ^ 2) + 2 * y ^ 5 = S ^ 5 := by
  have hy_le : y ≤ S - y := Nat.le_sub_of_add_le (by linarith)
  have htel := sum_Ico_of_step (f := fun m => m ^ 5) fifth_succ_eq_add_tShell hy_le
  have hblock :
      (∑ m ∈ Finset.Ico y (S - y), (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1)) =
        (S - y) ^ 5 - y ^ 5 :=
    (Nat.sub_eq_of_eq_add (htel.symm.trans (add_comm _ _))).symm
  have hSy : (S - y) + y = S := Nat.sub_add_cancel (by linarith)
  have halg : (S - y) ^ 5 + 5 * S * y * (S - y) * ((S - y) ^ 2 + y * (S - y) + y ^ 2) + y ^ 5 = S ^ 5 := by
    rw [← hSy, Nat.add_sub_cancel]; ring
  refine ⟨hblock, ?_⟩
  linarith

/-! ### Section 4: Waring Sum/Difference Forms (`2, 3, 5`) & Newton-Shadow Pell Form (`X^{2a} - y^{2b+1}`) -/

/-- Exact subtraction-free `ℕ` Waring sum-of-powers identities for degrees `2`, `3`, and `5`. -/
theorem sum_powers_2_3_5_waring (A B : ℕ) :
    A ^ 2 + B ^ 2 + 2 * A * B = (A + B) ^ 2 ∧
    A ^ 3 + B ^ 3 + 3 * A * B * (A + B) = (A + B) ^ 3 ∧
    A ^ 5 + B ^ 5 + 5 * A * B * (A + B) * (A ^ 2 + A * B + B ^ 2) = (A + B) ^ 5 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Exact pure-`ℕ` difference-of-powers factorizations for degrees `3` and `5` (`B ≤ A`)
in terms of `D = A - B` and `P = A * B`. -/
theorem diff_powers_3_5_product_forms {B A : ℕ} (hBA : B ≤ A) :
    A ^ 3 - B ^ 3 = (A - B) * ((A - B) ^ 2 + 3 * A * B) ∧
    A ^ 5 - B ^ 5 = (A - B) * ((A - B) ^ 4 + 5 * A * B * (A - B) ^ 2 + 5 * (A * B) ^ 2) := by
  have hAB : (A - B) + B = A := Nat.sub_add_cancel hBA
  refine ⟨Nat.sub_eq_of_eq_add ?_, Nat.sub_eq_of_eq_add ?_⟩
  · rw [← hAB, Nat.add_sub_cancel]; ring
  · rw [← hAB, Nat.add_sub_cancel]; ring

/-- **Newton-Shadow Integral Pell Reduction (`X^{2a} - y^{2b+1}`):**
Under Newton's Shadow decomposition `y = D * T^2`, every even-vs-odd power difference
collapses integrally to the Pell norm form `(X^a)^2 - D * (y^b * T)^2` (ordinary Difference
of Squares whenever `D = 1`). -/
theorem newton_shadow_even_odd_pell_form (X y D T : ℤ) (a b : ℕ) (hy : y = D * T ^ 2) :
    X ^ (2 * a) - y ^ (2 * b + 1) = (X ^ a) ^ 2 - D * (y ^ b * T) ^ 2 := by
  have h1 : X ^ (2 * a) = (X ^ a) ^ 2 := by rw [mul_comm, pow_mul]
  have h2 : y ^ (2 * b + 1) = D * (y ^ b * T) ^ 2 := by
    calc y ^ (2 * b + 1) = y ^ (2 * b) * y := pow_succ y (2 * b)
      _ = (y ^ b) ^ 2 * (D * T ^ 2) := by rw [mul_comm 2 b, pow_mul, hy]
      _ = D * (y ^ b * T) ^ 2 := by ring
  rw [h1, h2]

/-! ### Section 5: Tetrahedral & Simplex Pyramid Bridge (`2 / 3 / 5` Operational Pyramid Ladder) -/

/-- Operational tetrahedral (triangular-pyramid) sum built directly by stacking `x2HalfSum`:
`tetraSum n = ∑_{m=0}^{n} T(m + 1)`. Matches `PythagoreanPentagonalAndCubicSpawningBridge.tetNum n`
(`n(n + 1)(n + 2) / 6`) and `(n + 2).choose 3` identically. -/
def tetraSum (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), x2HalfSum (m + 1)

/-- Operational `x2HalfSum X` is identically the 2-simplex binomial `X.choose 2`. -/
theorem x2HalfSum_eq_choose_two (X : ℕ) : x2HalfSum X = X.choose 2 := by
  induction X with
  | zero => simp [x2HalfSum]
  | succ k ih =>
    unfold x2HalfSum
    rw [Finset.sum_range_succ, ← x2HalfSum, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Operational `tetraSum n` is identically the 3-simplex binomial `(n + 2).choose 3`,
satisfies `6 * tetraSum n = n * (n + 1) * (n + 2)`, and equals `n * (n + 1) * (n + 2) / 6`
(`PythagoreanPentagonalAndCubicSpawningBridge.tetNum n`). -/
theorem tetraSum_eq_choose_three_and_closed_form (n : ℕ) :
    tetraSum n = (n + 2).choose 3 ∧
    6 * tetraSum n = n * (n + 1) * (n + 2) ∧
    tetraSum n = n * (n + 1) * (n + 2) / 6 := by
  have h6 : 6 * tetraSum n = n * (n + 1) * (n + 2) := by
    induction n with
    | zero => simp [tetraSum, x2HalfSum]
    | succ k ih =>
      unfold tetraSum
      rw [Finset.sum_range_succ, ← tetraSum]
      have ht := two_mul_x2HalfSum_succ (k + 1)
      nlinarith
  have hch : tetraSum n = (n + 2).choose 3 := by
    clear h6
    induction n with
    | zero => simp [tetraSum, x2HalfSum]
    | succ k ih =>
      unfold tetraSum
      rw [Finset.sum_range_succ, ← tetraSum, ih, x2HalfSum_eq_choose_two,
        Nat.choose_succ_succ (k + 2) 2, add_comm]
  refine ⟨hch, h6, ?_⟩
  rw [← h6, Nat.mul_div_right _ (by norm_num)]

/-- Predecessor shift: `tetraSum (X - 1) = ∑_{m < X} T(m + 1)` for every `X : ℕ`. -/
theorem tetraSum_pred_eq_sum_range (X : ℕ) :
    tetraSum (X - 1) = ∑ m ∈ Finset.range X, x2HalfSum (m + 1) := by
  cases X with
  | zero => simp [tetraSum, x2HalfSum]
  | succ k => rfl

/-- Centered hexagonal shell identity linking `cube_succ_eq_add_tShell` to
`PythagoreanPentagonalAndCubicSpawningBridge.centeredHex (m + 1) = 3(m + 1)m + 1`. -/
theorem cube_tShell_eq_centeredHex_form (m : ℕ) :
    6 * x2HalfSum (m + 1) + 1 = 3 * (m + 1) * m + 1 := by
  have ht := two_mul_x2HalfSum_succ m
  nlinarith

/-- **Direct All-`X` Tetrahedral Twin of `X^2 = 2 T(X) + X`:**
Just as squares sum 1D integers into `T(X)`, every cube sums 2D triangular numbers into `tetraSum (X - 1)`:
`X^3 = 6 * tetraSum (X - 1) + X = 6 * (∑_{m < X} T(m + 1)) + X` for ALL `X : ℕ` (generalizing
`cubicCoord_tet_and_spawning` from 6-rough `a` to every natural number). -/
theorem cube_eq_six_mul_tetraSum_pred_add_self (X : ℕ) :
    X ^ 3 = 6 * tetraSum (X - 1) + X ∧
    X ^ 3 = 6 * (∑ m ∈ Finset.range X, x2HalfSum (m + 1)) + X := by
  have h := cube_diff_eq_tShell_sum (Nat.zero_le X)
  rw [zero_pow (by norm_num : 3 ≠ 0), Nat.sub_zero, Nat.sub_zero, Nat.Ico_zero_eq_range] at h
  rw [tetraSum_pred_eq_sum_range]
  exact ⟨h, h⟩

/-- **1–4–1 Tetrahedral Cube-Pyramid Dissection (`∀ X : ℕ`):**
Every cube decomposes identically into `1 + 4 + 1 = 6` adjacent triangular pyramids:
`X^3 = tetraSum X + 4 * tetraSum (X - 1) + tetraSum (X - 2)`. -/
theorem cube_eq_tetraSum_one_four_one (X : ℕ) :
    X ^ 3 = tetraSum X + 4 * tetraSum (X - 1) + tetraSum (X - 2) := by
  rcases X with _ | _ | k
  · simp [tetraSum, x2HalfSum]
  · simp [tetraSum, x2HalfSum, Finset.sum_range_succ]
  · have h2 := (tetraSum_eq_choose_three_and_closed_form (k + 2)).2.1
    have h1 := (tetraSum_eq_choose_three_and_closed_form (k + 1)).2.1
    have h0 := (tetraSum_eq_choose_three_and_closed_form k).2.1
    have hs1 : k + 2 - 1 = k + 1 := rfl
    have hs2 : k + 2 - 2 = k := rfl
    rw [hs1, hs2]
    nlinarith

/-- **Square Pyramid = Two Adjacent Tetrahedra (`∀ X : ℕ`):**
`∑_{k=0}^{X} k^2 = tetraSum X + tetraSum (X - 1)`. -/
theorem sum_sq_eq_tetraSum_add_pred (X : ℕ) :
    ∑ k ∈ Finset.range (X + 1), k ^ 2 = tetraSum X + tetraSum (X - 1) := by
  induction X with
  | zero => simp [tetraSum, x2HalfSum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep1 : tetraSum (k + 1) = tetraSum k + x2HalfSum (k + 2) := by
      unfold tetraSum; rw [Finset.sum_range_succ]
    have hstep0 : tetraSum k = tetraSum (k - 1) + x2HalfSum (k + 1) := by
      rw [tetraSum_pred_eq_sum_range k]
      unfold tetraSum
      rw [Finset.sum_range_succ]
    have ht1 := two_mul_x2HalfSum_succ k
    have ht2 := two_mul_x2HalfSum_succ (k + 1)
    have hpred : k + 1 - 1 = k := rfl
    rw [hpred, hstep1]
    nlinarith

/-- **Nicomachus's Cube-Pyramid Sum = Squared Triangular (`∀ X : ℕ`):**
`∑_{k=0}^{X} k^3 = T(X + 1)^2` (immediate telescope of `cube_eq_triangular_yTrim_sum`). -/
theorem sum_cube_eq_sq_x2HalfSum (X : ℕ) :
    ∑ k ∈ Finset.range (X + 1), k ^ 3 = x2HalfSum (X + 1) ^ 2 := by
  induction X with
  | zero => simp [x2HalfSum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, (cube_eq_triangular_yTrim_sum (k + 1)).2]

private theorem twentyfour_mul_choose_four (n : ℕ) :
    24 * (n + 4).choose 4 = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, Nat.choose_succ_succ (k + 4) 3]
    have h3 := (tetraSum_eq_choose_three_and_closed_form (k + 2)).1
    have h6 := (tetraSum_eq_choose_three_and_closed_form (k + 2)).2.1
    rw [show k + 2 + 2 = k + 4 by ring] at h3
    rw [← h3]
    nlinarith

/-- **Squared-Triangular Pyramid Identity (`∀ X : ℕ`):**
`∑_{m < X} T(m + 1)^2 = 6 * (X + 2).choose 5 + tetraSum (X - 1)`. -/
theorem sum_sq_x2HalfSum_eq_six_mul_choose_add_tetra (X : ℕ) :
    ∑ m ∈ Finset.range X, x2HalfSum (m + 1) ^ 2 = 6 * (X + 2).choose 5 + tetraSum (X - 1) := by
  induction X with
  | zero =>
    have hch : (2 : ℕ).choose 5 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
    simp [hch, tetraSum, x2HalfSum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + 2 = (k + 2) + 1 by ring,
      Nat.choose_succ_succ (k + 2) 4, tetraSum_pred_eq_sum_range (k + 1),
      Finset.sum_range_succ, ← tetraSum_pred_eq_sum_range k]
    have hstep : 6 * (k + 2).choose 4 + x2HalfSum (k + 1) = x2HalfSum (k + 1) ^ 2 := by
      rcases k with _ | _ | j
      · have hch : (2 : ℕ).choose 4 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
        simp [hch, x2HalfSum]
      · simp [x2HalfSum, Finset.sum_range_succ]
      · have h24 := twentyfour_mul_choose_four j
        have ht := two_mul_x2HalfSum_succ (j + 2)
        have h4 : 4 * x2HalfSum (j + 3) ^ 2 = ((j + 2) * (j + 3)) ^ 2 := by nlinarith
        have hj4 : j + 2 + 2 = j + 4 := by ring
        rw [hj4]
        nlinarith
    linarith

/-- **Degree-5 Centered Simplex & Tetrahedral Ladder (`∀ X : ℕ`):**
Subtraction-free continuation of `X^2 = 2 T(X) + X` and `X^3 = 6 * tetraSum (X - 1) + X`
preserving the exact lingering `+ X`:
`X^5 = 120 * (X + 2).choose 5 + 30 * tetraSum (X - 1) + X`. -/
theorem fifth_eq_simplex5_tetra_self (X : ℕ) :
    X ^ 5 = 120 * (X + 2).choose 5 + 30 * tetraSum (X - 1) + X := by
  have h60 := fifth_cube_sixty_ruler_single X
  have h3 := (cube_eq_six_mul_tetraSum_pred_add_self X).1
  have hsq := sum_sq_x2HalfSum_eq_six_mul_choose_add_tetra X
  linarith

/-! ### Section 6: General Two-Sided `[L₀ + y, U₀ - y]` Symmetric `yTrim` Laws (`2 / 3 / 5`) -/

/-- **Degree `2` Unified Two-Sided `yTrim` Law (`L₀ + 2 * y ≤ U₀`):**
Unifies `OperationalBlockSums.yTrim_identity` (`L₀ = 0`) and `trapezoidSum_eq_sq_diff` (`y = 0`)
on an arbitrary interval `[L₀ + y, U₀ - y]` with `y`-invariant endpoint sum `L₀ + U₀`. -/
theorem sq_twoSided_yTrim_trimmed_and_restore {L₀ U₀ y : ℕ} (hy : L₀ + 2 * y ≤ U₀) :
    2 * (∑ k ∈ Finset.Icc (L₀ + y) (U₀ - y), k) + (L₀ + y) ^ 2 =
      (U₀ - y) ^ 2 + (L₀ + U₀) ∧
    2 * (∑ k ∈ Finset.Icc (L₀ + y) (U₀ - y), k) + 2 * y * (L₀ + U₀) + L₀ ^ 2 =
      U₀ ^ 2 + (L₀ + U₀) := by
  have hu : (U₀ - y) + y = U₀ := Nat.sub_add_cancel (by linarith)
  have hle : L₀ + y ≤ U₀ - y := Nat.le_sub_of_add_le (by linarith)
  have ht := trapezoidSum_eq_sq_diff (show L₀ + y ≤ (U₀ - y) + 1 by linarith)
  rw [trapezoidSum, Finset.Ico_add_one_right_eq_Icc] at ht
  have hsub : (U₀ - y + 1 - (L₀ + y)) + (L₀ + y) = U₀ - y + 1 := Nat.sub_add_cancel (by linarith)
  have h1 : (L₀ + y) ^ 2 = (L₀ + y) * (L₀ + y) := by ring
  have h2 : (U₀ - y + 1) * (U₀ - y + 1) = (U₀ - y) ^ 2 + 2 * (U₀ - y) + 1 := by ring
  have htrim : 2 * (∑ k ∈ Finset.Icc (L₀ + y) (U₀ - y), k) + (L₀ + y) ^ 2 =
      (U₀ - y) ^ 2 + (L₀ + U₀) := by linarith
  have hrest : (U₀ - y) ^ 2 + 2 * y * (L₀ + U₀) + L₀ ^ 2 = U₀ ^ 2 + (L₀ + y) ^ 2 := by
    rw [← hu, Nat.add_sub_cancel]; ring
  exact ⟨htrim, by linarith⟩

/-- **Degree `2` Specialization 1 (`[A + y, A + B - y]`, `2 * y ≤ B`):**
Shifting the lower endpoint to `A + y` updates the endpoint sum to `2 * A + B`, yielding
`(A + B - y)^2 - (A + y)^2` (trimmed) and `(A + B)^2 - A^2` (restored). -/
theorem sq_twoSided_yTrim_shifted_add_range {A B y : ℕ} (hy : 2 * y ≤ B) :
    2 * (∑ k ∈ Finset.Icc (A + y) (A + B - y), k) + (A + y) ^ 2 =
      (A + B - y) ^ 2 + (2 * A + B) ∧
    2 * (∑ k ∈ Finset.Icc (A + y) (A + B - y), k) + 2 * y * (2 * A + B) + A ^ 2 =
      (A + B) ^ 2 + (2 * A + B) ∧
    2 * (∑ k ∈ Finset.Icc (A + y) (A + B - y), k) + 2 * y * (2 * A + B) =
      ((A + B) ^ 2 - A ^ 2) + (2 * A + B) := by
  have h := sq_twoSided_yTrim_trimmed_and_restore (L₀ := A) (U₀ := A + B) (y := y) (by linarith)
  have hsum : A + (A + B) = 2 * A + B := by ring
  rw [hsum] at h
  have hsq : A ^ 2 ≤ (A + B) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right A B) 2
  have hdiff : ((A + B) ^ 2 - A ^ 2) + A ^ 2 = (A + B) ^ 2 := Nat.sub_add_cancel hsq
  exact ⟨h.1, h.2, by linarith⟩

/-- **Degree `2` Specialization 2 (`[B + y, A - y]`, `B + 2 * y ≤ A`):**
Keeping the original endpoint sum `A + B` intact yields `(A - y)^2 - (B + y)^2` (trimmed)
and exact difference of squares `A^2 - B^2` (restored). -/
theorem sq_twoSided_yTrim_diff_range {A B y : ℕ} (hy : B + 2 * y ≤ A) :
    2 * (∑ k ∈ Finset.Icc (B + y) (A - y), k) + (B + y) ^ 2 =
      (A - y) ^ 2 + (A + B) ∧
    2 * (∑ k ∈ Finset.Icc (B + y) (A - y), k) + 2 * y * (A + B) + B ^ 2 =
      A ^ 2 + (A + B) ∧
    2 * (∑ k ∈ Finset.Icc (B + y) (A - y), k) + 2 * y * (A + B) =
      (A ^ 2 - B ^ 2) + (A + B) := by
  have h := sq_twoSided_yTrim_trimmed_and_restore (L₀ := B) (U₀ := A) (y := y) hy
  rw [Nat.add_comm B A] at h
  have hsq : B ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by linarith) 2
  have hdiff : (A ^ 2 - B ^ 2) + B ^ 2 = A ^ 2 := Nat.sub_add_cancel hsq
  exact ⟨h.1, h.2, by linarith⟩

/-- **Degree `3` Two-Sided `T`-Shell Difference & Restore Law (`L₀ + 2 * y ≤ U₀`):**
Symmetric `y`-trim on `Ico (L₀ + y) (U₀ - y)` telescopes to `(U₀ - y)^3 - (L₀ + y)^3` and
restores `U₀^3 - L₀^3` cleanly without subtraction. -/
theorem cube_twoSided_yTrim_tShell_and_restore {L₀ U₀ y : ℕ} (hy : L₀ + 2 * y ≤ U₀) :
    (∑ m ∈ Finset.Ico (L₀ + y) (U₀ - y), (6 * x2HalfSum (m + 1) + 1)) + (L₀ + y) ^ 3 =
      (U₀ - y) ^ 3 ∧
    (∑ m ∈ Finset.Ico (L₀ + y) (U₀ - y), (6 * x2HalfSum (m + 1) + 1)) +
      3 * U₀ * y * (U₀ - y) + 3 * L₀ * y * (L₀ + y) + 2 * y ^ 3 + L₀ ^ 3 = U₀ ^ 3 := by
  have hle : L₀ + y ≤ U₀ - y := Nat.le_sub_of_add_le (by linarith)
  have htel := sum_Ico_of_step (f := fun m => m ^ 3) cube_succ_eq_add_tShell hle
  have hblock :
      (∑ m ∈ Finset.Ico (L₀ + y) (U₀ - y), (6 * x2HalfSum (m + 1) + 1)) + (L₀ + y) ^ 3 =
        (U₀ - y) ^ 3 := by linarith
  have hu : (U₀ - y) + y = U₀ := Nat.sub_add_cancel (by linarith)
  have hU : (U₀ - y) ^ 3 + 3 * U₀ * y * (U₀ - y) + y ^ 3 = U₀ ^ 3 := by
    rw [← hu, Nat.add_sub_cancel]; ring
  have hL : (L₀ + y) ^ 3 = L₀ ^ 3 + 3 * L₀ * y * (L₀ + y) + y ^ 3 := by ring
  exact ⟨hblock, by linarith⟩

/-- **Degree `5` Two-Sided `T`-Shell Difference & Restore Law (`L₀ + 2 * y ≤ U₀`):**
Symmetric `y`-trim on `Ico (L₀ + y) (U₀ - y)` telescopes to `(U₀ - y)^5 - (L₀ + y)^5` and
restores `U₀^5 - L₀^5` with Eisenstein quadratic factors on both shoulders. -/
theorem fifth_twoSided_yTrim_tShell_and_restore {L₀ U₀ y : ℕ} (hy : L₀ + 2 * y ≤ U₀) :
    (∑ m ∈ Finset.Ico (L₀ + y) (U₀ - y),
        (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1)) + (L₀ + y) ^ 5 =
      (U₀ - y) ^ 5 ∧
    (∑ m ∈ Finset.Ico (L₀ + y) (U₀ - y),
        (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1)) +
      5 * U₀ * y * (U₀ - y) * ((U₀ - y) ^ 2 + y * (U₀ - y) + y ^ 2) +
      5 * L₀ * y * (L₀ + y) * (L₀ ^ 2 + y * L₀ + y ^ 2) +
      2 * y ^ 5 + L₀ ^ 5 = U₀ ^ 5 := by
  have hle : L₀ + y ≤ U₀ - y := Nat.le_sub_of_add_le (by linarith)
  have htel := sum_Ico_of_step (f := fun m => m ^ 5) fifth_succ_eq_add_tShell hle
  have hblock :
      (∑ m ∈ Finset.Ico (L₀ + y) (U₀ - y),
          (20 * x2HalfSum (m + 1) ^ 2 + 10 * x2HalfSum (m + 1) + 1)) + (L₀ + y) ^ 5 =
        (U₀ - y) ^ 5 := by linarith
  have hu : (U₀ - y) + y = U₀ := Nat.sub_add_cancel (by linarith)
  have hU : (U₀ - y) ^ 5 +
      5 * U₀ * y * (U₀ - y) * ((U₀ - y) ^ 2 + y * (U₀ - y) + y ^ 2) + y ^ 5 = U₀ ^ 5 := by
    rw [← hu, Nat.add_sub_cancel]; ring
  have hL : (L₀ + y) ^ 5 =
      L₀ ^ 5 + 5 * L₀ * y * (L₀ + y) * (L₀ ^ 2 + y * L₀ + y ^ 2) + y ^ 5 := by ring
  exact ⟨hblock, by linarith⟩

/-- **Degree `3` Odd-Power Sum Twin (`L₀ + 2 * y ≤ U₀`):**
Preserves `S = L₀ + U₀` invariance under symmetric trimming:
`(U₀ - y)^3 + (L₀ + y)^3 + 3 * y * (L₀ + U₀) * (U₀ - L₀ - y) = U₀^3 + L₀^3`. -/
theorem cube_twoSided_yTrim_sum_twin {L₀ U₀ y : ℕ} (hy : L₀ + 2 * y ≤ U₀) :
    (U₀ - y) ^ 3 + (L₀ + y) ^ 3 + 3 * y * (L₀ + U₀) * (U₀ - L₀ - y) = U₀ ^ 3 + L₀ ^ 3 := by
  set d : ℕ := U₀ - (L₀ + 2 * y)
  have hd : d + (L₀ + 2 * y) = U₀ := Nat.sub_add_cancel hy
  have hUy : U₀ - y = L₀ + y + d := Nat.sub_eq_of_eq_add (by linarith)
  have hULy : U₀ - L₀ - y = y + d := by
    rw [Nat.sub_sub]
    exact Nat.sub_eq_of_eq_add (by linarith)
  rw [hUy, hULy, ← hd]
  ring

/-- **Degree `5` Odd-Power Sum Twin (`L₀ + 2 * y ≤ U₀`):**
Preserves `S = L₀ + U₀` invariance with the exact subtraction-free symmetric quadratic factor
`F = U₀ * (U₀ - y) + L₀ * (L₀ + y) + y ^ 2` satisfying
`F + U₀ * L₀ + (U₀ - y) * (L₀ + y) = (L₀ + U₀) ^ 2`, together with the equivalent moved-to-LHS
form in terms of `(L₀ + U₀) ^ 2`. -/
theorem fifth_twoSided_yTrim_sum_twin {L₀ U₀ y : ℕ} (hy : L₀ + 2 * y ≤ U₀) :
    (U₀ * (U₀ - y) + L₀ * (L₀ + y) + y ^ 2) + U₀ * L₀ + (U₀ - y) * (L₀ + y) =
      (L₀ + U₀) ^ 2 ∧
    (U₀ - y) ^ 5 + (L₀ + y) ^ 5 +
      5 * y * (L₀ + U₀) * (U₀ - L₀ - y) * (U₀ * (U₀ - y) + L₀ * (L₀ + y) + y ^ 2) =
      U₀ ^ 5 + L₀ ^ 5 ∧
    (U₀ - y) ^ 5 + (L₀ + y) ^ 5 +
      5 * y * (L₀ + U₀) * (U₀ - L₀ - y) * (L₀ + U₀) ^ 2 =
      U₀ ^ 5 + L₀ ^ 5 +
        5 * y * (L₀ + U₀) * (U₀ - L₀ - y) * (U₀ * L₀ + (U₀ - y) * (L₀ + y)) := by
  set d : ℕ := U₀ - (L₀ + 2 * y)
  have hd : d + (L₀ + 2 * y) = U₀ := Nat.sub_add_cancel hy
  have hUy : U₀ - y = L₀ + y + d := Nat.sub_eq_of_eq_add (by linarith)
  have hULy : U₀ - L₀ - y = y + d := by
    rw [Nat.sub_sub]
    exact Nat.sub_eq_of_eq_add (by linarith)
  rw [hUy, hULy, ← hd]
  refine ⟨by ring, by ring, by ring⟩

end ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
