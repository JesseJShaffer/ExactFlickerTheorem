import Goldbach.Research.LegendreFirstOwner.LegendreKlein4R1BilinearAndCascadedSubwheelBridge
import RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge
noncomputable section

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
open ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {a b k x n d N P : ℕ}

/-!
# Unconditional Klein-4 `R1` (`q ≡ 1 mod 12`) `heightRate` Ceilings & All-`N` `824.60 / 477.40 / 412.30` Walls (`v3.79.0`)

Analytic (`Compiled ℝ/ℂ folder`, zero forbidden tokens) unconditional discharge of the `hrho`
hypothesis across ALL FOUR upgraded `v3.78.0` Legendre walls in
`LegendreKlein4R1BilinearAndCascadedSubwheelBridge`:

1. **Primitive Character `χ₁₂` Factorial-Convolution Bounds (`charLSum`, `charTSum`, `charSMass`):**
   - Exact prefix level `∑_{j=1}^n chi12Z j ∈ {-1, 0, 1}` yields `∑_{j=8}^n chi12Z j ≥ 0` (`∀ n ≥ 7`),
     giving **`23 / 35 ≤ charLSum chi12Z b`** (`∀ b ≥ 1`, attained at `b = 7`).
   - Exact `∑_{j=1}^{11} chi12Z j = 0` gives window bound `≤ 1` past `11`, locking
     **`|∑_{j=1}^b chi12Z j * (log j / j)| ≤ 5 / 8`** (`∀ b ≥ 1`) with elementary `log 2` & `log 3` bounds.
   - Combined with `|∑_{Ioc a b} chi12Z| ≤ 2`, gives **`|charSMass chi12Z x| ≤ 71 / 10`** (`∀ x ≥ 1`).
2. **Klein-4 `R1` Quarter-Bank `heightRate` Ceiling (`∀ 3 ≤ a ≤ b`):**
   Using `1 + χ₄ + χ₃ + χ₁₂ = 4 · 1_{R1}` together with `|S₄| ≤ 57/16`, `|S₃| ≤ 19/4`, `|S₁₂| ≤ 71/10`:
     `heightRate (quadPrimes r1Accept a b) ≤ (1 / 4) * log (log b / log a) + (17 / 2) / log a`.
3. **Unconditional All-`N` Discharge of ALL FOUR `v3.78.0` Legendre Walls (ZERO `hrho`!):**
   - **Wall `824.60 / 849.72`** (`R1 @ icbrtNat (N^2 + 2*N)`, `ρ ≤ 11/100`): **`N ≥ 2 ^ 2190`** (`16.8×` Astra!)
   - **Wall `477.40`** (`R1 @ Nat.sqrt N`, `ρ ≤ 19/100`): **`N ≥ 2 ^ 1498`**
   - **Wall `412.30`** (`C₅ @ icbrtNat (N^2 + 2*N)`, `ρ ≤ 22/100`): **`N ≥ 2 ^ 684`**
   - **Wall `412.30`** (`C₃ @ icbrtNat (N^2 + 2*N)`, `ρ ≤ 22/100`): **`N ≥ 2 ^ 834`**
-/

-- ============================================================================
-- Section 1: Elementary `χ₁₂` Multiplicativity, Prefix Level & Damped Cut Helpers
-- ============================================================================

private lemma chi4Z_eq_chi4Nat (n : ℕ) : chi4Z n = chi4Nat n := rfl
private lemma chi3Z_eq_chi3Nat (n : ℕ) : chi3Z n = chi3Nat n := rfl

/-- Complete multiplicativity of `chi12Z = chi4Z * chi3Z`. -/
theorem chi12Z_mul (a b : ℕ) : chi12Z (a * b) = chi12Z a * chi12Z b := by
  unfold chi12Z
  rw [chi4Z_eq_chi4Nat, chi3Z_eq_chi3Nat, chi4Nat_mul, chi3Nat_mul]
  rw [← chi4Z_eq_chi4Nat, ← chi4Z_eq_chi4Nat, ← chi3Z_eq_chi3Nat, ← chi3Z_eq_chi3Nat]
  ring

/-- Pointwise bound `|chi12Z n| ≤ 1` for all `n : ℕ`. -/
theorem abs_chi12Z_le_one (n : ℕ) : |chi12Z n| ≤ 1 := by
  unfold chi12Z
  rw [abs_mul, chi4Z_eq_chi4Nat, chi3Z_eq_chi3Nat]
  have h4 := abs_chi4Nat_le_one n
  have h3 := abs_chi3Nat_le_one n
  nlinarith [abs_nonneg (chi4Nat n), abs_nonneg (chi3Nat n)]

/-- `Ioc` window sum bound `|∑ j ∈ Ioc a b, chi12Z j| ≤ 2` directly from `chi12Z_interval_sum_abs_le_two`. -/
theorem abs_sum_Ioc_chi12Z_le_two (a b : ℕ) : |∑ j ∈ Ioc a b, chi12Z j| ≤ 2 := by
  have heq : Ioc a b = Ico (a + 1) (b + 1) := by
    ext j; simp only [mem_Ioc, mem_Ico]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  rw [heq]
  exact chi12Z_interval_sum_abs_le_two (a + 1) (b + 1)

/-- Exact periodic prefix level of `∑_{j=1}^n chi12Z j` (takes values in `{-1, 0, 1}`). -/
def chi12Level (n : ℕ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 then 1
  else if n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 then -1
  else 0

private lemma sum_Icc_chi12Z_eq_level (n : ℕ) :
    ∑ j ∈ Icc 1 n, chi12Z j = chi12Level n := by
  induction n with
  | zero => simp [chi12Level]
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos k), ih]
    have hlt : k % 12 < 12 := Nat.mod_lt k (by norm_num)
    have hmod1 : (k + 1) % 12 = (k % 12 + 1) % 12 := by rw [Nat.add_mod]
    have hchi : chi12Z (k + 1) = chi12Z ((k % 12 + 1) % 12) := by
      unfold chi12Z chi4Z chi3Z
      have h4a : (k + 1) % 4 = ((k + 1) % 12) % 4 := by
        rw [show (12 : ℕ) = 4 * 3 by norm_num, Nat.mod_mul_right_mod]
      have h3a : (k + 1) % 3 = ((k + 1) % 12) % 3 := by
        rw [show (12 : ℕ) = 3 * 4 by norm_num, Nat.mod_mul_right_mod]
      rw [h4a, h3a, hmod1]
    rw [hchi]
    unfold chi12Level
    rw [hmod1]
    generalize hr : k % 12 = r at hlt ⊢
    interval_cases r <;> norm_num [chi12Z, chi4Z, chi3Z]

private lemma chi12Level_abs_le_one (n : ℕ) : |chi12Level n| ≤ 1 := by
  unfold chi12Level
  split_ifs <;> norm_num

private lemma sum_Icc_add_Ioc' (f : ℕ → ℝ) (hab : a ≤ b) :
    (∑ j ∈ Icc 1 a, f j) + ∑ j ∈ Ioc a b, f j = ∑ j ∈ Icc 1 b, f j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [sum_Icc_succ_top (Nat.succ_pos j), sum_Ioc_succ_top hj, ← add_assoc, ih]

private lemma damped_cut_upper' (f w : ℕ → ℝ) {C : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ n, a ≤ n → n ≤ b → ∑ j ∈ Ioc a n, f j ≤ C)
    (hp : 0 ≤ w (b + 1)) (hw : ∀ j, a < j → w (j + 1) ≤ w j) :
    ∑ j ∈ Ioc a b, f j * w j ≤ C * w (a + 1) := by
  have hstep (n : ℕ) (hn : a ≤ n) (hnb : n ≤ b) :
      ∑ j ∈ Ioc a n, f j * w j ≤ C * w (a + 1) + ((∑ j ∈ Ioc a n, f j) - C) * w (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hkb := (Nat.le_succ k).trans hnb
      rw [sum_Ioc_succ_top hk, sum_Ioc_succ_top hk]
      have hsum := hf (k + 1) (hk.trans (Nat.le_succ k)) hnb
      rw [sum_Ioc_succ_top hk] at hsum
      have hprod : 0 ≤ (C - (∑ j ∈ Ioc a k, f j + f (k + 1))) * (w (k + 1) - w (k + 1 + 1)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (hw (k + 1) (Nat.lt_succ_of_le hk)))
      linarith [ih hkb]
  exact (hstep b hab le_rfl).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf b hab le_rfl)) hp))

private lemma damped_char_cut_bound (χ : ℕ → ℤ) (w : ℕ → ℝ) {M : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hwin : ∀ n, |∑ j ∈ Ioc a n, (χ j : ℝ)| ≤ M)
    (hp : 0 ≤ w (b + 1)) (hw : ∀ j, a < j → w (j + 1) ≤ w j) :
    |∑ j ∈ Ioc a b, (χ j : ℝ) * w j| ≤ M * w (a + 1) := by
  apply abs_le.mpr
  constructor
  · have hlo := damped_cut_upper' (fun j => -(χ j : ℝ)) w (C := M) hab
      (fun n _ _ => by rw [sum_neg_distrib]; linarith [(abs_le.mp (hwin n)).1]) hp hw
    simp only [neg_mul, sum_neg_distrib] at hlo
    linarith
  · have hhi := damped_cut_upper' (fun j => (χ j : ℝ)) w (C := M) hab
      (fun n _ _ => (abs_le.mp (hwin n)).2) hp hw
    linarith

private lemma mangoldtReal_nonneg_r1 (d : ℕ) : 0 ≤ mangoldtReal d := by
  unfold mangoldtReal
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime h.ne_one).one_le)
  · exact le_rfl

-- ============================================================================
-- Section 2: Sharp `L₁₂(b) ≥ 23/35`, `|T₁₂(b)| ≤ 5/8` & `|S₁₂(x)| ≤ 71/10`
-- ============================================================================

/-- **HEADLINE 1A — Exact Lower Bound `23 / 35 ≤ charLSum chi12Z b` for ALL `b ≥ 1`:**
attained at `b = 7` (`1 - 1/5 - 1/7 = 23/35`), since `∑_{j=8}^n chi12Z j = chi12Level n + 1 ≥ 0`! -/
theorem charLSum_chi12_ge (hb : 0 < b) : (23 / 35 : ℝ) ≤ charLSum chi12Z b := by
  have hlow (m : ℕ) (h1 : 0 < m) (h7 : m ≤ 7) : (23 / 35 : ℝ) ≤ charLSum chi12Z m := by
    interval_cases m <;> norm_num [charLSum, sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
  rcases le_or_gt b 7 with hle | hgt
  · exact hlow b hb hle
  · have h7eq : charLSum chi12Z 7 = 23 / 35 := by
      norm_num [charLSum, sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
    have hwin (n : ℕ) (h7n : 7 ≤ n) (_ : n ≤ b) : ∑ j ∈ Ioc 7 n, -(chi12Z j : ℝ) ≤ 0 := by
      have hadd := sum_Icc_add_Ioc' (fun j => (chi12Z j : ℝ)) h7n
      have hs7 : ∑ j ∈ Icc 1 7, (chi12Z j : ℝ) = -1 := by
        norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      have hsn : ∑ j ∈ Icc 1 n, (chi12Z j : ℝ) = (chi12Level n : ℝ) := by
        exact_mod_cast sum_Icc_chi12Z_eq_level n
      have hge : (-1 : ℝ) ≤ (chi12Level n : ℝ) := by
        exact_mod_cast (abs_le.mp (chi12Level_abs_le_one n)).1
      rw [sum_neg_distrib]; linarith
    have hd := damped_cut_upper' (fun j => -(chi12Z j : ℝ)) (fun j => (j : ℝ)⁻¹) (C := 0) hgt.le
      hwin (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    simp only [neg_mul, sum_neg_distrib, zero_mul] at hd
    have hsplit := sum_Icc_add_Ioc' (fun j => (chi12Z j : ℝ) / (j : ℝ)) hgt.le
    have heq : ∑ j ∈ Ioc 7 b, (chi12Z j : ℝ) * (j : ℝ)⁻¹ =
        ∑ j ∈ Ioc 7 b, (chi12Z j : ℝ) / (j : ℝ) :=
      sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    unfold charLSum at h7eq ⊢; linarith

private lemma log_five_le : Real.log (5 : ℝ) ≤ 1637 / 1000 := by
  have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (5 : ℝ) / 4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hstep
  linarith [log_two_atanh_threeTerm_sandwich.2]

private lemma log_seven_le : Real.log (7 : ℝ) ≤ 1959 / 1000 := by
  have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (7 : ℝ) / 6 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hstep
  linarith [log_two_atanh_threeTerm_sandwich.2, log_three_sandwich.2]

private lemma log_eleven_ge : (2196 / 1000 : ℝ) ≤ Real.log (11 : ℝ) := by
  have h1 : Real.log (9 : ℝ) ≤ Real.log (11 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
  have h9 : Real.log (9 : ℝ) = 2 * Real.log (3 : ℝ) := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
  linarith [log_three_sandwich.1]

private lemma log_eleven_le : Real.log (11 : ℝ) ≤ 249 / 100 := by
  have h1 : Real.log (11 : ℝ) ≤ Real.log (12 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
  have h12 : Real.log (12 : ℝ) = 2 * Real.log (2 : ℝ) + Real.log (3 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  linarith [log_two_atanh_threeTerm_sandwich.2, log_three_sandwich.2]

private lemma log_twelve_le : Real.log (12 : ℝ) ≤ 2486 / 1000 := by
  have h12 : Real.log (12 : ℝ) = 2 * Real.log (2 : ℝ) + Real.log (3 : ℝ) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  linarith [log_two_atanh_threeTerm_sandwich.2, log_three_sandwich.2]

/-- **HEADLINE 1B — Sharp `|T₁₂(b)| ≤ 5 / 8` Ceiling for ALL `b ≥ 1`:**
uses exact cancellation `∑_{j=1}^{11} chi12Z j = 0` so the tail past `11` has window bound `≤ 1`! -/
theorem charTSum_chi12_abs_le (hb : 0 < b) :
    |∑ j ∈ Icc 1 b, (chi12Z j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ 5 / 8 := by
  have h5_nn : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
  have h7_nn : 0 ≤ Real.log (7 : ℝ) := Real.log_nonneg (by norm_num)
  have h5_u := log_five_le
  have h7_u := log_seven_le
  have h11_l := log_eleven_ge
  have h11_u := log_eleven_le
  have h12_u := log_twelve_le
  have h11eq : ∑ j ∈ Icc 1 11, (chi12Z j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)) =
      -(Real.log (5 : ℝ) / 5) - Real.log (7 : ℝ) / 7 + Real.log (11 : ℝ) / 11 := by
    norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
    ring
  rcases le_or_gt b 11 with hle | hgt
  · interval_cases b
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [h11eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsplit := sum_Icc_add_Ioc' (fun j => (chi12Z j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))) hgt.le
    have hwin11 (n : ℕ) : |∑ j ∈ Ioc 11 n, (chi12Z j : ℝ)| ≤ 1 := by
      rcases le_or_gt n 11 with hn | hn
      · rw [Finset.Ioc_eq_empty (by linarith)]; simp
      · have hadd := sum_Icc_add_Ioc' (fun j => (chi12Z j : ℝ)) hn.le
        have hs11 : ∑ j ∈ Icc 1 11, (chi12Z j : ℝ) = 0 := by
          norm_num [sum_Icc_succ_top, chi12Z, chi4Z, chi3Z]
        have hsn : ∑ j ∈ Icc 1 n, (chi12Z j : ℝ) = (chi12Level n : ℝ) := by
          exact_mod_cast sum_Icc_chi12Z_eq_level n
        have heq : ∑ j ∈ Ioc 11 n, (chi12Z j : ℝ) = (chi12Level n : ℝ) := by linarith
        rw [heq]
        exact_mod_cast chi12Level_abs_le_one n
    have htail := damped_char_cut_bound chi12Z (fun j => Real.log (j : ℝ) / (j : ℝ)) (M := 1) hgt.le
      hwin11 (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    norm_num at htail
    have ht_bds := abs_le.mp htail
    rw [← hsplit, h11eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **HEADLINE 1C — Sharp `χ₁₂` Von Mangoldt Mass Ceiling (`|S₁₂(x)| ≤ 71 / 10` for ALL `x ≥ 1`):**
generalizes `char_SMass_abs_le` cleanly to `|∑_{Ioc} χ₁₂| ≤ 2` (`(4 + 5/8) / (23/35) = 1295/184 < 71/10`)! -/
theorem charSMass_chi12_abs_le (hx : 0 < x) : |charSMass chi12Z x| ≤ 71 / 10 := by
  have htail (u v : ℕ) (huv : u ≤ v) : |charLSum chi12Z v - charLSum chi12Z u| ≤ 2 / ((u : ℝ) + 1) := by
    have hh := damped_char_cut_bound chi12Z (fun j => (j : ℝ)⁻¹) (M := 2) huv
      (fun n => by exact_mod_cast abs_sum_Ioc_chi12Z_le_two u n) (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    unfold charLSum
    rw [← sum_Icc_add_Ioc' (fun j => (chi12Z j : ℝ) / (j : ℝ)) huv, add_sub_cancel_left]
    simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hh
  have hprice (d : ℕ) (hd : d ∈ Icc 1 x) :
      |((chi12Z d : ℝ) * mangoldtReal d / (d : ℝ)) * (charLSum chi12Z x - charLSum chi12Z (x / d))| ≤
        2 * (mangoldtReal d / (x : ℝ)) := by
    have hdp : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdp
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have h1 : |(chi12Z d : ℝ) * mangoldtReal d / (d : ℝ)| ≤ mangoldtReal d / (d : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg (mangoldtReal_nonneg_r1 d), abs_of_pos hdR]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (mangoldtReal_nonneg_r1 d) (by exact_mod_cast abs_chi12Z_le_one d)) hdR.le
    have h2 : |charLSum chi12Z x - charLSum chi12Z (x / d)| ≤ 2 * ((d : ℝ) / (x : ℝ)) := by
      refine (htail (x / d) x (Nat.div_le_self x d)).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxR]
      have hlt : (x : ℝ) < (d : ℝ) * (((x / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ x hdp
      linarith
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (mangoldtReal_nonneg_r1 d) hdR.le)).trans_eq ?_
    field_simp [hdR.ne', hxR.ne']
  set S := charSMass chi12Z x
  set T := ∑ d ∈ Icc 1 x, ((chi12Z d : ℝ) * mangoldtReal d / (d : ℝ)) * charLSum chi12Z (x / d)
  have hTb : |T| ≤ 5 / 8 := by
    unfold T; rw [← char_factorial_fold chi12Z chi12Z_mul x]; exact charTSum_chi12_abs_le hx
  have hdiff : |S * charLSum chi12Z x - T| ≤ 4 := by
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    unfold S T charSMass
    rw [sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ hd => hprice _ hd).trans ?_)
    rw [← mul_sum, ← sum_div, ← chebyshevPsi]
    have hpsi : chebyshevPsi x / (x : ℝ) ≤ 2 := (div_le_iff₀ hxR).mpr (chebyshev_psi_le_two_mul x)
    linarith
  have hLx : (23 / 35 : ℝ) ≤ charLSum chi12Z x := charLSum_chi12_ge hx
  have hLpos : 0 < charLSum chi12Z x := lt_of_lt_of_le (by norm_num) hLx
  have hprod : |S| * charLSum chi12Z x ≤ 4 + 5 / 8 := by
    rw [← abs_of_pos hLpos, ← abs_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).1, (abs_le.mp hTb).1],
      by linarith [(abs_le.mp hdiff).2, (abs_le.mp hTb).2]⟩
  have hdiv : |S| ≤ (4 + 5 / 8 : ℝ) / (23 / 35 : ℝ) :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 23 / 35)).mpr
      (le_trans (mul_le_mul_of_nonneg_left hLx (abs_nonneg S)) hprod)
  linarith

-- ============================================================================
-- Section 3: Klein-4 `R1` Quarter-Bank `heightRate` Ceiling & `3/2` Log-Ratio Lemma
-- ============================================================================

/-- **HEADLINE 2 — Unconditional Klein-4 `R1` Quarter-Bank `heightRate` Ceiling (`∀ 3 ≤ a ≤ b`):**
  `heightRate (quadPrimes r1Accept a b) ≤ (1 / 4) * log (log b / log a) + (17 / 2) / log a`! -/
theorem heightRate_r1Accept_le (ha : 3 ≤ a) (hab : a ≤ b) :
    (heightRate (quadPrimes r1Accept a b) : ℝ) ≤
      (1 / 4 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (17 / 2 : ℝ) / Real.log (a : ℝ) := by
  let sw : ℕ → ℝ := fun d =>
    (1 + (chi4Z d : ℝ) + (chi3Z d : ℝ) + (chi12Z d : ℝ)) * mangoldtReal d / (d : ℝ)
  let ls : ℕ → ℝ := fun d => Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)
  have h4 : 4 * (heightRate (quadPrimes r1Accept a b) : ℝ) ≤
      ∑ d ∈ Ioc a b, sw d * (Real.log (d : ℝ))⁻¹ := by
    unfold heightRate quadPrimes gapPrimes sw
    rw [Rat.cast_sum, mul_sum, sum_filter, sum_filter]
    refine sum_le_sum fun d hd => ?_
    have hd3 : 3 < d := lt_of_le_of_lt ha (mem_Ioc.mp hd).1
    have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by linarith)
    have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hdR
    have hs_nn : (0 : ℝ) ≤ 1 + (chi4Z d : ℝ) + (chi3Z d : ℝ) + (chi12Z d : ℝ) := by
      have hfac : (1 : ℝ) + (chi4Z d : ℝ) + (chi3Z d : ℝ) + (chi12Z d : ℝ) =
          (1 + (chi4Z d : ℝ)) * (1 + (chi3Z d : ℝ)) := by
        unfold chi12Z; push_cast; ring
      rw [hfac]
      have h4l : (-1 : ℝ) ≤ (chi4Z d : ℝ) := by
        rw [chi4Z_eq_chi4Nat]; exact_mod_cast (abs_le.mp (abs_chi4Nat_le_one d)).1
      have h3l : (-1 : ℝ) ≤ (chi3Z d : ℝ) := by
        rw [chi3Z_eq_chi3Nat]; exact_mod_cast (abs_le.mp (abs_chi3Nat_le_one d)).1
      exact mul_nonneg (by linarith) (by linarith)
    by_cases hp : d.Prime
    · have hlam : mangoldtReal d = Real.log (d : ℝ) := by
        rw [mangoldtReal, ite_eq_left hp.isPrimePow, hp.minFac_eq]
      have hchi : (1 : ℝ) + (chi4Z d : ℝ) + (chi3Z d : ℝ) + (chi12Z d : ℝ) =
          if r1Accept d then 4 else 0 := by
        exact_mod_cast r1_prime_indicator_eq_klein4_chars hp hd3
      rw [hlam, hchi]
      by_cases hacc : r1Accept d
      · simp only [hp, hacc, ↓reduceIte]
        push_cast
        field_simp [hlogd.ne', (show (d : ℝ) ≠ 0 by linarith)]
        exact le_rfl
      · simp only [hp, hacc, ↓reduceIte, zero_mul, zero_div, le_refl]
    · simp only [hp, ↓reduceIte]
      exact mul_nonneg (div_nonneg (mul_nonneg hs_nn (mangoldtReal_nonneg_r1 d)) (by positivity))
        (by positivity)
  set Btot : ℝ := 57 / 16 + 19 / 4 + 71 / 10
  have hband (m : ℕ) (hm : 0 < m) :
      -(1 + Btot) ≤ (∑ d ∈ Icc 1 m, sw d) - Real.log (m : ℝ) ∧
      (∑ d ∈ Icc 1 m, sw d) - Real.log (m : ℝ) ≤ 2 + Btot := by
    have hsplit : ∑ d ∈ Icc 1 m, sw d =
        recipPrimePowerMass m + charSMass chi4Nat m + charSMass chi3Nat m + charSMass chi12Z m := by
      unfold sw recipPrimePowerMass charSMass
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [chi4Z_eq_chi4Nat, chi3Z_eq_chi3Nat]; ring
    rw [hsplit]
    obtain ⟨hl, hu⟩ := reciprocal_primePower_log_sandwich hm
    obtain ⟨s4l, s4u⟩ := abs_le.mp (charSMass_chi4_abs_le hm)
    obtain ⟨s3l, s3u⟩ := abs_le.mp (charSMass_chi3_abs_le hm)
    obtain ⟨s12l, s12u⟩ := abs_le.mp (charSMass_chi12_abs_le hm)
    constructor <;> (dsimp only [Btot]; linarith)
  have hls_sum (m : ℕ) (ham : a ≤ m) : ∑ d ∈ Ioc a m, ls d = Real.log (m : ℝ) - Real.log (a : ℝ) := by
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ j hj ih => rw [sum_Ioc_succ_top hj, ih]; unfold ls; rw [Nat.add_sub_cancel]; ring
  have hls_damp : ∑ d ∈ Ioc a b, ls d * (Real.log (d : ℝ))⁻¹ ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    clear h4
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Ioc_succ_top hj]
      have hj2 : 2 ≤ j := le_trans (by norm_num) (ha.trans hj)
      have hjR : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by linarith)
      have hlj := Real.log_pos hjR
      have hlj1 := Real.log_pos (show (1 : ℝ) < ((j + 1 : ℕ) : ℝ) by push_cast; linarith)
      have hstep := Real.log_le_sub_one_of_pos (div_pos hlj hlj1)
      rw [Real.log_div hlj.ne' hlj1.ne', div_eq_mul_inv] at hstep
      have hterm : ls (j + 1) * (Real.log ((j + 1 : ℕ) : ℝ))⁻¹ ≤
          Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)) := by
        unfold ls; rw [Nat.add_sub_cancel, sub_mul, mul_inv_cancel₀ hlj1.ne']; linarith
      linarith
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by linarith)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by linarith)
  have hf (m : ℕ) (hm : a ≤ m) (_ : m ≤ b) : ∑ j ∈ Ioc a m, (sw j - ls j) ≤ 3 + 2 * Btot := by
    rw [sum_sub_distrib, hls_sum m hm]
    have ha0 : 0 < a := by linarith
    have hsum := sum_Icc_add_Ioc' sw hm
    linarith [(hband a ha0).1, (hband m (ha0.trans_le hm)).2]
  have hw (j : ℕ) (hj : a < j) : (Real.log ((j + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (j : ℝ))⁻¹ :=
    inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < j by linarith)))
      (Real.log_le_log (by exact_mod_cast (show 0 < j by linarith)) (by push_cast; linarith))
  have hp : 0 ≤ (Real.log ((b + 1 : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by push_cast; linarith))
  have hd := damped_cut_upper' (fun j => sw j - ls j) (fun d => (Real.log (d : ℝ))⁻¹) hab hf hp hw
  simp only [sub_mul, sum_sub_distrib] at hd
  have ha_inv : (Real.log ((a + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (a : ℝ))⁻¹ :=
    inv_anti₀ (Real.log_pos ha1) (Real.log_le_log (by linarith) (by push_cast; linarith))
  have hBnn : (0 : ℝ) ≤ 3 + 2 * Btot := by unfold Btot; norm_num
  have hmul : (3 + 2 * Btot) * (Real.log ((a + 1 : ℕ) : ℝ))⁻¹ ≤ (3 + 2 * Btot) / Real.log (a : ℝ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ha_inv hBnn
  have hlogdiv : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) :=
    Real.log_div (Real.log_pos hb1).ne' (Real.log_pos ha1).ne'
  have hC : (3 + 2 * Btot) / Real.log (a : ℝ) ≤ 4 * ((17 / 2 : ℝ) / Real.log (a : ℝ)) := by
    rw [show 4 * ((17 / 2 : ℝ) / Real.log (a : ℝ)) = 34 / Real.log (a : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by unfold Btot; norm_num) (Real.log_pos ha1).le
  linarith

/-- Exact `3/2` log-ratio bound for `a = icbrtNat (N^2 + 2*N)`:
whenever `2 ≤ a ≤ N` and `N^2 < (a + 1)^3`, proves
`Real.log (Real.log N / Real.log a) ≤ Real.log (3 / 2) + Real.log 2 / Real.log a`! -/
theorem floor_log_ratio_three_halves (ha : 2 ≤ a) (haN : a ≤ N) (hcube : N ^ 2 < (a + 1) ^ 3) :
    Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) ≤
      Real.log (3 / 2 : ℝ) + Real.log 2 / Real.log (a : ℝ) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha.trans haN
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmul : ((N : ℝ) ^ 2) ≤ (2 * (a : ℝ)) ^ 3 := by
    have hlt : ((N : ℝ) ^ 2) < ((a : ℝ) + 1) ^ 3 := by exact_mod_cast hcube
    exact hlt.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  have hlogN := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ 2) hmul
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlogN
  have hstep := Real.log_le_sub_one_of_pos
    (div_pos (div_pos hlN hla) (show (0 : ℝ) < 3 / 2 by norm_num))
  rw [Real.log_div (div_pos hlN hla).ne' (by norm_num)] at hstep
  have hrat : Real.log (N : ℝ) / Real.log (a : ℝ) / (3 / 2 : ℝ) - 1 ≤ Real.log 2 / Real.log (a : ℝ) := by
    rw [div_div, sub_le_iff_le_add, div_le_iff₀ (mul_pos hla (by norm_num : (0 : ℝ) < 3 / 2))]
    have hEq : (Real.log 2 / Real.log (a : ℝ) + 1) * (Real.log (a : ℝ) * (3 / 2 : ℝ)) =
        (3 / 2 : ℝ) * (Real.log 2 + Real.log (a : ℝ)) := by field_simp [hla.ne']
    push_cast at hlogN
    linarith
  linarith

-- ============================================================================
-- Section 4: Unconditional All-`N` Discharge of ALL FOUR `v3.78.0` Walls (ZERO `hrho`!)
-- ============================================================================

private lemma log_ge_two_pow {m e : ℕ} {L : ℝ} (hm : 2 ^ e ≤ m)
    (heL : L ≤ (e : ℝ) * (842 / 1215 : ℝ)) : L ≤ Real.log (m : ℝ) := by
  have hmR : (2 : ℝ) ^ e ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ e) hmR
  rw [Real.log_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1 (Nat.cast_nonneg e)
  linarith

private lemma log_three_halves_le : Real.log (3 / 2 : ℝ) ≤ 4057 / 10000 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log_three_sandwich.2, log_two_atanh_threeTerm_sandwich.1]

private lemma one_lt_two_pow {e : ℕ} (he : 1 ≤ e) : 1 < 2 ^ e :=
  lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) he)

private lemma two_le_two_pow {e : ℕ} (he : 1 ≤ e) : 2 ≤ 2 ^ e :=
  le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) he)

private lemma three_le_two_pow {e : ℕ} (he : 2 ≤ e) : 3 ≤ 2 ^ e :=
  le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma four_le_two_pow {e : ℕ} (he : 2 ≤ e) : 4 ≤ 2 ^ e :=
  le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma two_pow_le_icbrt_shell {e m k : ℕ} (he : e = 3 * k) (hm : m = 2 * k)
    (hN : 2 ^ e ≤ N) : 2 ^ m ≤ icbrtNat (N ^ 2 + 2 * N) := by
  subst he; subst hm
  apply le_icbrtNat_of_cube_le
  have h1 : (2 ^ (2 * k)) ^ 3 = (2 ^ (3 * k)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  have h2 : (2 ^ (3 * k)) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  linarith

private lemma icbrt_shell_le_N {N : ℕ} (hN : 4 ≤ N) :
    icbrtNat (N ^ 2 + 2 * N) ≤ N := by
  by_contra hgt
  have hle : N + 1 ≤ icbrtNat (N ^ 2 + 2 * N) := Nat.lt_of_not_ge hgt
  have hc := (icbrtNat_spec (N ^ 2 + 2 * N)).1
  have hp : (N + 1) ^ 3 ≤ (icbrtNat (N ^ 2 + 2 * N)) ^ 3 := Nat.pow_le_pow_left hle 3
  nlinarith

private lemma shell_sq_lt_succ_icbrt_cube (N : ℕ) :
    N ^ 2 < (icbrtNat (N ^ 2 + 2 * N) + 1) ^ 3 :=
  lt_of_le_of_lt (Nat.le_add_right _ _) (icbrtNat_spec (N ^ 2 + 2 * N)).2

private lemma two_pow_le_sqrt_r1 {e m : ℕ} (he : e = 2 * m) (hN : 2 ^ e ≤ N) : 2 ^ m ≤ N.sqrt := by
  subst he
  exact Nat.le_sqrt.mpr ((show 2 ^ m * 2 ^ m = 2 ^ (2 * m) by rw [← pow_add, ← two_mul]).trans_le hN)

/-- **Unconditional `R1` Open-Shell Cube-Root Rate (`≤ 11/100`, `N ≥ 2^2190` — Unlocks Wall `824.60 / 849.72`!):** -/
theorem heightRate_r1_cbrtU_le_11 (hN : 2 ^ 2190 ≤ N) :
    heightRate (quadPrimes r1Accept (icbrtNat (N ^ 2 + 2 * N)) N) ≤ 11 / 100 := by
  have hs : 2 ^ 1460 ≤ icbrtNat (N ^ 2 + 2 * N) :=
    two_pow_le_icbrt_shell (k := 730) (by norm_num) (by norm_num) hN
  have h4 : 4 ≤ N := le_trans (four_le_two_pow (by norm_num)) hN
  have h3 : 3 ≤ icbrtNat (N ^ 2 + 2 * N) := le_trans (three_le_two_pow (by norm_num)) hs
  have haN : icbrtNat (N ^ 2 + 2 * N) ≤ N := icbrt_shell_le_N h4
  have hlog : (101178 / 100 : ℝ) ≤ Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) :=
    log_ge_two_pow hs (by norm_num)
  have hr := heightRate_r1Accept_le h3 haN
  have hf := floor_log_ratio_three_halves (le_trans (by norm_num) h3) haN (shell_sq_lt_succ_icbrt_cube N)
  have hinv : (1 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤ 100 / 101178 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog32 := log_three_halves_le
  have hcomb : (heightRate (quadPrimes r1Accept (icbrtNat (N ^ 2 + 2 * N)) N) : ℝ) ≤ 11 / 100 := by
    have h1 : (17 / 2 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) =
        (17 / 2 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by ring
    have h2 : Real.log 2 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤
        (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `R1` `√N` Rate (`≤ 19/100`, `N ≥ 2^1498` — Unlocks Wall `477.40`!):** -/
theorem heightRate_r1_sqrt_le_19 (hN : 2 ^ 1498 ≤ N) :
    heightRate (quadPrimes r1Accept N.sqrt N) ≤ 19 / 100 := by
  have hs : 2 ^ 749 ≤ N.sqrt := two_pow_le_sqrt_r1 (m := 749) (by norm_num) hN
  have h3 : 3 ≤ N.sqrt := le_trans (three_le_two_pow (by norm_num)) hs
  have hlog : (519 : ℝ) ≤ Real.log (N.sqrt : ℝ) := log_ge_two_pow hs (by norm_num)
  have hr := heightRate_r1Accept_le h3 (Nat.sqrt_le_self N)
  have hf := floor_log_ratio_pow (k := 2) (by norm_num) (le_trans (by norm_num) h3) (Nat.sqrt_le_self N)
    (by rw [sq]; exact Nat.lt_succ_sqrt N)
  have hinv : (1 : ℝ) / Real.log (N.sqrt : ℝ) ≤ 1 / 519 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hcomb : (heightRate (quadPrimes r1Accept N.sqrt N) : ℝ) ≤ 19 / 100 := by
    have h1 : (17 / 2 : ℝ) / Real.log (N.sqrt : ℝ) = (17 / 2 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by ring
    have h2 : Real.log 2 / Real.log (N.sqrt : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    norm_num at hf
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₅` Open-Shell Cube-Root Rate (`≤ 22/100`, `N ≥ 2^684` — Unlocks Wall `412.30`!):** -/
theorem heightRate_gauss_cbrtU_le_22 (hN : 2 ^ 684 ≤ N) :
    heightRate (quadPrimes gaussAccept (icbrtNat (N ^ 2 + 2 * N)) N) ≤ 22 / 100 := by
  have hs : 2 ^ 456 ≤ icbrtNat (N ^ 2 + 2 * N) :=
    two_pow_le_icbrt_shell (k := 228) (by norm_num) (by norm_num) hN
  have h4 : 4 ≤ N := le_trans (four_le_two_pow (by norm_num)) hN
  have h2 : 2 ≤ icbrtNat (N ^ 2 + 2 * N) := le_trans (two_le_two_pow (by norm_num)) hs
  have haN : icbrtNat (N ^ 2 + 2 * N) ≤ N := icbrt_shell_le_N h4
  have hlog : (316 : ℝ) ≤ Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) := log_ge_two_pow hs (by norm_num)
  have hr := heightRate_gaussAccept_le h2 haN
  have hf := floor_log_ratio_three_halves h2 haN (shell_sq_lt_succ_icbrt_cube N)
  have hinv : (1 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤ 1 / 316 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog32 := log_three_halves_le
  have hcomb : (heightRate (quadPrimes gaussAccept (icbrtNat (N ^ 2 + 2 * N)) N) : ℝ) ≤ 22 / 100 := by
    have h1 : (81 / 16 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) =
        (81 / 16 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤
        (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₃` Open-Shell Cube-Root Rate (`≤ 22/100`, `N ≥ 2^834` — Unlocks Wall `412.30`!):** -/
theorem heightRate_eisen_cbrtU_le_22 (hN : 2 ^ 834 ≤ N) :
    heightRate (quadPrimes eisenAccept (icbrtNat (N ^ 2 + 2 * N)) N) ≤ 22 / 100 := by
  have hs : 2 ^ 556 ≤ icbrtNat (N ^ 2 + 2 * N) :=
    two_pow_le_icbrt_shell (k := 278) (by norm_num) (by norm_num) hN
  have h4 : 4 ≤ N := le_trans (four_le_two_pow (by norm_num)) hN
  have h3 : 3 ≤ icbrtNat (N ^ 2 + 2 * N) := le_trans (three_le_two_pow (by norm_num)) hs
  have haN : icbrtNat (N ^ 2 + 2 * N) ≤ N := icbrt_shell_le_N h4
  have hlog : (3853 / 10 : ℝ) ≤ Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) := log_ge_two_pow hs (by norm_num)
  have hr := heightRate_eisenAccept_le h3 haN
  have hf := floor_log_ratio_three_halves (le_trans (by norm_num) h3) haN (shell_sq_lt_succ_icbrt_cube N)
  have hinv : (1 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤ 10 / 3853 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog32 := log_three_halves_le
  have hcomb : (heightRate (quadPrimes eisenAccept (icbrtNat (N ^ 2 + 2 * N)) N) : ℝ) ≤ 22 / 100 := by
    have h1 : (25 / 4 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) =
        (25 / 4 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤
        (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

-- ============================================================================
-- Section 5: Direct Unconditional `hrho`-Free Legendre Prime Receivers (`824.60 / 849.72 / 477.40 / 412.30`)!
-- ============================================================================

/-- **CROWN HEADLINE — Unconditional All-`N ≥ 2^2190` Klein-4 `R1` `824.60` Wall (ZERO `hrho`!):**
`16.8×` stronger than Astra's original `49.024` wall and `3.27×` stronger than `251.96`! -/
theorem legendre_prime_of_quadEnergy_lt_824_r1_unconditional
    (hN : 2 ^ 2190 ≤ N)
    (hm : 0 < quadCount r1Accept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadEnergy r1Accept N (icbrtNat (N ^ 2 + 2 * N)) N < 8246 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_quadEnergy_lt_824_r1
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN)
    hm (icbrt_shell_le_N (le_trans (four_le_two_pow (by norm_num)) hN))
    (heightRate_r1_cbrtU_le_11 hN) he

/-- **Unconditional All-`N ≥ 2^2190` Klein-4 `R1` `849.72` Wall for `M ≥ 100` (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_849_r1_ge100_unconditional
    (hN : 2 ^ 2190 ≤ N)
    (hm : 100 ≤ quadCount r1Accept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadEnergy r1Accept N (icbrtNat (N ^ 2 + 2 * N)) N < 84972 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1Accept (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN)
  by_contra h0
  have hzero : quadCount r1Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hwall := quad_prime_free_wall_849_r1_cbrtU_ge100 r1Accept hm
    (icbrt_shell_le_N (le_trans (four_le_two_pow (by norm_num)) hN)) hzero (heightRate_r1_cbrtU_le_11 hN)
  linarith

/-- **Unconditional All-`N ≥ 2^1498` Klein-4 `R1` `√N` `477.40` Wall (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_477_r1_unconditional
    (hN : 2 ^ 1498 ≤ N)
    (hm : 0 < quadCount r1Accept N N.sqrt)
    (he : quadEnergy r1Accept N N.sqrt N < 4774 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_quadEnergy_lt_477_r1
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN)
    hm (Nat.sqrt_le_self N) (heightRate_r1_sqrt_le_19 hN) he

/-- **Unconditional All-`N ≥ 2^684` Gaussian `C₅` Open-Shell Cube-Root `412.30` Wall (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_412_cbrtU_unconditional_gauss
    (hN : 2 ^ 684 ≤ N)
    (hm : 0 < quadCount gaussAccept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadEnergy gaussAccept N (icbrtNat (N ^ 2 + 2 * N)) N < 4123 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_quadEnergy_lt_412 gaussAccept
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN)
    hm (icbrt_shell_le_N (le_trans (four_le_two_pow (by norm_num)) hN))
    (heightRate_gauss_cbrtU_le_22 hN) he

/-- **Unconditional All-`N ≥ 2^834` Eisenstein `C₃` Open-Shell Cube-Root `412.30` Wall (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_412_cbrtU_unconditional_eisen
    (hN : 2 ^ 834 ≤ N)
    (hm : 0 < quadCount eisenAccept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadEnergy eisenAccept N (icbrtNat (N ^ 2 + 2 * N)) N < 4123 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_quadEnergy_lt_412 eisenAccept
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN)
    hm (icbrt_shell_le_N (le_trans (four_le_two_pow (by norm_num)) hN))
    (heightRate_eisen_cbrtU_le_22 hN) he

end
end ExactFlickerTheorem.RiemannHypothesis.Research.LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge
