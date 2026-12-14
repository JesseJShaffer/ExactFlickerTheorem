module

public import RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge
public import Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge
  (fussCatalanCoeff fussCatalanCoeff_small_values fussCatalanCoeff_le_pow fussCatalanTerm
    fussCatalanSolver fussCatalanPartial fussCatalanSolver_root_eq fussCatalan_depressed_cubic_root
    depressed_cubic_three_real_roots fussCatalan_tail_bound)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge (Lrat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge (korial)

/-!
# `23-M3` — Pure-Real Padé Rational-Log Sandwiches, `(2, 5)` K-orial Base-10 FLog, `Lrat ↔ Real.log` & Fuss–Catalan 3-Root Strict Ordering

Quarantined pure-`ℝ` leaf module (mean-value `HasDerivAt` proofs, iterated `Real.sqrt` bounds):
1. Cubic-denominator `[2/2]` and `[1/1]` Padé rational-log sandwiches, harmonic-log floor, and all-`N ≥ 2`
   triple-residual real bound (`H2` + Run 30 `A1`);
2. `(2, 5)` K-orial base-10 FLog conversion, within-wave `Real.log` decomposition, all-`x ≥ 1` 3-term
   `atanh` rational-log sandwiches at `x = 2` and `x = 4 / 3`, and `20-M3.Lrat ↔ Real.log` error bounds;
3. `17-M3` Fuss–Catalan strict 3-root ordering (`x_low < X₁ < x_high`, `X₁² < -p / 3`), partial-sum
   enclosure certificate, and Run 31 reciprocal local-cubic quadratic-killing chart (`H3` + Run 31 `A2`).
-/

private lemma nonneg_on_Ici_one_of_hasDerivAt {f f' : ℝ → ℝ} (hf1 : f 1 = 0)
    (hderiv : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (f' x) x)
    (hnonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hderiv y (interior_subset hy)).deriv]; exact hnonneg y (interior_subset hy))
  linarith [hmono (le_refl (1 : ℝ)) hx hx]

private lemma hasDerivAt_atanhArg {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ => (t - 1) / (t + 1)) (2 / (x + 1) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ => t - 1) 1 x := by simpa using (hasDerivAt_id' x).sub_const (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => t + 1) 1 x := by simpa using (hasDerivAt_id' x).add_const (1 : ℝ)
  have hne : x + 1 ≠ 0 := by linarith
  convert hnum.div hden hne using 1; field_simp [hne]; ring

-- Section 1: Pure-`HasDerivAt` Padé Rational-Log Sandwiches & All-`N ≥ 2` Triple-Residual Bound

/-- `[1/1]` Padé lower bound `2 * (x - 1) / (x + 1) ≤ Real.log x` for all `x ≥ 1`. -/
theorem log_ge_pade11 {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have h0 := nonneg_on_Ici_one_of_hasDerivAt
    (f := fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1))
    (f' := fun t : ℝ => (t - 1) ^ 2 / (t * (t + 1) ^ 2)) (by norm_num)
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t + 1 ≠ 0 := by linarith
      have hd : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1)) (4 / (t + 1) ^ 2) t := by
        convert (hasDerivAt_atanhArg ht).const_mul (2 : ℝ) using 1
        · funext y; ring
        · ring
      convert (Real.hasDerivAt_log ht0).sub hd using 1; field_simp [ht0, ht1]; ring)
    (fun t ht => div_nonneg (sq_nonneg _) (by positivity)) hx
  linarith

/-- Cubic-denominator `[2/2]` Padé lower bound `3 * (x² - 1) / (x² + 4x + 1) ≤ Real.log x` for `x ≥ 1`. -/
theorem log_ge_pade22_cubic {x : ℝ} (hx : 1 ≤ x) :
    3 * (x ^ 2 - 1) / (x ^ 2 + 4 * x + 1) ≤ Real.log x := by
  have h0 := nonneg_on_Ici_one_of_hasDerivAt
    (f := fun t : ℝ => Real.log t - 3 * (t ^ 2 - 1) / (t ^ 2 + 4 * t + 1))
    (f' := fun t : ℝ => (t - 1) ^ 4 / (t * (t ^ 2 + 4 * t + 1) ^ 2)) (by norm_num)
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith
      have hd_ne : t ^ 2 + 4 * t + 1 ≠ 0 := ne_of_gt (by nlinarith)
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
      have hnum : HasDerivAt (fun y : ℝ => 3 * (y ^ 2 - 1)) (6 * t) t := by
        convert (hsq.sub_const (1 : ℝ)).const_mul (3 : ℝ) using 1; ring
      have hden : HasDerivAt (fun y : ℝ => y ^ 2 + 4 * y + 1) (2 * t + 4) t := by
        convert (hsq.add ((hasDerivAt_id' t).const_mul (4 : ℝ))).add_const (1 : ℝ) using 1; ring
      convert (Real.hasDerivAt_log ht0).sub (hnum.div hden hd_ne) using 1; field_simp [ht0, hd_ne]; ring)
    (fun t ht => div_nonneg (by positivity)
      (by nlinarith [sq_pos_of_pos (show 0 < t ^ 2 + 4 * t + 1 by nlinarith)])) hx
  linarith

/-- `[1/1]`-type Padé upper bound `Real.log x ≤ (x - 1) * (x + 5) / (2 * (2 * x + 1))` for `x ≥ 1`. -/
theorem log_le_pade11_upper {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - 1) * (x + 5) / (2 * (2 * x + 1)) := by
  have h0 := nonneg_on_Ici_one_of_hasDerivAt
    (f := fun t : ℝ => (t - 1) * (t + 5) / (2 * (2 * t + 1)) - Real.log t)
    (f' := fun t : ℝ => (t - 1) ^ 3 / (t * (2 * t + 1) ^ 2)) (by norm_num)
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith
      have hd_ne : 2 * (2 * t + 1) ≠ 0 := by linarith
      have hd2_ne : 2 * t + 1 ≠ 0 := by linarith
      have hnum : HasDerivAt (fun y : ℝ => (y - 1) * (y + 5)) (2 * t + 4) t := by
        convert ((hasDerivAt_id' t).sub_const (1 : ℝ)).mul ((hasDerivAt_id' t).add_const (5 : ℝ)) using 1; ring
      have hden : HasDerivAt (fun y : ℝ => 2 * (2 * y + 1)) 4 t := by
        convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).add_const (1 : ℝ)).const_mul (2 : ℝ) using 1; ring
      convert (hnum.div hden hd_ne).sub (Real.hasDerivAt_log ht0) using 1
      field_simp [ht0, hd_ne, hd2_ne]; ring)
    (fun t ht => div_nonneg (pow_nonneg (by linarith) 3) (by positivity)) hx
  linarith

/-- Harmonic-number lower bound `Real.log (D + 1) ≤ H_D` for every `D : ℕ`. -/
theorem harmonic_ge_log_succ (D : ℕ) :
    Real.log ((D : ℝ) + 1) ≤ ∑ k ∈ Finset.range D, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction D with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, show (d : ℝ) + 1 + 1 = (d : ℝ) + 2 by ring]
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos hd2 hd1)
      rw [Real.log_div (ne_of_gt hd2) (ne_of_gt hd1)] at hstep
      have hfrac : ((d : ℝ) + 2) / ((d : ℝ) + 1) - 1 = (1 : ℝ) / ((d : ℝ) + 1) := by
        field_simp [ne_of_gt hd1]; ring
      linarith

private lemma exists_eighth_power_bracket :
    ∀ k M : ℕ, M < k ^ 8 → ∃ D : ℕ, D ^ 8 ≤ M ∧ M < (D + 1) ^ 8 := by
  intro k; induction k with
  | zero => intro M hM; simp at hM
  | succ k ih =>
      intro M hM; rcases le_or_gt (k ^ 8) M with hle | hlt
      · exact ⟨k, hle, hM⟩
      · exact ih M hlt

/-- Unconditional existence of the `⌊(N + 1)^{3/8}⌋` natural bracket `D ≥ 1` for every `N ≥ 2`. -/
theorem exists_threeEighths_floor_nat (N : ℕ) (hN : 2 ≤ N) :
    ∃ D : ℕ, 1 ≤ D ∧ D ^ 8 ≤ (N + 1) ^ 3 ∧ (N + 1) ^ 3 < (D + 1) ^ 8 := by
  obtain ⟨D, hlo, hhi⟩ := exists_eighth_power_bracket (N + 1) ((N + 1) ^ 3)
    (Nat.pow_lt_pow_right (by linarith) (by norm_num))
  have hD_pos : 1 ≤ D := by
    by_contra h0
    have hDz : D = 0 := Nat.eq_zero_of_not_pos (by linarith)
    rw [hDz] at hhi
    have h27 : 27 ≤ (N + 1) ^ 3 :=
      (show 27 = 3 ^ 3 by norm_num).trans_le (Nat.pow_le_pow_left (by linarith) 3)
    linarith [show (0 + 1) ^ 8 = 1 by norm_num]
  exact ⟨D, hD_pos, hlo, hhi⟩

/-- All-`N ≥ 2` triple-residual real bound using iterated `Real.sqrt` (zero fractional-power API). -/
theorem triple_residual_all_index_real_bound {N D Q : ℕ} (hN : 2 ≤ N)
    (hD_lo : (N + 1) ^ 3 ≤ (D + 1) ^ 8) (hD_hi : D ^ 8 ≤ (N + 1) ^ 3)
    (hQ : (Q : ℝ) ≤ (2 * (N : ℝ)) / (∑ k ∈ Finset.range D, (1 : ℝ) / ((k : ℝ) + 1)) + (D : ℝ) ^ 2) :
    (Q : ℝ) ≤ (16 / 3 : ℝ) * (N : ℝ) / Real.log ((N : ℝ) + 1) +
      Real.sqrt (Real.sqrt (((N : ℝ) + 1) ^ 3)) := by
  set H : ℝ := ∑ k ∈ Finset.range D, (1 : ℝ) / ((k : ℝ) + 1)
  have hlog_pos : 0 < Real.log ((N : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (show 1 < N + 1 by linarith))
  have hlog_pow : Real.log (((N : ℝ) + 1) ^ 3) ≤ Real.log (((D : ℝ) + 1) ^ 8) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hD_lo)
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hH_ge : (3 / 8 : ℝ) * Real.log ((N : ℝ) + 1) ≤ H := by
    have hharm := harmonic_ge_log_succ D; push_cast at hlog_pow; linarith
  have hterm1 : (2 * (N : ℝ)) / H ≤ (16 / 3 : ℝ) * (N : ℝ) / Real.log ((N : ℝ) + 1) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
      (by positivity : (0 : ℝ) < (3 / 8 : ℝ) * Real.log ((N : ℝ) + 1)) hH_ge
    have heq : (2 * (N : ℝ)) / ((3 / 8 : ℝ) * Real.log ((N : ℝ) + 1)) =
        (16 / 3 : ℝ) * (N : ℝ) / Real.log ((N : ℝ) + 1) := by field_simp [ne_of_gt hlog_pos]; ring
    linarith
  have hD_hiR : (D : ℝ) ^ 8 ≤ ((N : ℝ) + 1) ^ 3 := by exact_mod_cast hD_hi
  have hD4 : (D : ℝ) ^ 4 ≤ Real.sqrt (((N : ℝ) + 1) ^ 3) :=
    Real.le_sqrt_of_sq_le (by linarith [show ((D : ℝ) ^ 4) ^ 2 = (D : ℝ) ^ 8 by ring])
  have hD2 : (D : ℝ) ^ 2 ≤ Real.sqrt (Real.sqrt (((N : ℝ) + 1) ^ 3)) :=
    Real.le_sqrt_of_sq_le (by linarith [show ((D : ℝ) ^ 2) ^ 2 = (D : ℝ) ^ 4 by ring])
  linarith

-- Section 2: `(2, 5)` K-orial Base-10 FLog Bridge, 3-Term `atanh` Sandwiches & `20-M3.Lrat ↔ Real.log`

/-- Exact `(2, 5)` factorial-ratio product equals base `10`. -/
theorem korial_two_five_eq_ten :
    (Nat.factorial 2 / Nat.factorial 1) * (Nat.factorial 5 / Nat.factorial 4) = 10 := by
  norm_num [Nat.factorial]

/-- Exact `(2, 5)` unit-length K-orial product equals base `10`. -/
theorem korial_two_five_prod_eq_ten : korial 2 1 * korial 5 1 = 10 := by simp [korial]

/-- Base-10 FLog conversion via the `(2, 5)` log sum `Real.log 2 + Real.log 5 = Real.log 10`. -/
theorem flog_base10_two_five_conversion (x : ℝ) :
    Real.log x / (Real.log 2 + Real.log 5) = Real.log x / Real.log 10 := by
  rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]; norm_num

/-- Within-wave FLog decomposition `Real.log (A * t + r) = Real.log A + Real.log (t + r / A)`. -/
theorem flog_withinWave_log_decomp {A t r : ℝ} (hA : 0 < A) (hpos : 0 < A * t + r) :
    Real.log (A * t + r) = Real.log A + Real.log (t + r / A) := by
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hfac : A * t + r = A * (t + r / A) := by field_simp [hA_ne]
  rw [hfac, Real.log_mul hA_ne (ne_of_gt (by nlinarith : 0 < t + r / A))]

/-- All-`x ≥ 1` 3-term `atanh` rational-log sandwich via `HasDerivAt` and mean-value monotonicity. -/
theorem log_atanh_threeTerm_sandwich {x : ℝ} (hx : 1 ≤ x) :
    let u := (x - 1) / (x + 1)
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log x ∧
      Real.log x ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + 2 * u ^ 7 / (7 * (1 - u ^ 2)) := by
  dsimp only
  let uFn : ℝ → ℝ := fun t => (t - 1) / (t + 1)
  have hpoly_d : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt (fun y : ℝ => 2 * (uFn y + uFn y ^ 3 / 3 + uFn y ^ 5 / 5))
        (2 * (1 + uFn t ^ 2 + uFn t ^ 4) * (2 / (t + 1) ^ 2)) t := fun t ht => by
    have hu := hasDerivAt_atanhArg ht
    have hu3 : HasDerivAt (fun y : ℝ => uFn y ^ 3 / 3) (uFn t ^ 2 * (2 / (t + 1) ^ 2)) t := by
      convert (hu.pow 3).div_const (3 : ℝ) using 1; ring
    have hu5 : HasDerivAt (fun y : ℝ => uFn y ^ 5 / 5) (uFn t ^ 4 * (2 / (t + 1) ^ 2)) t := by
      convert (hu.pow 5).div_const (5 : ℝ) using 1; ring
    convert ((hu.add hu3).add hu5).const_mul (2 : ℝ) using 1; ring
  have hlo := nonneg_on_Ici_one_of_hasDerivAt
    (f := fun t : ℝ => Real.log t - 2 * (uFn t + uFn t ^ 3 / 3 + uFn t ^ 5 / 5))
    (f' := fun t : ℝ => uFn t ^ 6 / t) (by dsimp only [uFn]; norm_num)
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t + 1 ≠ 0 := by linarith
      convert (Real.hasDerivAt_log ht0).sub (hpoly_d t ht) using 1; dsimp only [uFn]; field_simp [ht0, ht1]; ring)
    (fun t ht => div_nonneg (by positivity) (by linarith)) hx
  have hhi := nonneg_on_Ici_one_of_hasDerivAt
    (f := fun t : ℝ => 2 * (uFn t + uFn t ^ 3 / 3 + uFn t ^ 5 / 5) +
      2 * uFn t ^ 7 / (7 * (1 - uFn t ^ 2)) - Real.log t)
    (f' := fun t : ℝ => 2 * uFn t ^ 8 / (7 * t * (1 - uFn t ^ 2))) (by dsimp only [uFn]; norm_num)
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t + 1 ≠ 0 := by linarith
      have h1mu_eq : 1 - uFn t ^ 2 = 4 * t / (t + 1) ^ 2 := by dsimp only [uFn]; field_simp [ht1]; ring
      have h7_ne : 7 * (1 - uFn t ^ 2) ≠ 0 := by rw [h1mu_eq]; positivity
      have hu := hasDerivAt_atanhArg ht
      have hrem_num : HasDerivAt (fun y : ℝ => 2 * uFn y ^ 7) (14 * uFn t ^ 6 * (2 / (t + 1) ^ 2)) t := by
        convert (hu.pow 7).const_mul (2 : ℝ) using 1; ring
      have hrem_den : HasDerivAt (fun y : ℝ => 7 * (1 - uFn y ^ 2)) (-14 * uFn t * (2 / (t + 1) ^ 2)) t := by
        convert ((hu.pow 2).const_sub (1 : ℝ)).const_mul (7 : ℝ) using 1; ring
      convert ((hpoly_d t ht).add (hrem_num.div hrem_den h7_ne)).sub (Real.hasDerivAt_log ht0) using 1
      rw [h1mu_eq]; dsimp only [uFn]; field_simp [ht0, ht1]; ring)
    (fun t ht => by
      have ht1 : t + 1 ≠ 0 := by linarith
      have h1mu_pos : 0 < 1 - uFn t ^ 2 := by
        rw [show 1 - uFn t ^ 2 = 4 * t / (t + 1) ^ 2 by dsimp only [uFn]; field_simp [ht1]; ring]; positivity
      exact div_nonneg (by positivity) (by positivity)) hx
  exact ⟨by linarith, by linarith⟩

/-- Tight 3-term `atanh` rational sandwich for `Real.log 2` (`u = 1 / 3`). -/
theorem log_two_atanh_threeTerm_sandwich :
    (842 / 1215 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (23581 / 34020 : ℝ) := by
  have h := log_atanh_threeTerm_sandwich (x := 2) (by norm_num); dsimp only at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Tight 3-term `atanh` rational sandwich for `Real.log (4 / 3)` (`u = 1 / 7`). -/
theorem log_four_thirds_atanh_threeTerm_sandwich :
    (72526 / 252105 : ℝ) ≤ Real.log (4 / 3 : ℝ) ∧ Real.log (4 / 3 : ℝ) ≤ (4061461 / 14117880 : ℝ) := by
  have h := log_atanh_threeTerm_sandwich (x := (4 / 3 : ℝ)) (by norm_num); dsimp only at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Exact 3rd-order decomposition of `(Lrat N piN : ℝ) - Real.log x`. -/
theorem Lrat_sub_realLog_eq (N piN : ℚ) (x : ℝ) :
    (Lrat N piN : ℝ) - Real.log x =
      ((N : ℝ) / (piN : ℝ) - (Real.log x - 1 - 1 / Real.log x)) +
        ((piN : ℝ) / ((N : ℝ) + (piN : ℝ)) - 1 / Real.log x) := by
  unfold Lrat; push_cast; ring

/-- Triangle error bound linking `20-M3.Lrat` directly to `Real.log x`. -/
theorem Lrat_vs_realLog_error_bound {N piN : ℚ} {x ε δ : ℝ}
    (h1 : |(N : ℝ) / (piN : ℝ) - (Real.log x - 1 - 1 / Real.log x)| ≤ ε)
    (h2 : |(piN : ℝ) / ((N : ℝ) + (piN : ℝ)) - 1 / Real.log x| ≤ δ) :
    |(Lrat N piN : ℝ) - Real.log x| ≤ ε + δ := by
  rw [Lrat_sub_realLog_eq N piN x]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- One-hypothesis 3rd-order cancellation bound for `|(Lrat N piN : ℝ) - Real.log x|` when `1 ≤ Real.log x`. -/
theorem Lrat_vs_realLog_thirdOrder_bound {N piN : ℚ} {x ε : ℝ}
    (hN : 0 < N) (hpi : 0 < piN) (hlog : 1 ≤ Real.log x)
    (he : |(N : ℝ) / (piN : ℝ) - (Real.log x - 1 - 1 / Real.log x)| ≤ ε) :
    |(Lrat N piN : ℝ) - Real.log x| ≤
      ε + 1 / (((N : ℝ) / (piN : ℝ) + 1) * (Real.log x) ^ 2) := by
  set y : ℝ := (N : ℝ) / (piN : ℝ) + 1; set L : ℝ := Real.log x
  set e : ℝ := (N : ℝ) / (piN : ℝ) - (L - 1 - 1 / L)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Rat.cast_pos.mpr hN
  have hpi_pos : (0 : ℝ) < (piN : ℝ) := Rat.cast_pos.mpr hpi
  have hy_gt : 1 < y := by dsimp only [y]; linarith [div_pos hN_pos hpi_pos]
  have hL_pos : 0 < L := by linarith
  have hdecomp : (Lrat N piN : ℝ) - L = e * (1 - 1 / (y * L)) + 1 / (y * L ^ 2) := by
    unfold Lrat; push_cast; dsimp only [y, e]
    field_simp [ne_of_gt hpi_pos, show (N : ℝ) + (piN : ℝ) ≠ 0 by linarith, ne_of_gt hL_pos]; ring
  have hyL_gt : 1 < y * L := by nlinarith
  have hc_nonneg : 0 ≤ 1 - 1 / (y * L) := by linarith [(div_le_one (by linarith)).mpr (le_of_lt hyL_gt)]
  have hc_le : 1 - 1 / (y * L) ≤ 1 := by linarith [show 0 ≤ 1 / (y * L) by positivity]
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg (by positivity)]))
  rw [abs_mul, abs_of_nonneg hc_nonneg]
  exact (mul_le_mul_of_nonneg_left hc_le (abs_nonneg e)).trans (by linarith)

-- Section 3: `17-M3` Fuss–Catalan Strict 3-Root Ordering, Partial-Sum Cert & Reciprocal Cubic Chart

private lemma fussCatalanSolver_unit_zero : fussCatalanSolver 1 0 = 1 := by
  unfold fussCatalanSolver fussCatalanTerm
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero, zero_mul]),
    fussCatalanCoeff_small_values.1]; norm_num

private lemma fussCatalanSolver_unit_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ fussCatalanSolver 1 w := by
  unfold fussCatalanSolver fussCatalanTerm; exact tsum_nonneg fun n => by positivity

private lemma fussCatalanSolver_eq_mul_unit (t c : ℝ) :
    fussCatalanSolver t c = t * fussCatalanSolver 1 (c * t ^ 2) := by
  unfold fussCatalanSolver fussCatalanTerm; rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [one_pow, mul_one, mul_pow, ← pow_mul, pow_succ']; ring

private lemma continuous_fussCatalanPartial_unit (N : ℕ) :
    Continuous (fun u : ℝ => fussCatalanPartial 1 u N) := by
  unfold fussCatalanPartial fussCatalanTerm
  have hterm : ∀ k : ℕ, Continuous (fun u : ℝ => (fussCatalanCoeff k : ℝ) * u ^ k * (1 : ℝ) ^ (2 * k + 1)) :=
    fun k => (continuous_const.mul (continuous_pow k)).mul continuous_const
  induction N with
  | zero => simpa using hterm 0
  | succ k ih =>
      have hstep : (fun u : ℝ => ∑ n ∈ Finset.range (k + 2), (fussCatalanCoeff n : ℝ) * u ^ n * (1 : ℝ) ^ (2 * n + 1)) =
          fun u : ℝ => (∑ n ∈ Finset.range (k + 1), (fussCatalanCoeff n : ℝ) * u ^ n * (1 : ℝ) ^ (2 * n + 1)) +
            (fussCatalanCoeff (k + 1) : ℝ) * u ^ (k + 1) * (1 : ℝ) ^ (2 * (k + 1) + 1) := by
        funext u; exact Finset.sum_range_succ _ (k + 1)
      rw [hstep]; exact ih.add (hterm (k + 1))

private lemma continuousOn_fussCatalanSolver_unit {w₀ : ℝ} (hw0 : 0 ≤ w₀) (hw1 : 27 * w₀ < 4) :
    ContinuousOn (fun w : ℝ => fussCatalanSolver 1 w) (Set.Icc 0 w₀) := by
  rw [Metric.continuousOn_iff]; intro w hw ε hε
  let r : ℝ := (27 / 4 : ℝ) * w₀
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden : 0 < 1 - r := by linarith
  have htail : ∀ u ∈ Set.Icc 0 w₀, ∀ N : ℕ,
      |fussCatalanSolver 1 u - fussCatalanPartial 1 u N| ≤ r ^ (N + 1) / (1 - r) := fun u hu N => by
    have hu_rho : 27 * |u| * (1 : ℝ) ^ 2 < 4 := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
    have hnum : |fussCatalanTerm 1 u (N + 1)| ≤ r ^ (N + 1) := by
      unfold fussCatalanTerm
      rw [one_pow, mul_one, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))]
      exact (mul_le_mul (fussCatalanCoeff_le_pow (N + 1)) (pow_le_pow_left₀ hu.1 hu.2 (N + 1))
        (pow_nonneg hu.1 _) (by positivity)).trans_eq (by dsimp only [r]; rw [mul_pow])
    have hden_le : 1 - r ≤ 1 - (27 / 4 : ℝ) * |u| * (1 : ℝ) ^ 2 := by
      rw [abs_of_nonneg hu.1]; dsimp only [r]; linarith [hu.2]
    exact (fussCatalan_tail_bound hu_rho N).trans ((div_le_div_of_nonneg_right hnum (by linarith)).trans
      (div_le_div_of_nonneg_left (pow_nonneg hr0 _) hden hden_le))
  have h0 : Filter.Tendsto (fun N : ℕ => r ^ (N + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have htend : Filter.Tendsto (fun N : ℕ => r ^ (N + 1) / (1 - r)) Filter.atTop (nhds 0) := by
    simpa only [zero_div] using h0.div_const (1 - r)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  obtain ⟨δ, hδ, hP⟩ := Metric.continuous_iff.mp (continuous_fussCatalanPartial_unit N) w (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun u hu hdist => ?_⟩
  rw [Real.dist_eq]
  have hP' : |fussCatalanPartial 1 u N - fussCatalanPartial 1 w N| < ε / 3 := by
    simpa only [Real.dist_eq] using hP u hdist
  have h1 := abs_add_le (fussCatalanSolver 1 u - fussCatalanPartial 1 u N)
    (fussCatalanPartial 1 u N - fussCatalanSolver 1 w)
  have h2 := abs_add_le (fussCatalanPartial 1 u N - fussCatalanPartial 1 w N)
    (fussCatalanPartial 1 w N - fussCatalanSolver 1 w)
  rw [sub_add_sub_cancel] at h1 h2; rw [abs_sub_comm (fussCatalanPartial 1 w N)] at h2
  linarith [htail u hu N, htail w hw N]

/-- Strict upper barrier `fussCatalanSolver 1 w₀ < 3 / 2` across the entire radius `0 ≤ w₀ < 4 / 27`. -/
theorem fussCatalanSolver_unit_lt_three_halves {w₀ : ℝ} (hw0 : 0 ≤ w₀) (hw1 : 27 * w₀ < 4) :
    fussCatalanSolver 1 w₀ < 3 / 2 := by
  by_contra hge
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc (fussCatalanSolver 1 0) (fussCatalanSolver 1 w₀) :=
    ⟨by rw [fussCatalanSolver_unit_zero]; norm_num, not_lt.mp hge⟩
  obtain ⟨w, hw_mem, hw_eq⟩ :=
    intermediate_value_Icc hw0 (continuousOn_fussCatalanSolver_unit hw0 hw1) hmem
  dsimp only at hw_eq
  have hrt := fussCatalanSolver_root_eq
    (by rw [abs_of_nonneg hw_mem.1]; linarith [hw_mem.2] : 27 * |w| * (1 : ℝ) ^ 2 < 4)
  rw [hw_eq] at hrt; linarith [hw_mem.2]

/-- `17-M3` Fuss–Catalan middle-root strict ordering `x_low < X₁ < x_high` and `X₁² < -p / 3`
    for every depressed cubic `X³ + p X + q = 0` with `p < 0` and `27 q² + 4 p³ < 0`. -/
theorem fussCatalan_three_real_roots_strict_order {p q : ℝ}
    (hp : p < 0) (hdisc : 27 * q ^ 2 + 4 * p ^ 3 < 0) :
    let t := -q / p; let c := -1 / p; let X₁ := fussCatalanSolver t c
    let Δ₂ := -4 * p - 3 * X₁ ^ 2
    let x_low := (-X₁ - Real.sqrt Δ₂) / 2; let x_high := (-X₁ + Real.sqrt Δ₂) / 2
    X₁ ^ 2 < -p / 3 ∧ x_low < X₁ ∧ X₁ < x_high ∧
      x_low ^ 3 + p * x_low + q = 0 ∧ X₁ ^ 3 + p * X₁ + q = 0 ∧ x_high ^ 3 + p * x_high + q = 0 := by
  dsimp only
  set t : ℝ := -q / p; set c : ℝ := -1 / p; set X₁ : ℝ := fussCatalanSolver t c
  set Δ₂ : ℝ := -4 * p - 3 * X₁ ^ 2; set w₀ : ℝ := c * t ^ 2
  obtain ⟨hρ, hX1_root⟩ := fussCatalan_depressed_cubic_root hp hdisc
  obtain ⟨hΔ_pos, _, hx_high_root, hx_low_root, _⟩ := depressed_cubic_three_real_roots hX1_root hdisc
  have hc_pos : 0 < c := div_pos_of_neg_of_neg (by norm_num) hp
  have hw0 : 0 ≤ w₀ := by positivity
  have hw1 : 27 * w₀ < 4 := by
    have hρ' : 27 * |c| * t ^ 2 < 4 := hρ
    rw [abs_of_pos hc_pos] at hρ'; dsimp only [w₀]; linarith
  have hf0 : 0 ≤ fussCatalanSolver 1 w₀ := fussCatalanSolver_unit_nonneg hw0
  have hf_lt : fussCatalanSolver 1 w₀ < 3 / 2 := fussCatalanSolver_unit_lt_three_halves hw0 hw1
  have htsq_eq : t ^ 2 = (-p) * w₀ := by dsimp only [w₀, c]; field_simp [ne_of_lt hp]
  have hX1_sq : X₁ ^ 2 < -p / 3 := by
    have hf_sq : fussCatalanSolver 1 w₀ ^ 2 ≤ 9 / 4 := by nlinarith
    have hle : X₁ ^ 2 ≤ (9 / 4 : ℝ) * (-p) * w₀ := by
      rw [show X₁ = t * fussCatalanSolver 1 w₀ from fussCatalanSolver_eq_mul_unit t c, mul_pow, htsq_eq]
      nlinarith [mul_nonneg (show 0 ≤ -p by linarith) hw0]
    nlinarith
  have hrt_pos : 0 < Real.sqrt Δ₂ := Real.sqrt_pos.mpr hΔ_pos
  have hrt_sq : Real.sqrt Δ₂ ^ 2 = Δ₂ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hdiff_pos : 0 < (Real.sqrt Δ₂ - 3 * X₁) * (Real.sqrt Δ₂ + 3 * X₁) := by
    have h9 : 9 * X₁ ^ 2 < Δ₂ := by dsimp only [Δ₂]; linarith
    nlinarith
  have hlt1 : 3 * X₁ < Real.sqrt Δ₂ := by nlinarith
  have hlt2 : -3 * X₁ < Real.sqrt Δ₂ := by nlinarith
  exact ⟨hX1_sq, by linarith, by linarith, hx_low_root, hX1_root, hx_high_root⟩

/-- Two-sided partial-sum enclosure certificate wrapping `17-M3.fussCatalan_tail_bound`. -/
theorem fussCatalan_partialSum_cert {t c : ℝ} (hρ : 27 * |c| * t ^ 2 < 4) (N : ℕ) :
    let B := |fussCatalanTerm t c (N + 1)| / (1 - (27 / 4 : ℝ) * |c| * t ^ 2)
    0 ≤ B ∧ fussCatalanPartial t c N - B ≤ fussCatalanSolver t c ∧
      fussCatalanSolver t c ≤ fussCatalanPartial t c N + B := by
  dsimp only
  have hB : 0 ≤ |fussCatalanTerm t c (N + 1)| / (1 - (27 / 4 : ℝ) * |c| * t ^ 2) :=
    div_nonneg (abs_nonneg _) (by linarith)
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp (fussCatalan_tail_bound hρ N)
  exact ⟨hB, by linarith, by linarith⟩

/-- Run 31 `A2` general reciprocal local-cubic chart transform `h = v / (1 - b * v)`. -/
theorem reciprocal_cubic_chart_general_transform {a₀ a₁ a₂ a₃ b v : ℝ} (hv : 1 - b * v ≠ 0) :
    let h := v / (1 - b * v)
    a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 =
      (a₀ + (a₁ - 3 * b * a₀) * v + (a₂ - 2 * b * a₁ + 3 * b ^ 2 * a₀) * v ^ 2 +
        (a₃ - b * a₂ + b ^ 2 * a₁ - b ^ 3 * a₀) * v ^ 3) / (1 - b * v) ^ 3 := by
  dsimp only; set d : ℝ := 1 - b * v
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hv
  rw [eq_div_iff hd3, div_pow, div_pow, add_mul, add_mul, add_mul]
  have h1 : a₁ * (v / d) * d ^ 3 = a₁ * v * d ^ 2 := by
    calc a₁ * (v / d) * d ^ 3 = a₁ * (v / d * d) * d ^ 2 := by ring
      _ = a₁ * v * d ^ 2 := by rw [div_mul_cancel₀ v hv]
  have h2 : a₂ * (v ^ 2 / d ^ 2) * d ^ 3 = a₂ * v ^ 2 * d := by
    calc a₂ * (v ^ 2 / d ^ 2) * d ^ 3 = a₂ * (v ^ 2 / d ^ 2 * d ^ 2) * d := by ring
      _ = a₂ * v ^ 2 * d := by rw [div_mul_cancel₀ _ hd2]
  have h3 : a₃ * (v ^ 3 / d ^ 3) * d ^ 3 = a₃ * v ^ 3 := by rw [mul_assoc, div_mul_cancel₀ _ hd3]
  rw [h1, h2, h3]; dsimp only [d]; ring

/-- Run 31 `A2` quadratic-killing reciprocal chart (`a₀ = 0`, `b = a₂ / (2 * a₁)`). -/
theorem reciprocal_cubic_chart_kills_quad {a₁ a₂ a₃ v : ℝ} (ha₁ : a₁ ≠ 0)
    (hv : 1 - (a₂ / (2 * a₁)) * v ≠ 0) :
    let b := a₂ / (2 * a₁); let h := v / (1 - b * v)
    a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 = (a₁ * v + (a₃ - a₁ * b ^ 2) * v ^ 3) / (1 - b * v) ^ 3 := by
  dsimp only
  have hgen := reciprocal_cubic_chart_general_transform
    (a₀ := 0) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (b := a₂ / (2 * a₁)) (v := v) hv
  dsimp only at hgen; rw [zero_add] at hgen; rw [hgen]; congr 1; field_simp [ha₁]; ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
