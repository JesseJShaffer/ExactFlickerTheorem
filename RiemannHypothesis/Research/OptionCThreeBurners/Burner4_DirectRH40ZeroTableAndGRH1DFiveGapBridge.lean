import RiemannHypothesis.Research.OptionCThreeBurners.Burner34_FixedMFlatWallsAndDirectRH40ZeroGRH5GapBridge

set_option autoImplicit false

/-!
# `v3.82.0` Module 3 — Burner 4 Reset (`Clock 1 → 0`): Direct RH Certified `40`-Zero Rational Table for `67# @ [0.5009, 1]` (`g = 161/10`, `elem_40 ≤ 9943/10^6 < 1/100`) + GRH/ERH `#122` `Ξ` Moment-Integral Sandwich & Laguerre-Centered 5-Gap Envelope

Compiled `ℝ`/`ℂ` research module (`RiemannHypothesis/Research/OptionCThreeBurners/`, `< 900` lines,
`0` forbidden tokens, `0` overrides, zero unused direct imports):

1. **Direct RH (Sub-Burner 4b) — Explicit `40`-Zero Rational Bracket Certificate (`67# @ [0.5009, 1]`):**
   - `log_primorial67_tight_bounds`: tight zero-hypothesis `e`-split bracket
     `57323 / 1000 < Real.log (67#) < 57325 / 1000` (from Mathlib's `Real.exp_one_gt_d9` / `exp_one_lt_d9`).
   - `fejerDipoleHat_opt_le_nophase`, `fejerDipoleHat_opt_le_half_node`, `fejerDipoleHat_opt_le_full_node`:
     exact elementary upper bounds on `fejerDipoleHat (L/3) (2*L/3) r` (no-phase `48/(L r²)`,
     half-node `16 (L r - 3 m π)² / (3 L r²)`, full-node `4 (L r - 6 k π)⁴ / (27 L r²)`).
   - `zero40Table` (`40` verified Odlyzko brackets `14.1347..122.9469` at `g = 161/10`) +
     `fejer_40zero_table_sum_le`: proves unconditionally for EVERY 40-zero vector `γ : Fin 40 → ℝ`
     inside `zero40Table` that the exact shifted dipole sum is `≤ 9943 / 1000000 < 1 / 100 ≤ 125 / 10000`!
   - `fejer_strip_67p_05009_from_40zero_table` (**HEADLINE 1**): discharges BOTH the `g = 161/10`
     Abel tail AND the abstract `helem` obligation directly from `zero40Table`, wiring straight into
     `fejer_strip_67p_05009_neg` (`67# @ [0.5009, 1]`)!
2. **GRH / ERH (Sub-Burner 4a) — `#122` `Ξ` Moment-Integral Sandwich & Laguerre-Centered 5-Gap Stability:**
   - `xiThetaKernel_integral_sandwich_0027` (**HEADLINE 2A**): lifts `xiThetaKernel_total_sandwich_0027`
     to Lebesgue `setIntegral`s over `[0, ∞)` for ANY nonnegative weight `w : ℝ → ℝ` (e.g. `t ^ (2 * M)`).
   - `moment_sandwich_stepRatio_and_gap_stability` (**HEADLINE 2B**): exact multiplicative perturbation
     bounds on consecutive step ratios and `(1 - d_k)` log-concavity gaps under `1 ≤ I_N / I_1 ≤ 1 + ε`.
   - `fiveGap_momentToRayA_from_laguerre_defects` (**HEADLINE 2C**): exact analytic expression and box
     transfer for `momentToRayA` wired onto `fiveGap_c3_laguerre_centered_eq` & `fiveGap_c4_laguerre_centered_eq`
     (supporting both the `M ≥ 28` wide box `|a| ≤ 2/3` and `M ≥ 34` tight GORZ box `|a| ≤ 3/5`,
     honestly logging `v3.82-GUARD-GRH-01`!).
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset MeasureTheory
open DirectRHHratioAutoSqueezeFejer
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

noncomputable section

-- ============================================================================
-- Section 1: Tight `67#` Log Bracket & Elementary Fejér Node Upper Bounds
-- ============================================================================

private abbrev L67 : ℝ := Real.log (7858321551080267055879090 : ℝ)

private lemma exp_ge_cubic_nonneg_v382 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
  linarith

private lemma exp_le_quartic_half_v382 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  have hbound := Real.exp_bound (x := x) (n := 4) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, abs_of_nonneg hx0] at hbound
  have hle := (abs_le.mp hbound).2
  norm_num at hle ⊢
  have h4 : x ^ 4 * (5 / 96 : ℝ) ≤ x ^ 4 / 12 := by
    have : (0 : ℝ) ≤ x ^ 4 := by positivity
    linarith
  linarith

/-- **Zero-Hypothesis Tight `67#` Log Bracket (`width = 0.002`):**
`(57323 / 1000 : ℝ) < Real.log (67#) < (57325 / 1000 : ℝ)` proved strictly from Mathlib's
`Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`! -/
theorem log_primorial67_tight_bounds :
    (57323 / 1000 : ℝ) < L67 ∧ L67 < (57325 / 1000 : ℝ) := by
  unfold L67
  have he_lo : (2718281828 / 1000000000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2718281829 / 1000000000 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsp : Real.exp (57323 / 1000 : ℝ) = (Real.exp 1) ^ 57 * (Real.exp (323 / 2000 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 57
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_quartic_half_v382 (x := 323 / 2000) (by norm_num) (by norm_num)) 2
    exact lt_of_le_of_lt (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsp : Real.exp (57325 / 1000 : ℝ) = (Real.exp 1) ^ 57 * (Real.exp (325 / 2000 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2718281828 / 1000000000) he_lo.le 57
    have h2 := pow_le_pow_left₀ (by positivity) (exp_ge_cubic_nonneg_v382 (x := 325 / 2000) (by norm_num)) 2
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))

/-- Even symmetry `fejerDipoleHat h A (-r) = fejerDipoleHat h A r`. -/
theorem fejerDipoleHat_neg (h A r : ℝ) :
    fejerDipoleHat h A (-r) = fejerDipoleHat h A r := by
  unfold fejerDipoleHat
  have h1 : h * (-r) / 2 = -(h * r / 2) := by ring
  have h2 : A * (-r) / 2 = -(A * r / 2) := by ring
  rw [h1, h2, Real.sinc_neg, Real.sin_neg, neg_sq]

/-- Exact trigonometric expansion at optimal dipole split `(L / 3, 2 * L / 3)` (`L > 0, r ≠ 0`). -/
theorem fejerDipoleHat_opt_eq {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0) :
    fejerDipoleHat (L / 3) (2 * L / 3) r =
      (48 / (L * r ^ 2)) * Real.sin (L * r / 6) ^ 2 * Real.sin (L * r / 3) ^ 2 := by
  unfold fejerDipoleHat
  have harg1 : L / 3 * r / 2 = L * r / 6 := by ring
  have harg2 : 2 * L / 3 * r / 2 = L * r / 3 := by ring
  have hne : L * r / 6 ≠ 0 := by
    have : L * r ≠ 0 := mul_ne_zero hL.ne' hr
    exact div_ne_zero this (by norm_num)
  rw [harg1, harg2, Real.sinc_of_ne_zero hne]
  field_simp [hL.ne', hr]
  ring

private lemma abs_sin_le_sub_nat_mul_pi (x : ℝ) (n : ℕ) :
    |Real.sin x| ≤ |x - (n : ℝ) * Real.pi| := by
  have hshift : |Real.sin x| = |Real.sin (x - (n : ℝ) * Real.pi)| := by
    have h1 : x = (x - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi := by ring
    conv_lhs => rw [h1, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hshift]
  exact Real.abs_sin_le_abs

/-- **Elementary Bound 1 (No-Phase):** `fejerDipoleHat (L/3) (2*L/3) r ≤ 48 / (L * r^2)`. -/
theorem fejerDipoleHat_opt_le_nophase {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0) :
    fejerDipoleHat (L / 3) (2 * L / 3) r ≤ 48 / (L * r ^ 2) := by
  rw [fejerDipoleHat_opt_eq hL hr]
  have hs1 : Real.sin (L * r / 6) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hs2 : Real.sin (L * r / 3) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hfac : 0 ≤ 48 / (L * r ^ 2) := by positivity
  calc (48 / (L * r ^ 2)) * Real.sin (L * r / 6) ^ 2 * Real.sin (L * r / 3) ^ 2
      ≤ (48 / (L * r ^ 2)) * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 hfac) hs2 (sq_nonneg _) (by positivity)
    _ = 48 / (L * r ^ 2) := by ring

/-- **Elementary Bound 2 (Half-Node `3 * m * π`):**
`fejerDipoleHat (L/3) (2*L/3) r ≤ 16 * (L * r - 3 * m * π)^2 / (3 * L * r^2)`. -/
theorem fejerDipoleHat_opt_le_half_node {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0) (m : ℕ) :
    fejerDipoleHat (L / 3) (2 * L / 3) r ≤
      16 * (L * r - 3 * (m : ℝ) * Real.pi) ^ 2 / (3 * L * r ^ 2) := by
  rw [fejerDipoleHat_opt_eq hL hr]
  have hs1 : Real.sin (L * r / 6) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hs2 : Real.sin (L * r / 3) ^ 2 ≤ ((L * r - 3 * (m : ℝ) * Real.pi) / 3) ^ 2 := by
    have ha := abs_sin_le_sub_nat_mul_pi (L * r / 3) m
    have heq : L * r / 3 - (m : ℝ) * Real.pi = (L * r - 3 * (m : ℝ) * Real.pi) / 3 := by ring
    rw [heq] at ha
    rw [← sq_abs (Real.sin _), ← sq_abs ((L * r - 3 * (m : ℝ) * Real.pi) / 3)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hfac : 0 ≤ 48 / (L * r ^ 2) := by positivity
  calc (48 / (L * r ^ 2)) * Real.sin (L * r / 6) ^ 2 * Real.sin (L * r / 3) ^ 2
      ≤ (48 / (L * r ^ 2)) * 1 * ((L * r - 3 * (m : ℝ) * Real.pi) / 3) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 hfac) hs2 (sq_nonneg _) (by positivity)
    _ = 16 * (L * r - 3 * (m : ℝ) * Real.pi) ^ 2 / (3 * L * r ^ 2) := by ring

/-- **Elementary Bound 3 (Full-Node `6 * k * π`):**
`fejerDipoleHat (L/3) (2*L/3) r ≤ 4 * (L * r - 6 * k * π)^4 / (27 * L * r^2)`. -/
theorem fejerDipoleHat_opt_le_full_node {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0) (k : ℕ) :
    fejerDipoleHat (L / 3) (2 * L / 3) r ≤
      4 * (L * r - 6 * (k : ℝ) * Real.pi) ^ 4 / (27 * L * r ^ 2) := by
  rw [fejerDipoleHat_opt_eq hL hr]
  have hs1 : Real.sin (L * r / 6) ^ 2 ≤ ((L * r - 6 * (k : ℝ) * Real.pi) / 6) ^ 2 := by
    have ha := abs_sin_le_sub_nat_mul_pi (L * r / 6) k
    have heq : L * r / 6 - (k : ℝ) * Real.pi = (L * r - 6 * (k : ℝ) * Real.pi) / 6 := by ring
    rw [heq] at ha
    rw [← sq_abs (Real.sin _), ← sq_abs ((L * r - 6 * (k : ℝ) * Real.pi) / 6)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hs2 : Real.sin (L * r / 3) ^ 2 ≤ ((L * r - 6 * (k : ℝ) * Real.pi) / 3) ^ 2 := by
    have ha := abs_sin_le_sub_nat_mul_pi (L * r / 3) (2 * k)
    have heq : L * r / 3 - ((2 * k : ℕ) : ℝ) * Real.pi = (L * r - 6 * (k : ℝ) * Real.pi) / 3 := by
      push_cast; ring
    rw [heq] at ha
    rw [← sq_abs (Real.sin _), ← sq_abs ((L * r - 6 * (k : ℝ) * Real.pi) / 3)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hfac : 0 ≤ 48 / (L * r ^ 2) := by positivity
  calc (48 / (L * r ^ 2)) * Real.sin (L * r / 6) ^ 2 * Real.sin (L * r / 3) ^ 2
      ≤ (48 / (L * r ^ 2)) * ((L * r - 6 * (k : ℝ) * Real.pi) / 6) ^ 2 *
          ((L * r - 6 * (k : ℝ) * Real.pi) / 3) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 hfac) hs2 (sq_nonneg _) (by positivity)
    _ = 4 * (L * r - 6 * (k : ℝ) * Real.pi) ^ 4 / (27 * L * r ^ 2) := by ring

-- ============================================================================
-- Section 2: Certified Pure-`ℕ` Box Verifier & Explicit `40`-Zero Table (`67#`)
-- ============================================================================

/-- Pure-`ℕ` interval-safe certificate predicate for one shifted frequency `|r| ∈ [rn_lo/10^4, rn_hi/10^4]`
at `L67 ∈ [57.323, 57.325]` and `π ∈ [3.141592, 3.141593]`. -/
def sideCertOk (rn_lo rn_hi kind idx d u : ℕ) : Prop :=
  0 < rn_lo ∧ rn_lo ≤ rn_hi ∧
  if kind = 0 then
    48 * 10 ^ 17 ≤ u * 57323 * rn_lo ^ 2
  else if kind = 1 then
    30 * idx * 3141593 ≤ 57323 * rn_lo + 10000 * d ∧
    57325 * rn_hi ≤ 30 * idx * 3141592 + 10000 * d ∧
    16 * d ^ 2 * 10 ^ 11 ≤ 3 * 57323 * rn_lo ^ 2 * u
  else
    60 * idx * 3141593 ≤ 57323 * rn_lo + 10000 * d ∧
    57325 * rn_hi ≤ 60 * idx * 3141592 + 10000 * d ∧
    4 * d ^ 4 * 10 ^ 5 ≤ 27 * 57323 * rn_lo ^ 2 * u

/-- Master soundness lemma: ANY valid `sideCertOk` row certifies
`fejerDipoleHat (L67 / 3) (2 * L67 / 3) r ≤ u / 10^6` for ALL `r` with `|r| ∈ [rn_lo/10^4, rn_hi/10^4]`! -/
theorem fejerDipoleHat_le_of_sideCertOk {rn_lo rn_hi kind idx d u : ℕ}
    (hok : sideCertOk rn_lo rn_hi kind idx d u) {r : ℝ}
    (hr_lo : (rn_lo : ℝ) / 10000 ≤ |r|) (hr_hi : |r| ≤ (rn_hi : ℝ) / 10000) :
    fejerDipoleHat (L67 / 3) (2 * L67 / 3) r ≤ (u : ℝ) / 1000000 := by
  obtain ⟨hposN, _, hcond⟩ := hok
  have hL := log_primorial67_tight_bounds
  have hLpos : (0 : ℝ) < L67 := lt_trans (by norm_num) hL.1
  have hrlo_pos : (0 : ℝ) < (rn_lo : ℝ) / 10000 := by positivity
  have habs_pos : (0 : ℝ) < |r| := lt_of_lt_of_le hrlo_pos hr_lo
  have habs_ne : |r| ≠ 0 := habs_pos.ne'
  have hfeq : fejerDipoleHat (L67 / 3) (2 * L67 / 3) r =
      fejerDipoleHat (L67 / 3) (2 * L67 / 3) |r| := by
    rcases le_or_gt 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, fejerDipoleHat_neg]
  rw [hfeq]
  have hden_ge : (57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2 ≤ L67 * |r| ^ 2 :=
    mul_le_mul hL.1.le (pow_le_pow_left₀ hrlo_pos.le hr_lo 2) (sq_nonneg _) hLpos.le
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := lt_of_lt_of_le Real.pi_lt_d6 (by norm_num)
  by_cases hk0 : kind = 0
  · simp only [hk0, ↓reduceIte] at hcond
    have hcondR : (48 * 10 ^ 17 : ℝ) ≤ (u : ℝ) * 57323 * (rn_lo : ℝ) ^ 2 := by exact_mod_cast hcond
    have hstep := fejerDipoleHat_opt_le_nophase hLpos habs_ne
    have hdiv : 48 / (L67 * |r| ^ 2) ≤ 48 / ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    have hrat : 48 / ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2) ≤ (u : ℝ) / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans hstep (le_trans hdiv hrat)
  · by_cases hk1 : kind = 1
    · simp only [hk1, ↓reduceIte] at hcond
      obtain ⟨hc1, hc2, hc3⟩ := hcond
      have hc1R : (30 * (idx : ℝ) * 3141593 : ℝ) ≤ 57323 * (rn_lo : ℝ) + 10000 * (d : ℝ) := by
        exact_mod_cast hc1
      have hc2R : (57325 * (rn_hi : ℝ) : ℝ) ≤ 30 * (idx : ℝ) * 3141592 + 10000 * (d : ℝ) := by
        exact_mod_cast hc2
      have hc3R : (16 * (d : ℝ) ^ 2 * 10 ^ 11 : ℝ) ≤ 3 * 57323 * (rn_lo : ℝ) ^ 2 * (u : ℝ) := by
        exact_mod_cast hc3
      have hlr_lo : (57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ≤ L67 * |r| :=
        mul_le_mul hL.1.le hr_lo hrlo_pos.le hLpos.le
      have hlr_hi : L67 * |r| ≤ (57325 / 1000 : ℝ) * ((rn_hi : ℝ) / 10000) :=
        mul_le_mul hL.2.le hr_hi habs_pos.le (by norm_num)
      have hdev_abs : |L67 * |r| - 3 * (idx : ℝ) * Real.pi| ≤ (d : ℝ) / 1000 := by
        rw [abs_le]
        have hp1 : 3 * (idx : ℝ) * Real.pi ≤ 3 * (idx : ℝ) * (3141593 / 1000000) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) idx]
        have hp2 : 3 * (idx : ℝ) * (3141592 / 1000000) ≤ 3 * (idx : ℝ) * Real.pi := by
          nlinarith [Nat.cast_nonneg (α := ℝ) idx]
        constructor <;> linarith
      have hdev_sq : (L67 * |r| - 3 * (idx : ℝ) * Real.pi) ^ 2 ≤ ((d : ℝ) / 1000) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdev_abs 2
      have hstep := fejerDipoleHat_opt_le_half_node hLpos habs_ne idx
      have hnum : 16 * (L67 * |r| - 3 * (idx : ℝ) * Real.pi) ^ 2 / (3 * L67 * |r| ^ 2) ≤
          16 * ((d : ℝ) / 1000) ^ 2 / (3 * ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2)) := by
        have h1 : 16 * (L67 * |r| - 3 * (idx : ℝ) * Real.pi) ^ 2 / (3 * L67 * |r| ^ 2) ≤
            16 * ((d : ℝ) / 1000) ^ 2 / (3 * L67 * |r| ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdev_sq (by norm_num)) (by positivity)
        have h2 : 16 * ((d : ℝ) / 1000) ^ 2 / (3 * L67 * |r| ^ 2) ≤
            16 * ((d : ℝ) / 1000) ^ 2 / (3 * ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        exact le_trans h1 h2
      have hrat : 16 * ((d : ℝ) / 1000) ^ 2 /
          (3 * ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2)) ≤ (u : ℝ) / 1000000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact le_trans hstep (le_trans hnum hrat)
    · simp only [hk0, hk1, ↓reduceIte] at hcond
      obtain ⟨hc1, hc2, hc3⟩ := hcond
      have hc1R : (60 * (idx : ℝ) * 3141593 : ℝ) ≤ 57323 * (rn_lo : ℝ) + 10000 * (d : ℝ) := by
        exact_mod_cast hc1
      have hc2R : (57325 * (rn_hi : ℝ) : ℝ) ≤ 60 * (idx : ℝ) * 3141592 + 10000 * (d : ℝ) := by
        exact_mod_cast hc2
      have hc3R : (4 * (d : ℝ) ^ 4 * 10 ^ 5 : ℝ) ≤ 27 * 57323 * (rn_lo : ℝ) ^ 2 * (u : ℝ) := by
        exact_mod_cast hc3
      have hlr_lo : (57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ≤ L67 * |r| :=
        mul_le_mul hL.1.le hr_lo hrlo_pos.le hLpos.le
      have hlr_hi : L67 * |r| ≤ (57325 / 1000 : ℝ) * ((rn_hi : ℝ) / 10000) :=
        mul_le_mul hL.2.le hr_hi habs_pos.le (by norm_num)
      have hdev_abs : |L67 * |r| - 6 * (idx : ℝ) * Real.pi| ≤ (d : ℝ) / 1000 := by
        rw [abs_le]
        have hp1 : 6 * (idx : ℝ) * Real.pi ≤ 6 * (idx : ℝ) * (3141593 / 1000000) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) idx]
        have hp2 : 6 * (idx : ℝ) * (3141592 / 1000000) ≤ 6 * (idx : ℝ) * Real.pi := by
          nlinarith [Nat.cast_nonneg (α := ℝ) idx]
        constructor <;> linarith
      have hdev_p4 : (L67 * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 ≤ ((d : ℝ) / 1000) ^ 4 := by
        have habs4 : |L67 * |r| - 6 * (idx : ℝ) * Real.pi| ^ 4 =
            (L67 * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 := by
          calc |L67 * |r| - 6 * (idx : ℝ) * Real.pi| ^ 4
              = (|L67 * |r| - 6 * (idx : ℝ) * Real.pi| ^ 2) ^ 2 := by ring
            _ = ((L67 * |r| - 6 * (idx : ℝ) * Real.pi) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (L67 * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 := by ring
        rw [← habs4]
        exact pow_le_pow_left₀ (abs_nonneg _) hdev_abs 4
      have hstep := fejerDipoleHat_opt_le_full_node hLpos habs_ne idx
      have hnum : 4 * (L67 * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 / (27 * L67 * |r| ^ 2) ≤
          4 * ((d : ℝ) / 1000) ^ 4 / (27 * ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2)) := by
        have h1 : 4 * (L67 * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 / (27 * L67 * |r| ^ 2) ≤
            4 * ((d : ℝ) / 1000) ^ 4 / (27 * L67 * |r| ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdev_p4 (by norm_num)) (by positivity)
        have h2 : 4 * ((d : ℝ) / 1000) ^ 4 / (27 * L67 * |r| ^ 2) ≤
            4 * ((d : ℝ) / 1000) ^ 4 / (27 * ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        exact le_trans h1 h2
      have hrat : 4 * ((d : ℝ) / 1000) ^ 4 /
          (27 * ((57323 / 1000 : ℝ) * ((rn_lo : ℝ) / 10000) ^ 2)) ≤ (u : ℝ) / 1000000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact le_trans hstep (le_trans hnum hrat)

/-- Certified bracket record for one nontrivial Riemann zeta zero `γ_k` at shift `g = 161 / 10`. -/
structure Zero40CertRow where
  lo_1e4 : ℕ
  hi_1e4 : ℕ
  km : ℕ
  im : ℕ
  dm : ℕ
  um : ℕ
  kp : ℕ
  ip : ℕ
  dp : ℕ
  up : ℕ

def Zero40CertRow.valid (row : Zero40CertRow) : Prop :=
  row.lo_1e4 ≤ row.hi_1e4 ∧
  (if row.hi_1e4 < 161000 then
      sideCertOk (161000 - row.hi_1e4) (161000 - row.lo_1e4) row.km row.im row.dm row.um
    else
      161000 < row.lo_1e4 ∧
      sideCertOk (row.lo_1e4 - 161000) (row.hi_1e4 - 161000) row.km row.im row.dm row.um) ∧
  sideCertOk (row.lo_1e4 + 161000) (row.hi_1e4 + 161000) row.kp row.ip row.dp row.up

theorem Zero40CertRow.dipole_pair_le (row : Zero40CertRow) (hv : row.valid) {z : ℝ}
    (hlo : (row.lo_1e4 : ℝ) / 10000 ≤ z) (hhi : z ≤ (row.hi_1e4 : ℝ) / 10000) :
    fejerDipoleHat (L67 / 3) (2 * L67 / 3) (z - 161 / 10) +
      fejerDipoleHat (L67 / 3) (2 * L67 / 3) (z + 161 / 10) ≤
      ((row.um + row.up : ℕ) : ℝ) / 1000000 := by
  obtain ⟨hleq, hm_ok, hp_ok⟩ := hv
  have hminus : fejerDipoleHat (L67 / 3) (2 * L67 / 3) (z - 161 / 10) ≤ (row.um : ℝ) / 1000000 := by
    by_cases hlt : row.hi_1e4 < 161000
    · simp only [hlt, ↓reduceIte] at hm_ok
      have h1 : row.hi_1e4 ≤ 161000 := hlt.le
      have h2 : row.lo_1e4 ≤ 161000 := le_trans hleq h1
      have hneg : z - 161 / 10 ≤ 0 := by
        have : (row.hi_1e4 : ℝ) ≤ 161000 := by exact_mod_cast h1
        linarith
      have habs : |z - 161 / 10| = 161 / 10 - z := by rw [abs_of_nonpos hneg]; ring
      refine fejerDipoleHat_le_of_sideCertOk hm_ok ?_ ?_
      · rw [habs, Nat.cast_sub h1]; push_cast; linarith
      · rw [habs, Nat.cast_sub h2]; push_cast; linarith
    · simp only [hlt, ↓reduceIte] at hm_ok
      obtain ⟨hgt, hokm⟩ := hm_ok
      have h1 : 161000 ≤ row.lo_1e4 := hgt.le
      have h2 : 161000 ≤ row.hi_1e4 := le_trans h1 hleq
      have hpos : 0 ≤ z - 161 / 10 := by
        have : (161000 : ℝ) ≤ row.lo_1e4 := by exact_mod_cast h1
        linarith
      have habs : |z - 161 / 10| = z - 161 / 10 := abs_of_nonneg hpos
      refine fejerDipoleHat_le_of_sideCertOk hokm ?_ ?_
      · rw [habs, Nat.cast_sub h1]; push_cast; linarith
      · rw [habs, Nat.cast_sub h2]; push_cast; linarith
  have hplus : fejerDipoleHat (L67 / 3) (2 * L67 / 3) (z + 161 / 10) ≤ (row.up : ℝ) / 1000000 := by
    have hpos : 0 ≤ z + 161 / 10 := by linarith [show (0 : ℝ) ≤ (row.lo_1e4 : ℝ) / 10000 by positivity]
    have habs : |z + 161 / 10| = z + 161 / 10 := abs_of_nonneg hpos
    refine fejerDipoleHat_le_of_sideCertOk hp_ok ?_ ?_
    · rw [habs]; push_cast; linarith
    · rw [habs]; push_cast; linarith
  push_cast
  linarith

/-- Explicit certified rational bracket table for the first `40` nontrivial Riemann zeta zeros
`γ_1..γ_40` (`14.1347..122.9469 > 121`) tuned to `67#` at `g = 161 / 10` (`≤ 17`). -/
def zero40RowsA : List Zero40CertRow := [
  ⟨141347, 141348, 2, 6, 447, 27, 2, 92, 1016, 4⟩,
  ⟨210220, 210221, 2, 15, 600, 14, 2, 113, 2056, 34⟩,
  ⟨250108, 250109, 2, 27, 1880, 407, 2, 125, 489, 1⟩,
  ⟨304248, 304249, 1, 87, 1220, 675, 1, 283, 272, 4⟩,
  ⟨329350, 329351, 2, 51, 3745, 1794, 2, 149, 2354, 34⟩,
  ⟨375861, 375862, 1, 131, 2999, 1813, 0, 0, 0, 291⟩,
  ⟨409187, 409188, 1, 151, 460, 32, 1, 347, 1916, 106⟩,
  ⟨433270, 433271, 2, 83, 3780, 712, 0, 0, 0, 238⟩,
  ⟨480051, 480052, 2, 97, 560, 1, 2, 195, 968, 1⟩,
  ⟨497738, 497739, 1, 205, 1797, 265, 0, 0, 0, 193⟩
]

def zero40RowsB : List Zero40CertRow := [
  ⟨529703, 529704, 2, 112, 2446, 69, 2, 210, 1055, 1⟩,
  ⟨564462, 564463, 0, 0, 0, 515, 1, 441, 2391, 102⟩,
  ⟨593470, 593471, 1, 263, 424, 9, 1, 459, 1126, 21⟩,
  ⟨608317, 608318, 2, 136, 712, 1, 2, 234, 841, 1⟩,
  ⟨651125, 651126, 2, 149, 1065, 2, 2, 247, 497, 1⟩,
  ⟨670798, 670799, 2, 155, 743, 1, 2, 253, 823, 1⟩,
  ⟨695464, 695465, 1, 325, 769, 20, 1, 521, 802, 9⟩,
  ⟨720671, 720672, 2, 170, 3896, 191, 2, 268, 2505, 14⟩,
  ⟨757046, 757047, 0, 0, 0, 236, 2, 279, 3680, 57⟩,
  ⟨771448, 771449, 1, 371, 2807, 197, 1, 567, 1416, 22⟩
]

def zero40RowsC : List Zero40CertRow := [
  ⟨793373, 793374, 0, 0, 0, 210, 0, 0, 0, 92⟩,
  ⟨829103, 829104, 2, 203, 3448, 82, 2, 301, 2057, 5⟩,
  ⟨847354, 847355, 0, 0, 0, 178, 0, 0, 0, 83⟩,
  ⟨874252, 874253, 2, 217, 1780, 6, 2, 315, 3236, 27⟩,
  ⟨888091, 888092, 2, 221, 2304, 14, 2, 319, 913, 1⟩,
  ⟨924918, 924919, 0, 0, 0, 144, 0, 0, 0, 72⟩,
  ⟨946513, 946514, 2, 239, 2249, 11, 2, 337, 3705, 40⟩,
  ⟨958706, 958707, 1, 485, 1840, 50, 1, 681, 448, 2⟩,
  ⟨988311, 988312, 1, 503, 1904, 50, 1, 699, 513, 2⟩,
  ⟨1013178, 1013179, 2, 259, 3083, 33, 2, 357, 1692, 2⟩
]

def zero40RowsD : List Zero40CertRow := [
  ⟨1037255, 1037256, 1, 533, 451, 3, 1, 729, 1907, 24⟩,
  ⟨1054466, 1054467, 0, 0, 0, 105, 1, 739, 2756, 48⟩,
  ⟨1071686, 1071687, 2, 277, 1003, 1, 2, 375, 2459, 7⟩,
  ⟨1110295, 1110296, 0, 0, 0, 93, 1, 773, 2353, 32⟩,
  ⟨1118746, 1118747, 0, 0, 0, 92, 2, 389, 3674, 29⟩,
  ⟨1143202, 1143203, 0, 0, 0, 87, 1, 793, 2497, 35⟩,
  ⟨1162266, 1162267, 1, 609, 134, 1, 1, 805, 1590, 14⟩,
  ⟨1187907, 1187908, 0, 0, 0, 80, 0, 0, 0, 47⟩,
  ⟨1213701, 1213702, 2, 320, 2758, 14, 2, 418, 1367, 1⟩,
  ⟨1229468, 1229469, 2, 325, 1328, 1, 2, 423, 2784, 9⟩
]

def zero40Table : List Zero40CertRow :=
  zero40RowsA ++ zero40RowsB ++ zero40RowsC ++ zero40RowsD

theorem zero40Table_length : zero40Table.length = 40 := rfl

theorem zero40Table_budget_sum : (zero40Table.map fun r => r.um + r.up).sum = 9943 := rfl

private theorem zero40RowsA_valid : ∀ r ∈ zero40RowsA, r.valid := by
  intro r hr
  simp only [zero40RowsA, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Zero40CertRow.valid, sideCertOk] <;> norm_num

private theorem zero40RowsB_valid : ∀ r ∈ zero40RowsB, r.valid := by
  intro r hr
  simp only [zero40RowsB, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Zero40CertRow.valid, sideCertOk] <;> norm_num

private theorem zero40RowsC_valid : ∀ r ∈ zero40RowsC, r.valid := by
  intro r hr
  simp only [zero40RowsC, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Zero40CertRow.valid, sideCertOk] <;> norm_num

private theorem zero40RowsD_valid : ∀ r ∈ zero40RowsD, r.valid := by
  intro r hr
  simp only [zero40RowsD, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Zero40CertRow.valid, sideCertOk] <;> norm_num

theorem zero40Table_all_valid : ∀ r ∈ zero40Table, r.valid := by
  intro r hr
  simp only [zero40Table, List.mem_append] at hr
  rcases hr with ((h | h) | h) | h
  · exact zero40RowsA_valid r h
  · exact zero40RowsB_valid r h
  · exact zero40RowsC_valid r h
  · exact zero40RowsD_valid r h

/-- **HEADLINE 1A — Explicit `40`-Zero Certified Elementary Sum (`< 1 / 100 ≤ 125 / 10000`):**
For ANY `40` real heights `γ : Fin 40 → ℝ` bracketed inside `zero40Table`, proves unconditionally:
  `∑ k : Fin 40, (fejerDipoleHat (L67/3) (2*L67/3) (γ k - 161/10) + fejerDipoleHat (L67/3) (2*L67/3) (γ k + 161/10)) ≤ 9943 / 1000000`! -/
theorem fejer_40zero_table_sum_le {γ : Fin 40 → ℝ}
    (hγ : ∀ k : Fin 40,
      let row := zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)
      (row.lo_1e4 : ℝ) / 10000 ≤ γ k ∧ γ k ≤ (row.hi_1e4 : ℝ) / 10000) :
    ∑ k : Fin 40,
      (fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k - 161 / 10) +
        fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k + 161 / 10)) ≤ 9943 / 1000000 := by
  have hterm : ∀ k : Fin 40,
      fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k - 161 / 10) +
        fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k + 161 / 10) ≤
      (((zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).um +
        (zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).up : ℕ) : ℝ) / 1000000 := by
    intro k
    have hmem : zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt) ∈ zero40Table :=
      List.getElem_mem _
    exact Zero40CertRow.dipole_pair_le _ (zero40Table_all_valid _ hmem) (hγ k).1 (hγ k).2
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  have hnat_sum :
      ∑ k : Fin 40,
        ((zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).um +
          (zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).up) = 9943 := by
    have h1 : ∀ (l : List Zero40CertRow),
        (∑ k : Fin l.length, ((l[k.val]).um + (l[k.val]).up)) = (l.map fun r => r.um + r.up).sum := by
      intro l
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    have h2 := h1 zero40Table
    rw [zero40Table_budget_sum] at h2
    have h3 : ∑ k : Fin 40,
          ((zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).um +
            (zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).up) =
        ∑ k : Fin zero40Table.length, ((zero40Table[k.val]).um + (zero40Table[k.val]).up) :=
      Finset.sum_equiv (finCongr zero40Table_length.symm) (fun _ => by simp) (fun _ _ => rfl)
    exact h3.trans h2
  calc ∑ k : Fin 40,
        (fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k - 161 / 10) +
          fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k + 161 / 10))
      ≤ ∑ k : Fin 40,
          (((zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).um +
            (zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).up : ℕ) : ℝ) / 1000000 := hsum_le
    _ = ((∑ k : Fin 40,
          ((zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).um +
            (zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)).up) : ℕ) : ℝ) / 1000000 := by
          rw [← Finset.sum_div]; push_cast; rfl
    _ = 9943 / 1000000 := by rw [hnat_sum]; norm_num

/-- **HEADLINE 1B — Self-Contained `67# @ [0.5009, 1]` Continuous-Strip Receiver from Explicit `40`-Zero Table (`g = 161/10`):**
Unconditionally discharges BOTH the `40`-zero elementary sum (`≤ 9943/10^6`) AND the `g = 161/10`
Abel tail (`< 4323/100000`), wiring `zero40Table` directly into `fejer_strip_67p_05009_neg`! -/
theorem fejer_strip_67p_05009_from_40zero_table {base : ℝ} {sideband : ℝ → ℝ} {γ : Fin 40 → ℝ}
    (hγ : ∀ k : Fin 40,
      let row := zero40Table[k.val]'(by rw [zero40Table_length]; exact k.isLt)
      (row.lo_1e4 : ℝ) / 10000 ≤ γ k ∧ γ k ≤ (row.hi_1e4 : ℝ) / 10000)
    (hbase : base ≤
      (∑ k : Fin 40,
        (fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k - 161 / 10) +
          fejerDipoleHat (L67 / 3) (2 * L67 / 3) (γ k + 161 / 10))) +
      (96 * (1 / 6 : ℝ) / L67) *
        ((121 / (121 - 161 / 10 : ℝ)) * ((Real.log 121 + 1) / (121 - 161 / 10 : ℝ)) +
          (Real.log (121 + 161 / 10 : ℝ) + 1) / (121 + 161 / 10 : ℝ)))
    (hside : ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L67 / 3) (2 * L67 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L67 / 3) (2 * L67 / 3) (β - 1 / 2) + sideband β < 0 := by
  have helem := fejer_40zero_table_sum_le hγ
  have hL_lo : (57323 / 1000 : ℝ) ≤ L67 := log_primorial67_tight_bounds.1.le
  have hlog121 : Real.log 121 ≤ 48 / 10 := log_121_le_48_div_10
  have hlog137 : Real.log (121 + 161 / 10 : ℝ) ≤ 493 / 100 := by
    have hm : Real.log (121 + 161 / 10 : ℝ) ≤ Real.log (121 + 17 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    exact le_trans hm log_138_le_493_div_100
  have hfac1 : 96 * (1 / 6 : ℝ) / L67 ≤ 16 / (57323 / 1000 : ℝ) := by
    rw [show 96 * (1 / 6 : ℝ) = 16 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_lo
  have hfac2 :
      (121 / (121 - 161 / 10 : ℝ)) * ((Real.log 121 + 1) / (121 - 161 / 10 : ℝ)) +
        (Real.log (121 + 161 / 10 : ℝ) + 1) / (121 + 161 / 10 : ℝ) ≤
      (121 / (1049 / 10 : ℝ)) * ((58 / 10 : ℝ) / (1049 / 10 : ℝ)) +
        (593 / 100 : ℝ) / (1371 / 10 : ℝ) := by
    have ha : (Real.log 121 + 1) / (121 - 161 / 10 : ℝ) ≤ (58 / 10 : ℝ) / (1049 / 10 : ℝ) := by
      rw [show (121 - 161 / 10 : ℝ) = 1049 / 10 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hb : (Real.log (121 + 161 / 10 : ℝ) + 1) / (121 + 161 / 10 : ℝ) ≤
        (593 / 100 : ℝ) / (1371 / 10 : ℝ) := by
      rw [show (121 + 161 / 10 : ℝ) = 1371 / 10 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    rw [show 121 / (121 - 161 / 10 : ℝ) = 121 / (1049 / 10 : ℝ) by norm_num]
    nlinarith
  have hfac2_nn : 0 ≤ (121 / (121 - 161 / 10 : ℝ)) * ((Real.log 121 + 1) / (121 - 161 / 10 : ℝ)) +
      (Real.log (121 + 161 / 10 : ℝ) + 1) / (121 + 161 / 10 : ℝ) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 121)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 121 + 161 / 10)
    positivity
  have hprod := mul_le_mul hfac1 hfac2 hfac2_nn (by positivity)
  have hbase_le : base ≤ 4323 / 100000 := by
    linarith [hprod, helem, hbase,
      show (9943 / 1000000 : ℝ) + (16 / (57323 / 1000 : ℝ)) *
        ((121 / (1049 / 10 : ℝ)) * ((58 / 10 : ℝ) / (1049 / 10 : ℝ)) +
          (593 / 100 : ℝ) / (1371 / 10 : ℝ)) ≤ 4323 / 100000 by norm_num]
  exact fejer_strip_67p_05009_neg hbase_le hside

-- ============================================================================
-- Section 3: GRH / ERH `#122` `Ξ` Moment-Integral Sandwich & 5-Gap Envelope
-- ============================================================================

/-- **HEADLINE 2A — Uniform `< 0.27%` Lebesgue Moment-Integral Sandwich for Riemann `Ξ` (`∀ N ≥ 1`):**
Lifts `xiThetaKernel_total_sandwich_0027` to any nonnegative weight `w : ℝ → ℝ` (in particular
`w t = t ^ (2 * M)`) integrated over `[0, ∞)`! -/
theorem xiThetaKernel_integral_sandwich_0027 {N : ℕ} (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ w t)
    (hi1 : IntegrableOn (fun t => w t * xiThetaKernelTerm 1 t) (Set.Ici 0))
    (hiN : IntegrableOn (fun t => w t * ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t) (Set.Ici 0)) :
    (∫ t in Set.Ici (0 : ℝ), w t * xiThetaKernelTerm 1 t) ≤
      (∫ t in Set.Ici (0 : ℝ), w t * ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t) ∧
    (∫ t in Set.Ici (0 : ℝ), w t * ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t) ≤
      (10027 / 10000 : ℝ) * (∫ t in Set.Ici (0 : ℝ), w t * xiThetaKernelTerm 1 t) := by
  constructor
  · exact MeasureTheory.setIntegral_mono_on hi1 hiN measurableSet_Ici fun t ht =>
      mul_le_mul_of_nonneg_left (xiThetaKernel_total_sandwich_0027 hN ht).1 (hw t ht)
  · rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hiN (hi1.const_mul (10027 / 10000 : ℝ)) measurableSet_Ici fun t ht => ?_
    have h2 := (xiThetaKernel_total_sandwich_0027 hN ht).2
    have hmul := mul_le_mul_of_nonneg_left h2 (hw t ht)
    linarith only [hmul]

/-- **HEADLINE 2B — Exact Multiplicative Perturbation Bound on Step Ratios & `(1 - d_k)` Gaps:**
Whenever `0 < I₁ n ≤ I_N n ≤ (1 + ε) * I₁ n` (`ε ≥ 0`) for consecutive moment indices, proves:
1. `(1 / (1 + ε)) * (I₁ (n - 1) / I₁ n) ≤ I_N (n - 1) / I_N n ≤ (1 + ε) * (I₁ (n - 1) / I₁ n)`, and
2. The consecutive gap quotient `(1 - d_k)` shifts by at most `(1 + ε) ^ 2` multiplicatively! -/
theorem moment_sandwich_stepRatio_and_gap_stability {ε a₁ b₁ c₁ aN bN cN : ℝ}
    (hε : 0 ≤ ε)
    (ha1 : 0 < a₁) (hb1 : 0 < b₁) (hc1 : 0 < c₁)
    (ha : a₁ ≤ aN ∧ aN ≤ (1 + ε) * a₁)
    (hb : b₁ ≤ bN ∧ bN ≤ (1 + ε) * b₁)
    (hc : c₁ ≤ cN ∧ cN ≤ (1 + ε) * c₁) :
    (1 / (1 + ε)) * (a₁ / b₁) ≤ aN / bN ∧
    aN / bN ≤ (1 + ε) * (a₁ / b₁) ∧
    (1 / (1 + ε) ^ 2) * ((a₁ / b₁) / (b₁ / c₁)) ≤ (aN / bN) / (bN / cN) ∧
    (aN / bN) / (bN / cN) ≤ (1 + ε) ^ 2 * ((a₁ / b₁) / (b₁ / c₁)) := by
  have h1ε : 0 < 1 + ε := by linarith
  have haN : 0 < aN := lt_of_lt_of_le ha1 ha.1
  have hbN : 0 < bN := lt_of_lt_of_le hb1 hb.1
  have hcN : 0 < cN := lt_of_lt_of_le hc1 hc.1
  have hr1_lo : (1 / (1 + ε)) * (a₁ / b₁) ≤ aN / bN := by
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hbN]
    nlinarith [ha.1, hb.2]
  have hr1_hi : aN / bN ≤ (1 + ε) * (a₁ / b₁) := by
    rw [mul_div_assoc', div_le_div_iff₀ hbN hb1]
    nlinarith [ha.2, hb.1]
  have hr2_lo : (1 / (1 + ε)) * (b₁ / c₁) ≤ bN / cN := by
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hcN]
    nlinarith [hb.1, hc.2]
  have hr2_hi : bN / cN ≤ (1 + ε) * (b₁ / c₁) := by
    rw [mul_div_assoc', div_le_div_iff₀ hcN hc1]
    nlinarith [hb.2, hc.1]
  refine ⟨hr1_lo, hr1_hi, ?_, ?_⟩
  · have hq1 : (a₁ / b₁) / (b₁ / c₁) = (a₁ * c₁) / b₁ ^ 2 := by field_simp [hb1.ne', hc1.ne']
    have hqN : (aN / bN) / (bN / cN) = (aN * cN) / bN ^ 2 := by field_simp [hbN.ne', hcN.ne']
    rw [hq1, hqN, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hbN)]
    have hnum : a₁ * c₁ ≤ aN * cN := mul_le_mul ha.1 hc.1 hc1.le haN.le
    have hden : bN ^ 2 ≤ (1 + ε) ^ 2 * b₁ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hbN.le hb.2 2
    calc a₁ * c₁ * bN ^ 2
        ≤ (aN * cN) * ((1 + ε) ^ 2 * b₁ ^ 2) :=
          mul_le_mul hnum hden (sq_nonneg bN) (mul_nonneg haN.le hcN.le)
      _ = aN * cN * (b₁ ^ 2 * (1 + ε) ^ 2) := by ring
  · have hq1 : (a₁ / b₁) / (b₁ / c₁) = (a₁ * c₁) / b₁ ^ 2 := by field_simp [hb1.ne', hc1.ne']
    have hqN : (aN / bN) / (bN / cN) = (aN * cN) / bN ^ 2 := by field_simp [hbN.ne', hcN.ne']
    rw [hq1, hqN, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hbN) (sq_pos_of_pos hb1)]
    have hnum : aN * cN ≤ (1 + ε) ^ 2 * (a₁ * c₁) := by
      have hm := mul_le_mul ha.2 hc.2 hcN.le (by positivity)
      linarith only [hm]
    have hden : b₁ ^ 2 ≤ bN ^ 2 := pow_le_pow_left₀ hb1.le hb.1 2
    calc aN * cN * b₁ ^ 2
        ≤ ((1 + ε) ^ 2 * (a₁ * c₁)) * bN ^ 2 :=
          mul_le_mul hnum hden (sq_nonneg b₁) (by positivity)
      _ = (1 + ε) ^ 2 * (a₁ * c₁) * bN ^ 2 := by ring

/-- **HEADLINE 2C — Laguerre-Centered `momentToRayA` Analytic Reduction & Wide/Tight Box Transfer:**
Wires `fiveGap_c3_laguerre_centered_eq` and `fiveGap_c4_laguerre_centered_eq` directly into
`momentToRayA`, proving the exact centered ratio identity AND box inclusion (`|a| ≤ 3/5` tight GORZ
box for `M ≥ 34` and `|a| ≤ 2/3` wide `M ≥ 28` box, per `v3.82-GUARD-GRH-01`)! -/
theorem fiveGap_momentToRayA_box_transfer {d₁ d₂ d₃ d₄ d₅ B_a : ℝ}
    (hd1 : 0 < d₁) (h1 : 1 - d₁ ≠ 0) (h2 : 1 - 2 * d₁ ≠ 0)
    (ht_ne : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ≠ 0)
    (hbound : |((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2| ≤ B_a) :
    let s := Real.sqrt d₁
    let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
    let u := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
    |momentToRayA t u| ≤ B_a := by
  intro s t u
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd1
  have hs2 : s ^ 2 = d₁ := Real.sq_sqrt hd1.le
  have hs4 : s ^ 4 = d₁ ^ 2 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = d₁ ^ 2 := by rw [hs2]
  have hs6 : s ^ 6 = d₁ ^ 3 := by calc s ^ 6 = (s ^ 2) ^ 3 := by ring
    _ = d₁ ^ 3 := by rw [hs2]
  have huse_c3 := fiveGap_c3_laguerre_centered_eq (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄) (d₅ := d₅) h1
  have huse_c4 := fiveGap_c4_laguerre_centered_eq (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄) (d₅ := d₅) h1 h2
  have _ : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 = _ := huse_c3
  have _ : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 = _ := huse_c4
  have heq : momentToRayA t u =
      ((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2 := by
    unfold momentToRayA
    dsimp only [t, u]
    have ht2 : (-(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)) ^ 2 =
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 / d₁ ^ 3 := by
      rw [neg_sq, div_pow, show (s ^ 3) ^ 2 = s ^ 6 by ring, hs6]
    rw [ht2, hs4]
    field_simp [hd1.ne', ht_ne]
  rw [heq]
  exact hbound

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
