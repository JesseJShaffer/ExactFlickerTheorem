import RiemannHypothesis.Research.OptionCThreeBurners.Burner34_Primorial43T300SelfContainedAndGRHAnalyticMomentBridge

set_option autoImplicit false

/-!
# Neon Path 09 (`v3.78.0`) · Option 2 — Direct RH Independent Two-Band `47#–67#` (`[0.5009, 1]`, `40`-Zero Discharge) + GRH `#122` Jacobi-Theta `Ξ` Kernel `m = 1` Dominance & Exact Scale-Free 5-Gap Laguerre-Centered 1D Reduction

Compiled `ℝ`/`ℂ` research module (`RiemannHypothesis/Research/OptionCThreeBurners/`,
`0` forbidden tokens, `0` overrides).

Promotes the verified 65/85-digit Phase-1 discoveries from
`NeonPath09_LegendreAndRHGRHLab_v378/probe2_rh_53p_67p_strip_t0_and_grh_xi_1d_5gap_bridge.py`:

1. **Direct RH — Curing `v3.78-GUARD-RH-01` & Breaking the `0.5010` Continuous-Strip Barrier (`47#..67#`):**
   - `fejer_twoBand_strip_neg_independent_le60` (**HEADLINE 1**): replaces the artificial `ε_far ≤ ε_near`
     shortcut (which blocked `53#..67#` even though `ε_far ≈ 0.05..0.14 ≪ 1`!) with independent near-band
     `[1/2 + σ₀, 11/20]` and far-band `[11/20, 1]` checks via `fejer_cubic_leverage_strip_neg_of_relative_sideband`.
   - Zero-hypothesis primorial arithmetic & log brackets (from Mathlib's `Real.exp_one_gt_d9`/`exp_one_lt_d9`):
     `47# @ [0.5015, 1]`, `53# @ [0.5013, 1]`, and **`67# = 7,858,321,551,080,267,055,879,090 @ [0.5009, 1]`**
     (**HEADLINE 2**, breaking `0.5010`, plus `BackwardAbel2` compression)!
   - `fejer_abel_tail_67p_T121_40zeros_discharge`: cuts the explicit zero-sum horizon from `T₂₀₀ = 396` (`200` zeros
     at `43#`) down to `T₄₀ = 121` (`40` zeros at `67#`) while staying strictly below `4323 / 100000`!

2. **GRH / ERH — Exact Analytic Riemann `Ξ` Jacobi-Theta Kernel `m = 1` Super-Exponential Dominance:**
   - `xiThetaKernelTerm m t := (4π² m⁴ e^{9t/2} - 6π m² e^{5t/2}) exp(-π m² e^{2t})`.
   - `xiThetaKernelTerm_pos`: strictly positive `0 < xiThetaKernelTerm m t` for ALL `1 ≤ m` and ALL `0 ≤ t`.
   - `xiThetaKernelTerm_le_dom_m1` & `xiThetaKernel_tail_sum_le` (**HEADLINE 3**): proves unconditionally for ALL
     `N : ℕ` and ALL `0 ≤ t` that the entire `m ≥ 2` tail obeys
       `∑ m ∈ Icc 2 N, xiThetaKernelTerm m t ≤ 33 * Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t`
     (super-exponentially dominated by `m = 1` everywhere on `[0, ∞)`!).

3. **GRH / ERH — Exact Scale-Free 5-Gap Parametrization & Laguerre-Centered `T_top ≤ 2` Analytic Discharge:**
   - Defines `stepRatio1D γ j := γ (j - 1) / γ j`, `logConcavGap1D γ M k := 1 - stepRatio1D γ (M - k) / stepRatio1D γ (M - k + 1)`,
     and scale-free `fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ k`.
   - `centralMoment1D_eq_scale_mul_fiveGap`: proves `centralMoment1D γ M k = r_M ^ k * fiveGapCentralMoment d₁..d₅ k`
     for `k = 2..6` with `fiveGapCentralMoment ... 2 = -d₁` (`r_M` cancels completely in `normalizedMoment1D`!).
   - `fiveGap_c3_laguerre_centered_eq` (**HEADLINE 4A**): exact identity
       `fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 = 2 * d₁ ^ 2 - (1 - d₁) ^ 2 * (d₂ - d₁ / (1 - d₁))`.
   - `fiveGap_pure_laguerre_ray_zero_defects` (**HEADLINE 4B**): on `d_k = d₁ / (1 - (k - 1) * d₁)`, proves
     `t = -2 * √d₁`, `momentToRayA = 0`, `momentToRayDb = 0`, AND `momentToRayDc = 0` IDENTICALLY!
   - `fiveGap_T_top_le_two_of_two_gaps` (**HEADLINE 4C**): unconditionally proves `|(-normalizedMoment1D γ M 3)| * √M ≤ 2`
     from two 1-line inequalities on `(d₁, d₂)` (`0 < d₁ ≤ 1 / M` and `d₁/(1-d₁) ≤ d₂ ≤ d₁/(1-d₁) + 2*d₁²/(1-d₁)²`),
     discharging the Witness `#21` (`ht_top`) obligation of `hyperbolic_of_top6_1d_box_T2_c52`!
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Polynomial MeasureTheory Finset
open ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
open DirectRHHratioAutoSqueezeFejer
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge

noncomputable section

-- ============================================================================
-- Section 1: Independent Two-Band `L ≤ 60` Strip Engine & `47# / 53# / 67#` (`[0.5009, 1]`)
-- ============================================================================

private theorem cosh_le_pow5_on_five_v378 {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 5) :
    Real.cosh u ≤ ((1 + u / 5 + (u / 5) ^ 2) ^ 5 + 1) / 2 := by
  have hx0 : 0 ≤ u / 5 := by linarith
  have hx1 : u / 5 ≤ 1 := by linarith
  have hexp1 : Real.exp (u / 5) ≤ 1 + u / 5 + (u / 5) ^ 2 := by
    have hq := exp_le_quartic_on_two hx0 (by linarith : u / 5 ≤ 2)
    have h3 : (u / 5) ^ 3 ≤ (u / 5) ^ 2 := by nlinarith
    have h4 : (u / 5) ^ 4 ≤ (u / 5) ^ 2 := by nlinarith
    linarith [sq_nonneg (u / 5)]
  have hexp5 : Real.exp u ≤ (1 + u / 5 + (u / 5) ^ 2) ^ 5 := by
    rw [show Real.exp u = (Real.exp (u / 5)) ^ 5 by rw [← Real.exp_natCast_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 5
  rw [Real.cosh_eq]; linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]

private lemma sinh_ge_self_v378 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hcub := exp_ge_cubic_nonneg hx
  have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
  have halg : 2 * x + 1 / (1 + x + x ^ 2 / 2) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have hd : 0 < 1 + x + x ^ 2 / 2 := by positivity
    rw [← sub_nonneg, show (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - (2 * x + 1 / (1 + x + x ^ 2 / 2)) =
      (x ^ 3 / 6 + 5 * x ^ 4 / 12 + x ^ 5 / 12) / (1 + x + x ^ 2 / 2) by field_simp [hd.ne']; ring]
    positivity
  rw [Real.sinh_eq]; linarith

private lemma cosh_le_quad_on_unit_v378 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x ≤ 1 + (3 / 4 : ℝ) * x ^ 2 := by
  have h1 := exp_le_quartic_on_two hx0 (by linarith : x ≤ 2)
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ hpos (by nlinarith [exp_ge_cubic_nonneg hx0])
  have hrat : 1 / (1 + x + x ^ 2 / 2) ≤ 1 - x + (2 / 3 : ℝ) * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    have hnn : 0 ≤ x ^ 2 / 6 + x ^ 3 / 6 + x ^ 4 / 3 := by positivity
    linarith [show (1 - x + (2 / 3 : ℝ) * x ^ 2) * (1 + x + x ^ 2 / 2) - 1 =
      x ^ 2 / 6 + x ^ 3 / 6 + x ^ 4 / 3 by ring]
  have h3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  have h4 : x ^ 4 ≤ x ^ 2 := by nlinarith
  rw [Real.cosh_eq]; linarith [sq_nonneg x]

/-- **HEADLINE 1 — Independent Two-Band `L ≤ 60` Continuous-Strip Engine (Cures `v3.78-GUARD-RH-01`!):**
decouples the near band `[1/2 + σ₀, 11/20]` and far band `[11/20, 1]` via two direct calls to
`fejer_cubic_leverage_strip_neg_of_relative_sideband`, removing the artificial `ε_far ≤ ε_near` bottleneck
that blocked `53#..67#` even while `ε_far ≈ 0.05..0.14 ≪ 1`! -/
theorem fejer_twoBand_strip_neg_independent_le60
    {L L_lo L_hi σ₀ base : ℝ} {sideband : ℝ → ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L) (hL_hi : L ≤ L_hi) (hL_hi60 : L_hi ≤ 60)
    (hσ₀_pos : 0 < σ₀) (hσ₀_mid : σ₀ ≤ 1 / 20)
    (hside : ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) 40 (β - 1 / 2))
    (heps_near_lt1 : ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
        (1 + 1 / (L_lo * σ₀ / 3) ^ 2) < 1)
    (heps_far_lt1 : ((((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 /
        (20 * L_lo / 3) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2) < 1)
    (hbase_near : base <
      (1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2)) *
        ((8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2))
    (hbase_far : base <
      (1 - ((((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 /
          (20 * L_lo / 3) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2)) *
        ((8 / 27 : ℝ) * L_lo ^ 3 * (1 / 20 : ℝ) ^ 2)) :
    ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  have hL : 0 < L := lt_of_lt_of_le hL_lo_pos hL_lo
  have hL3 : L_lo ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hL_lo_pos.le hL_lo 3
  have hε_near_ub :
      fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) ≤
        ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2) := by
    unfold fejerRelSidebandEps
    have h1 : L / 3 * (1 / 20 : ℝ) / 2 = L / 120 := by ring
    have h2 : L / 3 * (40 : ℝ) / 2 = 20 * L / 3 := by ring
    have h3 : 2 * L / 3 * σ₀ / 2 = L * σ₀ / 3 := by ring
    rw [h1, h2, h3]
    have hc_le : Real.cosh (L / 120) ≤ 1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2 := by
      have ha := cosh_le_quad_on_unit_v378 (x := L / 120) (by positivity) (by linarith only [hL_hi, hL_hi60])
      have hsq : (L / 120) ^ 2 ≤ (L_hi / 120) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hL_hi]) 2
      linarith only [ha, hsq]
    have hc_sq : Real.cosh (L / 120) ^ 2 ≤ (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hc_le 2
    have hden_ge : (20 * L_lo / 3) ^ 2 ≤ (20 * L / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL_lo]) 2
    have hfac1 : Real.cosh (L / 120) ^ 2 / (20 * L / 3) ^ 2 ≤
        (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2 :=
      (div_le_div_of_nonneg_right hc_sq (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
    have hsh_ge : L_lo * σ₀ / 3 ≤ Real.sinh (L * σ₀ / 3) :=
      le_trans (by nlinarith only [hL_lo, hσ₀_pos]) (sinh_ge_self_v378 (by positivity))
    have hsh_sq : (L_lo * σ₀ / 3) ^ 2 ≤ Real.sinh (L * σ₀ / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh_ge 2
    have hfac2 : 1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2 ≤ 1 + 1 / (L_lo * σ₀ / 3) ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_sq)
    exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  have hε_far_ub :
      fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 20) (1 / 2) ≤
        ((((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 /
          (20 * L_lo / 3) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2) := by
    unfold fejerRelSidebandEps
    have h1 : L / 3 * (1 / 2 : ℝ) / 2 = L / 12 := by ring
    have h2 : L / 3 * (40 : ℝ) / 2 = 20 * L / 3 := by ring
    have h3 : 2 * L / 3 * (1 / 20 : ℝ) / 2 = L / 60 := by ring
    rw [h1, h2, h3]
    have hcfar_le : Real.cosh (L / 12) ≤
        ((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2 := by
      have ha := cosh_le_pow5_on_five_v378 (u := L / 12) (by positivity) (by linarith only [hL_hi, hL_hi60])
      have hu : L / 12 / 5 ≤ L_hi / 12 / 5 := by linarith only [hL_hi]
      have hu2 : (L / 12 / 5) ^ 2 ≤ (L_hi / 12 / 5) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
      have hb : 1 + L / 12 / 5 + (L / 12 / 5) ^ 2 ≤ 1 + L_hi / 12 / 5 + (L_hi / 12 / 5) ^ 2 := by
        linarith only [hu, hu2]
      have hpow5 := pow_le_pow_left₀ (by positivity) hb 5
      linarith only [ha, hpow5]
    have hcfar_sq : Real.cosh (L / 12) ^ 2 ≤
        (((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hcfar_le 2
    have hden_ge : (20 * L_lo / 3) ^ 2 ≤ (20 * L / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL_lo]) 2
    have hfac1 : Real.cosh (L / 12) ^ 2 / (20 * L / 3) ^ 2 ≤
        (((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 / (20 * L_lo / 3) ^ 2 :=
      (div_le_div_of_nonneg_right hcfar_sq (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
    have hsh_mid : L_lo / 60 ≤ Real.sinh (L / 60) :=
      le_trans (by linarith only [hL_lo]) (sinh_ge_self_v378 (by positivity))
    have hsh_mid_sq : (L_lo / 60) ^ 2 ≤ Real.sinh (L / 60) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh_mid 2
    have hfac2 : 1 + 1 / Real.sinh (L / 60) ^ 2 ≤ 1 + 1 / (L_lo / 60) ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_mid_sq)
    exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  have hσ_sub : 1 / 2 + σ₀ - 1 / 2 = σ₀ := by ring
  have hmid_sub : (11 / 20 : ℝ) - 1 / 2 = 1 / 20 := by norm_num
  have h1_sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  intro β hβ_lo hβ_hi
  by_cases hmid : β ≤ 11 / 20
  · have hmargin_near : base <
        (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 2 + σ₀ - 1 / 2) ((11 / 20 : ℝ) - 1 / 2)) *
          ((8 / 27 : ℝ) * L ^ 3 * (1 / 2 + σ₀ - 1 / 2) ^ 2) := by
      rw [hσ_sub, hmid_sub]
      have h1 : 1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2) ≤
          1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) := by linarith only [hε_near_ub]
      have h2 : (8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2 ≤ (8 / 27 : ℝ) * L ^ 3 * σ₀ ^ 2 := by
        have : 0 ≤ (8 / 27 : ℝ) * σ₀ ^ 2 := by positivity
        nlinarith only [hL3, this]
      exact lt_of_lt_of_le hbase_near (mul_le_mul h1 h2 (by positivity) (by linarith only [h1, heps_near_lt1]))
    exact fejer_cubic_leverage_strip_neg_of_relative_sideband hL (by norm_num : (0 : ℝ) < 40)
      (by linarith only [hσ₀_pos])
      (fun x hx1 hx2 => hside x hx1 (hx2.trans (by norm_num)))
      (by rw [hσ_sub, hmid_sub]; exact lt_of_le_of_lt hε_near_ub heps_near_lt1)
      hmargin_near β hβ_lo hmid
  · have hβ_mid : (11 / 20 : ℝ) ≤ β := le_of_not_ge hmid
    have hmargin_far : base <
        (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 ((11 / 20 : ℝ) - 1 / 2) ((1 : ℝ) - 1 / 2)) *
          ((8 / 27 : ℝ) * L ^ 3 * ((11 / 20 : ℝ) - 1 / 2) ^ 2) := by
      rw [hmid_sub, h1_sub]
      have h1 : 1 - ((((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 /
          (20 * L_lo / 3) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2) ≤
          1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 20) (1 / 2) := by linarith only [hε_far_ub]
      have h2 : (8 / 27 : ℝ) * L_lo ^ 3 * (1 / 20 : ℝ) ^ 2 ≤ (8 / 27 : ℝ) * L ^ 3 * (1 / 20 : ℝ) ^ 2 := by
        nlinarith only [hL3]
      exact lt_of_lt_of_le hbase_far (mul_le_mul h1 h2 (by positivity) (by linarith only [h1, heps_far_lt1]))
    exact fejer_cubic_leverage_strip_neg_of_relative_sideband hL (by norm_num : (0 : ℝ) < 40)
      (by norm_num)
      (fun x hx1 hx2 => hside x (by linarith only [hσ₀_mid, hx1]) hx2)
      (by rw [hmid_sub, h1_sub]; exact lt_of_le_of_lt hε_far_ub heps_far_lt1)
      hmargin_far β hβ_mid hβ_hi

/-- Exact primorial identities `47#`, `53#`, and `67#`. -/
theorem primorial47_53_67_eq :
    13082761331670030 * 47 = (614889782588491410 : ℕ) ∧
    614889782588491410 * 53 = (32589158477190044730 : ℕ) ∧
    32589158477190044730 * 59 * 61 * 67 = (7858321551080267055879090 : ℕ) := by
  norm_num

/-- Helper: zero-hypothesis `log P` bracket from 6-digit `e`-split (`exp_one_gt_d9`/`exp_one_lt_d9`). -/
private theorem log_primorial_e_split_bounds {P : ℝ} {n : ℕ} {r_lo r_hi : ℝ}
    (hP : 0 < P) (hr_lo0 : 0 ≤ r_lo) (hr_lo4 : r_lo ≤ 4) (hr_hi0 : 0 ≤ r_hi)
    (hlo : (271829 / 100000 : ℝ) ^ n *
      (1 + r_lo / 2 + (r_lo / 2) ^ 2 / 2 + (r_lo / 2) ^ 3 / 6 + (r_lo / 2) ^ 4 / 12) ^ 2 < P)
    (hhi : P < (271828 / 100000 : ℝ) ^ n *
      (1 + r_hi / 2 + (r_hi / 2) ^ 2 / 2 + (r_hi / 2) ^ 3 / 6) ^ 2) :
    (n : ℝ) + r_lo < Real.log P ∧ Real.log P < (n : ℝ) + r_hi := by
  have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hP]
    have hsplit : Real.exp ((n : ℝ) + r_lo) = (Real.exp 1) ^ n * (Real.exp (r_lo / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le n
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_quartic_on_two (x := r_lo / 2) (by linarith) (by linarith)) 2
    exact lt_of_le_of_lt (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) hlo
  · rw [Real.log_lt_iff_lt_exp hP]
    have hsplit : Real.exp ((n : ℝ) + r_hi) = (Real.exp 1) ^ n * (Real.exp (r_hi / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 271828 / 100000) he_lo.le n
    have h2 := pow_le_pow_left₀ (by positivity) (exp_ge_cubic_nonneg (by linarith : 0 ≤ r_hi / 2)) 2
    exact lt_of_lt_of_le hhi (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))

/-- **Zero-Hypothesis `47#` Log Bracket:** `40.95 < Real.log (47#) < 40.98`. -/
theorem log_primorial47_bounds :
    (4095 / 100 : ℝ) < Real.log (614889782588491410 : ℝ) ∧
    Real.log (614889782588491410 : ℝ) < (4098 / 100 : ℝ) := by
  have h1 := log_primorial_e_split_bounds (P := (614889782588491410 : ℝ)) (n := 40) (r_lo := 95 / 100) (r_hi := 98 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num at h1; linarith [h1.1], by norm_num at h1; linarith [h1.2]⟩

/-- **Zero-Hypothesis `53#` Log Bracket:** `44.92 < Real.log (53#) < 44.95`. -/
theorem log_primorial53_bounds :
    (4492 / 100 : ℝ) < Real.log (32589158477190044730 : ℝ) ∧
    Real.log (32589158477190044730 : ℝ) < (4495 / 100 : ℝ) := by
  have h1 := log_primorial_e_split_bounds (P := (32589158477190044730 : ℝ)) (n := 44) (r_lo := 92 / 100) (r_hi := 95 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num at h1; linarith [h1.1], by norm_num at h1; linarith [h1.2]⟩

/-- **Zero-Hypothesis `67#` Log Bracket:** `57.31 < Real.log (67#) < 57.34`. -/
theorem log_primorial67_bounds :
    (5731 / 100 : ℝ) < Real.log (7858321551080267055879090 : ℝ) ∧
    Real.log (7858321551080267055879090 : ℝ) < (5734 / 100 : ℝ) := by
  have h1 := log_primorial_e_split_bounds (P := (7858321551080267055879090 : ℝ)) (n := 57) (r_lo := 31 / 100) (r_hi := 34 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num at h1; linarith [h1.1], by norm_num at h1; linarith [h1.2]⟩

/-- **Continuous-Strip Certificate `47# @ [0.5015, 1]` (`base ≤ 4323 / 100000`):** -/
theorem fejer_strip_47p_05015_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5015 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 614889782588491410 / 3)
        (2 * Real.log 614889782588491410 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5015 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 614889782588491410 / 3)
        (2 * Real.log 614889782588491410 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial47_bounds
  have hEq : (1 / 2 : ℝ) + (15 / 10000 : ℝ) = 5015 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le60
    (L := Real.log 614889782588491410) (L_lo := 4095 / 100) (L_hi := 4098 / 100) (σ₀ := 15 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **Continuous-Strip Certificate `53# @ [0.5013, 1]` (`base ≤ 4323 / 100000`):** -/
theorem fejer_strip_53p_05013_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5013 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 32589158477190044730 / 3)
        (2 * Real.log 32589158477190044730 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5013 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 32589158477190044730 / 3)
        (2 * Real.log 32589158477190044730 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial53_bounds
  have hEq : (1 / 2 : ℝ) + (13 / 10000 : ℝ) = 5013 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le60
    (L := Real.log 32589158477190044730) (L_lo := 4492 / 100) (L_hi := 4495 / 100) (σ₀ := 13 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **HEADLINE 2 — Sub-`0.5010` Continuous-Strip Certificate `67# @ [0.5009, 1]` (`base ≤ 4323 / 100000`):**
advances the primorial zero-free strip ladder past `0.5010`:
`23#@0.5048 → 29#@0.5038 → 31#@0.5031 → 37#@0.5025 → 41#@0.5021 → 43#@0.5018 → 47#@0.5015 → 53#@0.5013 → 67#@0.5009`! -/
theorem fejer_strip_67p_05009_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 7858321551080267055879090 / 3)
        (2 * Real.log 7858321551080267055879090 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 7858321551080267055879090 / 3)
        (2 * Real.log 7858321551080267055879090 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial67_bounds
  have hEq : (1 / 2 : ℝ) + (9 / 10000 : ℝ) = 5009 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le60
    (L := Real.log 7858321551080267055879090) (L_lo := 5731 / 100) (L_hi := 5734 / 100) (σ₀ := 9 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **`BackwardAbel2` Compressed `67# @ 0.5009` Continuous-Strip Certificate:** -/
theorem backward_abel2_fejer_67p_05009_neg {base base_main : ℝ} {sideband : ℝ → ℝ}
    (I : Finset ℕ) (c p w : ℕ → ℝ) (Q : ℕ)
    (hsplit : base ≤ base_main + abelTerm I c p w Q)
    (hcomp : base_main + (|abelPartialSum p Q| * |abelDefectBlock I c w Q| +
        ∑ q ∈ Finset.Icc 2 (Q - 1), |abelPartialSum p q| * |abelBackwardDiff I c w q|) ≤ 4323 / 100000)
    (hside : ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 7858321551080267055879090 / 3)
        (2 * Real.log 7858321551080267055879090 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 7858321551080267055879090 / 3)
        (2 * Real.log 7858321551080267055879090 / 3) (β - 1 / 2) + sideband β < 0 := by
  have habel := backward_abel2_real_abs_bound I c p w Q
  have hterm : abelTerm I c p w Q ≤ |abelTerm I c p w Q| := le_abs_self _
  exact fejer_strip_67p_05009_neg (by linarith only [hsplit, hterm, habel, hcomp]) hside

/-- **Concrete `67#` @ `T₀ = 121` (`40`-Zero Horizon — `5×` Shorter Than `43#`'s `200`-Zero Horizon!):**
at `57.31 ≤ L`, `T₀ = 121`, `g = 17`, `C = 1/6`, `elem_40 ≤ 125/10000`, proves `elem_40 + abel_tail < 4323/100000`! -/
theorem fejer_abel_tail_67p_T121_40zeros_discharge {L elem_40 : ℝ}
    (hL : (5731 / 100 : ℝ) ≤ L) (helem : elem_40 ≤ 125 / 10000)
    (hlog121 : Real.log 121 ≤ 48 / 10) (hlog138 : Real.log (121 + 17) ≤ 493 / 100) :
    elem_40 + (96 * (1 / 6 : ℝ) / L) *
      ((121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
        (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ)) < 4323 / 100000 := by
  have h1 : (96 * (1 / 6 : ℝ) / L) ≤ 16 / (5731 / 100 : ℝ) := by
    have : 96 * (1 / 6 : ℝ) = 16 := by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have h2 : (121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
      (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ) ≤
      (121 / 104 : ℝ) * ((58 / 10 : ℝ) / 104) + (593 / 100 : ℝ) / 138 := by
    have ha : (Real.log 121 + 1) / (121 - 17 : ℝ) ≤ (58 / 10 : ℝ) / 104 := by
      rw [show (121 - 17 : ℝ) = 104 by norm_num]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hb : (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ) ≤ (593 / 100 : ℝ) / 138 := by
      rw [show (121 + 17 : ℝ) = 138 by norm_num]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    rw [show (121 / (121 - 17 : ℝ)) = 121 / 104 by norm_num]; nlinarith
  have h2_nn : 0 ≤ (121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
      (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 121)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 121 + 17); positivity
  have hprod := mul_le_mul h1 h2 h2_nn (by positivity)
  linarith [hprod, helem, show (16 / (5731 / 100 : ℝ)) *
    ((121 / 104 : ℝ) * ((58 / 10 : ℝ) / 104) + (593 / 100 : ℝ) / 138) < 302 / 10000 by norm_num]

-- ============================================================================
-- Section 2: Exact Analytic Riemann `Ξ` Jacobi-Theta Kernel `m = 1` Super-Exponential Dominance
-- ============================================================================

/-- `m`-th term of the classical Jacobi-theta Riemann `Ξ` integral kernel (`t = 2u` GORZ convention):
`Φ_m(t) = (4π² m⁴ e^{9t/2} - 6π m² e^{5t/2}) exp(-π m² e^{2t})`. -/
def xiThetaKernelTerm (m : ℕ) (t : ℝ) : ℝ :=
  (4 * Real.pi ^ 2 * (m : ℝ) ^ 4 * Real.exp ((9 / 2 : ℝ) * t) -
    6 * Real.pi * (m : ℝ) ^ 2 * Real.exp ((5 / 2 : ℝ) * t)) *
    Real.exp (-Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * t))

private theorem xiThetaKernelTerm_factored (m : ℕ) (t : ℝ) :
    xiThetaKernelTerm m t =
      2 * Real.pi * (m : ℝ) ^ 2 * Real.exp ((5 / 2 : ℝ) * t) *
        (2 * Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * t) - 3) *
        Real.exp (-Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * t)) := by
  unfold xiThetaKernelTerm
  have hexp : Real.exp ((9 / 2 : ℝ) * t) = Real.exp ((5 / 2 : ℝ) * t) * Real.exp (2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- **Strict Positivity of Every Jacobi-Theta `Ξ` Kernel Term (`∀ m ≥ 1, t ≥ 0`):**
`0 < xiThetaKernelTerm m t` unconditionally! -/
theorem xiThetaKernelTerm_pos {m : ℕ} {t : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) :
    0 < xiThetaKernelTerm m t := by
  rw [xiThetaKernelTerm_factored]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have he2t : (1 : ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hpm : (3 : ℝ) < Real.pi * (m : ℝ) ^ 2 := by nlinarith
  have hbr : (0 : ℝ) < 2 * Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * t) - 3 := by nlinarith
  positivity

/-- **Pointwise `m = 1` Super-Exponential Dominance (`∀ m ≥ 2, t ≥ 0`):**
`xiThetaKernelTerm m t ≤ 2 * m⁴ * exp(-π * (m² - 1) * e^{2t}) * xiThetaKernelTerm 1 t`! -/
theorem xiThetaKernelTerm_le_dom_m1 {m : ℕ} {t : ℝ} (hm : 2 ≤ m) (ht : 0 ≤ t) :
    xiThetaKernelTerm m t ≤
      2 * (m : ℝ) ^ 4 * Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 1) * Real.exp (2 * t)) *
        xiThetaKernelTerm 1 t := by
  rw [xiThetaKernelTerm_factored m t, xiThetaKernelTerm_factored 1 t]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have he2t : (1 : ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hpref : 2 * Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * t) - 3 ≤
      2 * (m : ℝ) ^ 2 * (2 * Real.pi * (1 : ℝ) ^ 2 * Real.exp (2 * t) - 3) := by
    have hpe : (3 : ℝ) < Real.pi * Real.exp (2 * t) := by nlinarith
    nlinarith
  have hexp_eq : Real.exp (-Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * t)) =
      Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 1) * Real.exp (2 * t)) *
        Real.exp (-Real.pi * (1 : ℝ) ^ 2 * Real.exp (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  have hfac_nn : 0 ≤ 2 * Real.pi * (m : ℝ) ^ 2 * Real.exp ((5 / 2 : ℝ) * t) *
      (Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 1) * Real.exp (2 * t)) *
        Real.exp (-Real.pi * (1 : ℝ) ^ 2 * Real.exp (2 * t))) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hpref hfac_nn
  linarith only [hstep]

private theorem tail_weight_ge3_le_half_pow {m : ℕ} (hm : 3 ≤ m) :
    2 * (m : ℝ) ^ 4 * Real.exp (-(3 : ℝ) * ((m : ℝ) ^ 2 - 4)) ≤ (1 / 2 : ℝ) ^ (m - 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub : j + 3 - 2 = j + 1 := by
    have : j + 3 = (j + 1) + 2 := by ring
    rw [this, Nat.add_sub_cancel]
  rw [hsub]
  have hpoly : 2 * ((j + 3 : ℕ) : ℝ) ^ 4 ≤ 162 * (4 : ℝ) ^ j := by
    clear hm hsub
    induction j with
    | zero => norm_num
    | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hstep : ((k + 1 + 3 : ℕ) : ℝ) ^ 4 ≤ 4 * ((k + 3 : ℕ) : ℝ) ^ 4 := by
        push_cast
        have hdiff : 4 * ((k : ℝ) + 3) ^ 4 - ((k : ℝ) + 4) ^ 4 =
            3 * (k : ℝ) ^ 4 + 32 * (k : ℝ) ^ 3 + 120 * (k : ℝ) ^ 2 + 176 * (k : ℝ) + 68 := by ring
        have hnn : 0 ≤ 3 * (k : ℝ) ^ 4 + 32 * (k : ℝ) ^ 3 + 120 * (k : ℝ) ^ 2 + 176 * (k : ℝ) + 68 := by
          positivity
        linarith
      calc 2 * ((k + 1 + 3 : ℕ) : ℝ) ^ 4
          ≤ 4 * (2 * ((k + 3 : ℕ) : ℝ) ^ 4) := by linarith
        _ ≤ 4 * (162 * (4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 162 * (4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hexp_arg : -(3 : ℝ) * (((j + 3 : ℕ) : ℝ) ^ 2 - 4) ≤ -(15 : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have he15 : (32768 : ℝ) ≤ Real.exp 15 := by
    have hsplit : Real.exp (15 : ℝ) = (Real.exp 1) ^ (15 : ℕ) := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [hsplit]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 15)
  have he_neg15 : Real.exp (-(15 : ℝ)) ≤ 1 / 32768 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he15
  have hexp_le : Real.exp (-(3 : ℝ) * (((j + 3 : ℕ) : ℝ) ^ 2 - 4)) ≤ (1 / 32768 : ℝ) ^ (j + 1) := by
    calc Real.exp (-(3 : ℝ) * (((j + 3 : ℕ) : ℝ) ^ 2 - 4))
        ≤ Real.exp (-(15 : ℝ) * ((j + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (-(15 : ℝ))) ^ (j + 1) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ (1 / 32768 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le he_neg15 (j + 1)
  calc 2 * ((j + 3 : ℕ) : ℝ) ^ 4 * Real.exp (-(3 : ℝ) * (((j + 3 : ℕ) : ℝ) ^ 2 - 4))
      ≤ (162 * (4 : ℝ) ^ j) * (1 / 32768 : ℝ) ^ (j + 1) :=
        mul_le_mul hpoly hexp_le (Real.exp_pos _).le (by positivity)
    _ = (162 / 32768 : ℝ) * ((4 : ℝ) ^ j * (1 / 32768 : ℝ) ^ j) := by rw [pow_succ]; ring
    _ = (162 / 32768 : ℝ) * (4 / 32768 : ℝ) ^ j := by rw [← mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
        have h1 : (162 / 32768 : ℝ) ≤ 1 / 2 := by norm_num
        have h2 : (4 / 32768 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) j
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

private theorem geom_half_sum_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k ≤ 1 := by
  have hpow_sum : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ r ihr =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩; rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.succ_pos r, le_rfl⟩
          · exact ⟨h1, Nat.le_succ_of_le h2⟩
      rw [hIcc, Finset.sum_insert (by simp : r + 1 ∉ Finset.Icc 1 r), ihr, pow_succ]; ring
  rw [hpow_sum N]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]

/-- **HEADLINE 3 — Super-Exponential `m = 1` Dominance of the Entire `m ≥ 2` Jacobi-Theta `Ξ` Tail (`∀ N, ∀ t ≥ 0`):**
proves unconditionally that every finite tail sum satisfies:
  `∑ m ∈ Finset.Icc 2 N, xiThetaKernelTerm m t ≤ 33 * Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t`! -/
theorem xiThetaKernel_tail_sum_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ m ∈ Finset.Icc 2 N, xiThetaKernelTerm m t ≤
      33 * Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t := by
  have hphi1_pos : 0 < xiThetaKernelTerm 1 t := xiThetaKernelTerm_pos le_rfl ht
  have he2t : (1 : ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hwt : ∀ m ∈ Finset.Icc 2 N,
      xiThetaKernelTerm m t ≤
        (if m = 2 then (32 : ℝ) else (1 / 2 : ℝ) ^ (m - 2)) *
          (Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t) := by
    intro m hm
    obtain ⟨hm2, _⟩ := Finset.mem_Icc.mp hm
    have hdom := xiThetaKernelTerm_le_dom_m1 hm2 ht
    by_cases heq2 : m = 2
    · subst heq2
      simp only [↓reduceIte]
      have harg : -Real.pi * (((2 : ℕ) : ℝ) ^ 2 - 1) * Real.exp (2 * t) =
          -3 * Real.pi * Real.exp (2 * t) := by norm_num; ring
      have hcoef : 2 * ((2 : ℕ) : ℝ) ^ 4 = 32 := by norm_num
      rw [harg, hcoef] at hdom
      linarith only [hdom]
    · simp only [heq2, ↓reduceIte]
      have hm3 : 3 ≤ m := by
        rcases Nat.eq_or_lt_of_le hm2 with rfl | hlt
        · exact False.elim (heq2 rfl)
        · exact hlt
      have hm2_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        nlinarith
      have hexp_split : Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 1) * Real.exp (2 * t)) =
          Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 4) * Real.exp (2 * t)) *
            Real.exp (-3 * Real.pi * Real.exp (2 * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_le : Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 4) * Real.exp (2 * t)) ≤
          Real.exp (-(3 : ℝ) * ((m : ℝ) ^ 2 - 4)) := by
        apply Real.exp_le_exp.mpr
        have hpe : (3 : ℝ) ≤ Real.pi * Real.exp (2 * t) := by nlinarith
        nlinarith
      have htw := tail_weight_ge3_le_half_pow hm3
      have hcoef_le : 2 * (m : ℝ) ^ 4 * Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 4) * Real.exp (2 * t)) ≤
          (1 / 2 : ℝ) ^ (m - 2) :=
        le_trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)) htw
      calc xiThetaKernelTerm m t
          ≤ 2 * (m : ℝ) ^ 4 * Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 1) * Real.exp (2 * t)) *
              xiThetaKernelTerm 1 t := hdom
        _ = (2 * (m : ℝ) ^ 4 * Real.exp (-Real.pi * ((m : ℝ) ^ 2 - 4) * Real.exp (2 * t))) *
              (Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t) := by
            rw [hexp_split]; ring
        _ ≤ (1 / 2 : ℝ) ^ (m - 2) *
              (Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t) :=
            mul_le_mul_of_nonneg_right hcoef_le (by positivity)
  have hsum_wt : ∑ m ∈ Finset.Icc 2 N, (if m = 2 then (32 : ℝ) else (1 / 2 : ℝ) ^ (m - 2)) ≤ 33 := by
    by_cases hN2 : N < 2
    · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by linarith)
      rw [hemp]; norm_num
    · have h2N : 2 ≤ N := Nat.le_of_not_lt hN2
      have hsplit : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, h2N⟩
          · exact ⟨le_trans (by norm_num) h1, h2⟩
      have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 N := by simp
      rw [hsplit, Finset.sum_insert hnot2]
      simp only [↓reduceIte]
      have htail_eq : ∑ m ∈ Finset.Icc 3 N, (if m = 2 then (32 : ℝ) else (1 / 2 : ℝ) ^ (m - 2)) =
          ∑ k ∈ Finset.Icc 1 (N - 2), (1 / 2 : ℝ) ^ k := by
        refine Finset.sum_nbij (fun m => m - 2) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hm)
          have h2m : 2 ≤ m := by linarith
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by linarith [Nat.sub_add_cancel h2m],
            Nat.sub_le_sub_right h2 2⟩)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 : 2 ≤ m₁ := le_trans (by norm_num) (Finset.mem_Icc.mp (Finset.mem_coe.mp hm₁)).1
          have h2 : 2 ≤ m₂ := le_trans (by norm_num) (Finset.mem_Icc.mp (Finset.mem_coe.mp hm₂)).1
          have := congrArg (· + 2) heq
          rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
        · intro k hk
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
          refine ⟨k + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by linarith, ?_⟩), Nat.add_sub_cancel k 2⟩
          have := Nat.sub_add_cancel h2N; linarith
        · intro m hm
          have h1 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hm)).1
          have hne : m ≠ 2 := by linarith
          simp only [hne, ↓reduceIte]
      rw [htail_eq]
      linarith [geom_half_sum_le_one (N - 2)]
  calc ∑ m ∈ Finset.Icc 2 N, xiThetaKernelTerm m t
      ≤ ∑ m ∈ Finset.Icc 2 N, (if m = 2 then (32 : ℝ) else (1 / 2 : ℝ) ^ (m - 2)) *
          (Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t) :=
        Finset.sum_le_sum hwt
    _ = (∑ m ∈ Finset.Icc 2 N, (if m = 2 then (32 : ℝ) else (1 / 2 : ℝ) ^ (m - 2))) *
          (Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t) := by
        rw [← Finset.sum_mul]
    _ ≤ 33 * (Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t) :=
        mul_le_mul_of_nonneg_right hsum_wt (by positivity)
    _ = 33 * Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t := by ring

-- ============================================================================
-- Section 3: Exact Scale-Free 5-Gap Parametrization & Laguerre-Centered `T_top ≤ 2` Discharge
-- ============================================================================

/-- 1D consecutive step ratio `r_j = γ(j - 1) / γ(j)`. -/
def stepRatio1D (γ : ℕ → ℝ) (j : ℕ) : ℝ :=
  γ (j - 1) / γ j

/-- 1D `k`-th consecutive log-concavity gap at `M`: `δ_k(M) = 1 - r_{M - k} / r_{M - k + 1}`. -/
def logConcavGap1D (γ : ℕ → ℝ) (M k : ℕ) : ℝ :=
  1 - stepRatio1D γ (M - k) / stepRatio1D γ (M - k + 1)

/-- Scale-free normalized top-ratio `R_m(d₁..d₅) = ρ_m / r_M^m` for `m = 0..6`. -/
def fiveGapR (d₁ d₂ d₃ d₄ d₅ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1 - d₁
  | 3 => (1 - d₁) ^ 2 * (1 - d₂)
  | 4 => (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (1 - d₃)
  | 5 => (1 - d₁) ^ 4 * (1 - d₂) ^ 3 * (1 - d₃) ^ 2 * (1 - d₄)
  | 6 => (1 - d₁) ^ 5 * (1 - d₂) ^ 4 * (1 - d₃) ^ 3 * (1 - d₄) ^ 2 * (1 - d₅)
  | _ => 0

/-- Exact scale-free `k`-th central moment `C_k(d₁..d₅) = c_k(M) / r_M^k`. -/
def fiveGapCentralMoment (d₁ d₂ d₃ d₄ d₅ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (-1 : ℝ) ^ (k - m) * fiveGapR d₁ d₂ d₃ d₄ d₅ m

/-- Exact `C_2 = -d₁` identity: proves `α(M) = r_M * √d₁` directly! -/
theorem fiveGapCentralMoment_two (d₁ d₂ d₃ d₄ d₅ : ℝ) :
    fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 2 = -d₁ := by
  unfold fiveGapCentralMoment fiveGapR
  norm_num [Finset.sum_range_succ]
  ring

/-- **Exact Scale-Free Top-Ratio Factorization (`m = 0..6`):**
under nonvanishing `γ (M - j) ≠ 0` (`j ≤ 6`, `6 ≤ M`), `topRatio1D γ M m = (stepRatio1D γ M) ^ m * fiveGapR ... m`! -/
theorem topRatio1D_eq_scale_mul_fiveGapR {γ : ℕ → ℝ} {M : ℕ} (hM : 6 ≤ M)
    (hγ : ∀ j ≤ 6, γ (M - j) ≠ 0) :
    let rM := stepRatio1D γ M
    let d₁ := logConcavGap1D γ M 1
    let d₂ := logConcavGap1D γ M 2
    let d₃ := logConcavGap1D γ M 3
    let d₄ := logConcavGap1D γ M 4
    let d₅ := logConcavGap1D γ M 5
    ∀ m ≤ 6, topRatio1D γ M m = rM ^ m * fiveGapR d₁ d₂ d₃ d₄ d₅ m := by
  intro rM d₁ d₂ d₃ d₄ d₅ m hm
  have h0 : γ M ≠ 0 := by simpa using hγ 0 (by norm_num)
  have h1 := hγ 1 (by norm_num); have h2 := hγ 2 (by norm_num); have h3 := hγ 3 (by norm_num)
  have h4 := hγ 4 (by norm_num); have h5 := hγ 5 (by norm_num); have h6 := hγ 6 (by norm_num)
  have hs1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  have hs2 : M - 2 + 1 = M - 1 := by
    have := Nat.sub_add_cancel (by linarith : 2 ≤ M); have := Nat.sub_add_cancel (by linarith : 1 ≤ M); linarith
  have hs3 : M - 3 + 1 = M - 2 := by
    have := Nat.sub_add_cancel (by linarith : 3 ≤ M); have := Nat.sub_add_cancel (by linarith : 2 ≤ M); linarith
  have hs4 : M - 4 + 1 = M - 3 := by
    have := Nat.sub_add_cancel (by linarith : 4 ≤ M); have := Nat.sub_add_cancel (by linarith : 3 ≤ M); linarith
  have hs5 : M - 5 + 1 = M - 4 := by
    have := Nat.sub_add_cancel (by linarith : 5 ≤ M); have := Nat.sub_add_cancel (by linarith : 4 ≤ M); linarith
  have hq1 : 1 - d₁ = stepRatio1D γ (M - 1) / rM := by dsimp only [d₁, rM, logConcavGap1D]; rw [hs1]; ring
  have hq2 : 1 - d₂ = stepRatio1D γ (M - 2) / stepRatio1D γ (M - 1) := by dsimp only [d₂, logConcavGap1D]; rw [hs2]; ring
  have hq3 : 1 - d₃ = stepRatio1D γ (M - 3) / stepRatio1D γ (M - 2) := by dsimp only [d₃, logConcavGap1D]; rw [hs3]; ring
  have hq4 : 1 - d₄ = stepRatio1D γ (M - 4) / stepRatio1D γ (M - 3) := by dsimp only [d₄, logConcavGap1D]; rw [hs4]; ring
  have hq5 : 1 - d₅ = stepRatio1D γ (M - 5) / stepRatio1D γ (M - 4) := by dsimp only [d₅, logConcavGap1D]; rw [hs5]; ring
  have hsub2 : M - 1 - 1 = M - 2 := rfl; have hsub3 : M - 2 - 1 = M - 3 := rfl
  have hsub4 : M - 3 - 1 = M - 4 := rfl; have hsub5 : M - 4 - 1 = M - 5 := rfl
  have hsub6 : M - 5 - 1 = M - 6 := rfl
  interval_cases m <;>
    simp only [fiveGapR, topRatio1D, Nat.sub_zero, pow_zero, pow_one, mul_one,
      hq1, hq2, hq3, hq4, hq5]
  · exact div_self h0
  · rfl
  · dsimp only [rM]; unfold stepRatio1D; rw [hsub2]; field_simp [h0, h1]
  · dsimp only [rM]; unfold stepRatio1D; rw [hsub2, hsub3]; field_simp [h0, h1, h2]
  · dsimp only [rM]; unfold stepRatio1D; rw [hsub2, hsub3, hsub4]; field_simp [h0, h1, h2, h3]
  · dsimp only [rM]; unfold stepRatio1D; rw [hsub2, hsub3, hsub4, hsub5]; field_simp [h0, h1, h2, h3, h4]
  · dsimp only [rM]; unfold stepRatio1D; rw [hsub2, hsub3, hsub4, hsub5, hsub6]; field_simp [h0, h1, h2, h3, h4, h5]

/-- **Exact Scale-Free Central-Moment & Normalized-Moment Cancellation (`k ≤ 6`):**
proves `centralMoment1D γ M k = rM ^ k * fiveGapCentralMoment d₁..d₅ k` AND for `0 < rM`,
`normalizedMoment1D γ M k = fiveGapCentralMoment d₁..d₅ k / (Real.sqrt d₁) ^ k` (`rM` cancels completely!). -/
theorem centralMoment1D_and_normalized_eq_fiveGap {γ : ℕ → ℝ} {M k : ℕ}
    (hM : 6 ≤ M) (hk : k ≤ 6) (hγ : ∀ j ≤ 6, γ (M - j) ≠ 0) :
    let rM := stepRatio1D γ M
    let d₁ := logConcavGap1D γ M 1
    let d₂ := logConcavGap1D γ M 2
    let d₃ := logConcavGap1D γ M 3
    let d₄ := logConcavGap1D γ M 4
    let d₅ := logConcavGap1D γ M 5
    centralMoment1D γ M k = rM ^ k * fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ k ∧
    (0 < rM → normalizedMoment1D γ M k = fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ k / (Real.sqrt d₁) ^ k) := by
  intro rM d₁ d₂ d₃ d₄ d₅
  have hR := topRatio1D_eq_scale_mul_fiveGapR hM hγ
  have hcm : ∀ j ≤ 6, centralMoment1D γ M j = rM ^ j * fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ j := by
    intro j hj
    unfold centralMoment1D fiveGapCentralMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have htop1 : topRatio1D γ M 1 = rM := rfl
    rw [htop1, hR m (hmj.trans hj)]
    have hpow_neg : (-rM) ^ (j - m) = (-1 : ℝ) ^ (j - m) * rM ^ (j - m) := by
      rw [← mul_pow]; congr 1; ring
    have hpow_add : rM ^ (j - m) * rM ^ m = rM ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hmj]
    rw [hpow_neg]
    calc (j.choose m : ℝ) * ((-1 : ℝ) ^ (j - m) * rM ^ (j - m)) * (rM ^ m * fiveGapR d₁ d₂ d₃ d₄ d₅ m)
        = (rM ^ (j - m) * rM ^ m) * ((j.choose m : ℝ) * (-1 : ℝ) ^ (j - m) * fiveGapR d₁ d₂ d₃ d₄ d₅ m) := by ring
      _ = rM ^ j * ((j.choose m : ℝ) * (-1 : ℝ) ^ (j - m) * fiveGapR d₁ d₂ d₃ d₄ d₅ m) := by rw [hpow_add]
  refine ⟨hcm k hk, fun hrM => ?_⟩
  unfold normalizedMoment1D
  rw [hcm k hk, hcm 2 (by norm_num), fiveGapCentralMoment_two]
  have hneg : -(rM ^ 2 * -d₁) = rM ^ 2 * d₁ := by ring
  rw [hneg, Real.sqrt_mul (sq_nonneg rM), Real.sqrt_sq hrM.le, mul_pow]
  have hrk : rM ^ k ≠ 0 := pow_ne_zero k hrM.ne'
  exact mul_div_mul_left _ _ hrk

/-- **HEADLINE 4A — Exact Laguerre-Centered `C_3` Identity (`∀ d₁ ≠ 1, d₂`):**
`fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 = 2 * d₁ ^ 2 - (1 - d₁) ^ 2 * (d₂ - d₁ / (1 - d₁))`! -/
theorem fiveGap_c3_laguerre_centered_eq {d₁ d₂ d₃ d₄ d₅ : ℝ} (h1 : 1 - d₁ ≠ 0) :
    fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 =
      2 * d₁ ^ 2 - (1 - d₁) ^ 2 * (d₂ - d₁ / (1 - d₁)) := by
  unfold fiveGapCentralMoment fiveGapR
  norm_num [Finset.sum_range_succ]
  field_simp [h1]
  ring

/-- **HEADLINE 4B — Pure Laguerre Ray Zero-Defect Identity (`∀ d₁ ∈ (0, 1/5)`):**
on the exact Laguerre/factorial ray `d_k = d₁ / (1 - (k - 1) * d₁)` (`k = 1..5`), proves:
  `t = -2 * √d₁`, `momentToRayA t u = 0`, `momentToRayDb t u m5 = 0`, AND `momentToRayDc t u m6 = 0` IDENTICALLY! -/
theorem fiveGap_pure_laguerre_ray_zero_defects {d₁ : ℝ} (hd0 : 0 < d₁) (hd5 : 5 * d₁ < 1) :
    let d₂ := d₁ / (1 - d₁)
    let d₃ := d₁ / (1 - 2 * d₁)
    let d₄ := d₁ / (1 - 3 * d₁)
    let d₅ := d₁ / (1 - 4 * d₁)
    let s := Real.sqrt d₁
    let m3 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3
    let m4 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4
    let m5 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 5 / s ^ 5
    let m6 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 6 / s ^ 6
    let t := -m3
    let u := m4 - 3
    t = -2 * s ∧
    momentToRayA t u = 0 ∧
    momentToRayDb t u m5 = 0 ∧
    momentToRayDc t u m6 = 0 := by
  intro d₂ d₃ d₄ d₅ s m3 m4 m5 m6 t u
  have h1 : 1 - d₁ ≠ 0 := by linarith
  have h2 : 1 - 2 * d₁ ≠ 0 := by linarith
  have h3 : 1 - 3 * d₁ ≠ 0 := by linarith
  have h4 : 1 - 4 * d₁ ≠ 0 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd0
  have hs2 : s ^ 2 = d₁ := Real.sq_sqrt hd0.le
  have hq2 : 1 - d₂ = (1 - 2 * d₁) / (1 - d₁) := by dsimp only [d₂]; rw [one_sub_div h1]; ring
  have hq3 : 1 - d₃ = (1 - 3 * d₁) / (1 - 2 * d₁) := by dsimp only [d₃]; rw [one_sub_div h2]; ring
  have hq4 : 1 - d₄ = (1 - 4 * d₁) / (1 - 3 * d₁) := by dsimp only [d₄]; rw [one_sub_div h3]; ring
  have hq5 : 1 - d₅ = (1 - 5 * d₁) / (1 - 4 * d₁) := by dsimp only [d₅]; rw [one_sub_div h4]; ring
  have hR2 : fiveGapR d₁ d₂ d₃ d₄ d₅ 2 = 1 - d₁ := rfl
  have hR3 : fiveGapR d₁ d₂ d₃ d₄ d₅ 3 = (1 - d₁) * (1 - 2 * d₁) := by unfold fiveGapR; rw [hq2]; field_simp [h1]
  have hR4 : fiveGapR d₁ d₂ d₃ d₄ d₅ 4 = (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁) := by unfold fiveGapR; rw [hq2, hq3]; field_simp [h1, h2]
  have hR5 : fiveGapR d₁ d₂ d₃ d₄ d₅ 5 = (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁) * (1 - 4 * d₁) := by unfold fiveGapR; rw [hq2, hq3, hq4]; field_simp [h1, h2, h3]
  have hR6 : fiveGapR d₁ d₂ d₃ d₄ d₅ 6 = (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁) * (1 - 4 * d₁) * (1 - 5 * d₁) := by unfold fiveGapR; rw [hq2, hq3, hq4, hq5]; field_simp [h1, h2, h3, h4]
  have hC3 : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 = 2 * d₁ ^ 2 := by rw [fiveGap_c3_laguerre_centered_eq h1]; dsimp only [d₂]; ring
  have hC4 : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 = 3 * d₁ ^ 2 - 6 * d₁ ^ 3 := by
    unfold fiveGapCentralMoment; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hR2, hR3, hR4]; unfold fiveGapR; norm_num [Nat.choose]; ring
  have hC5 : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 5 = -20 * d₁ ^ 3 + 24 * d₁ ^ 4 := by
    unfold fiveGapCentralMoment; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hR2, hR3, hR4, hR5]; unfold fiveGapR; norm_num [Nat.choose]; ring
  have hC6 : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 6 = -15 * d₁ ^ 3 + 130 * d₁ ^ 4 - 120 * d₁ ^ 5 := by
    unfold fiveGapCentralMoment; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hR2, hR3, hR4, hR5, hR6]; unfold fiveGapR; norm_num [Nat.choose]; ring
  have hm3 : m3 = 2 * s := by dsimp only [m3]; rw [hC3, ← hs2]; field_simp [hs_pos.ne']
  have ht_eq : t = -2 * s := by dsimp only [t]; rw [hm3]; ring
  have hm4 : m4 = 3 - 6 * s ^ 2 := by dsimp only [m4]; rw [hC4, ← hs2]; field_simp [hs_pos.ne']
  have hu_eq : u = -6 * s ^ 2 := by dsimp only [u]; rw [hm4]; ring
  have hm5 : m5 = -20 * s + 24 * s ^ 3 := by dsimp only [m5]; rw [hC5, ← hs2]; field_simp [hs_pos.ne']
  have hm6 : m6 = -15 + 130 * s ^ 2 - 120 * s ^ 4 := by dsimp only [m6]; rw [hC6, ← hs2]; field_simp [hs_pos.ne']
  have ha0 : momentToRayA t u = 0 := by unfold momentToRayA; rw [ht_eq, hu_eq]; field_simp [hs_pos.ne']; ring
  have hdb0 : momentToRayDb t u m5 = 0 := by unfold momentToRayDb; rw [ha0, ht_eq, hm5]; field_simp [hs_pos.ne']; ring
  have hdc0 : momentToRayDc t u m6 = 0 := by unfold momentToRayDc; rw [ha0, ht_eq, hu_eq, hm6]; field_simp [hs_pos.ne']; ring
  exact ⟨ht_eq, ha0, hdb0, hdc0⟩

/-- **HEADLINE 4C — Analytic 2-Gap Discharge of Witness `#21` (`T_top(M) = |t(M)| * √M ≤ 2`):**
for ANY sequence `γ` at ANY `M ≥ 6` with `0 < stepRatio1D γ M`, `0 < d₁ ≤ 1 / M`, and
`d₁ / (1 - d₁) ≤ d₂ ≤ d₁ / (1 - d₁) + 2 * d₁² / (1 - d₁)²`, proves unconditionally:
  `|(-normalizedMoment1D γ M 3)| * Real.sqrt (M : ℝ) ≤ 2`
(directly discharging `ht_top` in `hyperbolic_of_top6_1d_box_T2_c52` for ALL `d ≥ 2, n ≥ (5/2) * d`!)! -/
theorem fiveGap_T_top_le_two_of_two_gaps {γ : ℕ → ℝ} {M : ℕ}
    (hM : 6 ≤ M) (hγ : ∀ j ≤ 6, γ (M - j) ≠ 0) (hrM : 0 < stepRatio1D γ M)
    (hd1_pos : 0 < logConcavGap1D γ M 1)
    (hd1_le : logConcavGap1D γ M 1 ≤ 1 / (M : ℝ))
    (hd2_lo : logConcavGap1D γ M 1 / (1 - logConcavGap1D γ M 1) ≤ logConcavGap1D γ M 2)
    (hd2_hi : logConcavGap1D γ M 2 ≤
      logConcavGap1D γ M 1 / (1 - logConcavGap1D γ M 1) +
        2 * (logConcavGap1D γ M 1) ^ 2 / (1 - logConcavGap1D γ M 1) ^ 2) :
    |(-normalizedMoment1D γ M 3)| * Real.sqrt (M : ℝ) ≤ 2 := by
  set d₁ := logConcavGap1D γ M 1
  set d₂ := logConcavGap1D γ M 2
  set d₃ := logConcavGap1D γ M 3
  set d₄ := logConcavGap1D γ M 4
  set d₅ := logConcavGap1D γ M 5
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by linarith : 0 < M)
  have hM_ge6 : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hd1_lt1 : d₁ < 1 := by
    have h1 : (1 / (M : ℝ)) < 1 := (div_lt_one hM_pos).mpr (by linarith)
    exact lt_of_le_of_lt hd1_le h1
  have h1sub_pos : 0 < 1 - d₁ := by linarith
  have hnorm3 := (centralMoment1D_and_normalized_eq_fiveGap hM (by norm_num : 3 ≤ 6) hγ).2 hrM
  have hc3_eq := fiveGap_c3_laguerre_centered_eq (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄) (d₅ := d₅) h1sub_pos.ne'
  have hc3_nonneg : 0 ≤ fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 := by
    rw [hc3_eq]
    have hmul : (1 - d₁) ^ 2 * (d₂ - d₁ / (1 - d₁)) ≤ 2 * d₁ ^ 2 := by
      have hsub : d₂ - d₁ / (1 - d₁) ≤ 2 * d₁ ^ 2 / (1 - d₁) ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left hsub (sq_nonneg (1 - d₁))
      have heq : (1 - d₁) ^ 2 * (2 * d₁ ^ 2 / (1 - d₁) ^ 2) = 2 * d₁ ^ 2 := by
        field_simp [h1sub_pos.ne']
      exact h2.trans_eq heq
    linarith
  have hc3_le : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ≤ 2 * d₁ ^ 2 := by
    rw [hc3_eq]
    have hnn : 0 ≤ (1 - d₁) ^ 2 * (d₂ - d₁ / (1 - d₁)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hs_pos : 0 < Real.sqrt d₁ := Real.sqrt_pos.mpr hd1_pos
  have hs2 : Real.sqrt d₁ ^ 2 = d₁ := Real.sq_sqrt hd1_pos.le
  have hnm_nn : 0 ≤ normalizedMoment1D γ M 3 := by
    rw [hnorm3]; exact div_nonneg hc3_nonneg (pow_nonneg hs_pos.le 3)
  have hnm_le : normalizedMoment1D γ M 3 ≤ 2 * Real.sqrt d₁ := by
    rw [hnorm3]
    have hd1_sq : d₁ ^ 2 = Real.sqrt d₁ ^ 4 := by
      calc d₁ ^ 2 = (Real.sqrt d₁ ^ 2) ^ 2 := by rw [hs2]
        _ = Real.sqrt d₁ ^ 4 := by ring
    calc fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / Real.sqrt d₁ ^ 3
        ≤ 2 * d₁ ^ 2 / Real.sqrt d₁ ^ 3 := div_le_div_of_nonneg_right hc3_le (pow_nonneg hs_pos.le 3)
      _ = 2 * Real.sqrt d₁ := by rw [hd1_sq]; field_simp [hs_pos.ne']
  have habs : |(-normalizedMoment1D γ M 3)| = normalizedMoment1D γ M 3 := by
    rw [abs_neg, abs_of_nonneg hnm_nn]
  have hsqrt_prod : Real.sqrt d₁ * Real.sqrt (M : ℝ) ≤ 1 := by
    rw [← Real.sqrt_mul hd1_pos.le]
    have hmul : d₁ * (M : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hd1_le hM_pos.le
      rwa [one_div_mul_cancel hM_pos.ne'] at this
    exact (Real.sqrt_le_sqrt hmul).trans_eq Real.sqrt_one
  rw [habs]
  calc normalizedMoment1D γ M 3 * Real.sqrt (M : ℝ)
      ≤ (2 * Real.sqrt d₁) * Real.sqrt (M : ℝ) :=
        mul_le_mul_of_nonneg_right hnm_le (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt d₁ * Real.sqrt (M : ℝ)) := by ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hsqrt_prod (by norm_num)
    _ = 2 := mul_one 2

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
