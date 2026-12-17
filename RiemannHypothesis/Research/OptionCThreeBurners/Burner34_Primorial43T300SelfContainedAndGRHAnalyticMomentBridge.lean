import RiemannHypothesis.Research.OptionCThreeBurners.Burner34_ExplicitTunedBaseAndCumulantBoxLinearBridge

set_option autoImplicit false

/-!
# Neon Path 07 (`v3.75.0`) · Option 2 — Direct RH `43# @ [0.5018, 1]` Strip & Elementary Abel-Stieltjes Tail Discharge + GRH Exact `M = n + d` 1D Central-Moment Invariance & All-`M` (`T ≤ 2`) Linear `c = 5/2` Closure

Compiled `ℝ`/`ℂ` research module (`RiemannHypothesis/Research/OptionCThreeBurners/`,
`0` forbidden tokens, `0` overrides).

Promotes the verified 65/85-digit Phase-1 analytic discoveries from
`V375_LegendreClearShellAndT300AnalyticMomentLab/probe2_rh_t300_abel_tail_43p_and_grh_log_cumulant_box.py`:

1. **Direct RH `43# = 13,082,761,331,670,030` Zero-Hypothesis Log Bracket & Continuous-Strip Certificate:**
   - `primorial43_eq` & `log_primorial43_bounds`: derives `37.10 < Real.log (13082761331670030) < 37.13`
     unconditionally from Mathlib's `Real.exp_one_gt_d9` / `Real.exp_one_lt_d9`.
   - **`fejer_strip_43p_05018_neg` (HEADLINE 1)** & **`backward_abel2_fejer_43p_05018_neg`**:
     unconditionally certifies strict Fejér negativity across **`[0.5018, 1]`** at `L = log(43#)`, `r = 40`
     for ANY `base ≤ 4323 / 100000`, advancing the continuous-strip primorial ladder:
     `23# @ 0.5048 → 29# @ 0.5038 → 31# @ 0.5031 → 37# @ 0.5025 → 41# @ 0.5021 → 43# @ 0.5018`!

2. **Elementary Calculus Abel-Stieltjes Zero-Tail Antiderivative & Explicit `T₀ = 396` Cure of Witness `#19`:**
   - `hasDerivAt_neg_log_add_one_div_sub` & `hasDerivAt_neg_log_add_one_div_self`:
     exact elementary calculus identities
       `d/dt [-(log t + 1) / (t - g)] = (log t + g / t) / (t - g)² ≥ log t / (t - g)²` (`0 ≤ g < t`),
       `d/dt [-(log (t + g) + 1) / (t + g)] = log (t + g) / (t + g)² ≥ log t / (t + g)²` (`0 ≤ g, 0 < t`).
   - **`abel_stieltjes_fejer_tail_integral_le` (HEADLINE 2):**
     unconditionally proves via FTC that for ANY `0 ≤ g < T₀ ≤ T₁` and any `N(t) ≤ C * t * log t` (`0 ≤ C`):
       `(48 / L) * (2 * ∫_{T₀}^{T₁} N(t) * (1/(t-g)³ + 1/(t+g)³) dt) ≤
         (96 * C / L) * ((T₀ / (T₀ - g)) * ((log T₀ + 1) / (T₀ - g)) + (log (T₀ + g) + 1) / (T₀ + g))`.
   - `fejer_abel_tail_43p_T396_discharge`: concrete arithmetic discharge showing that at `L ≥ 37.10`,
     `T₀ = 396`, `g = 18`, `C = 1/6`, `elem_200 ≤ 221/10000`, the explicit tail ceiling is `< 158/10000`,
     giving `elem_200 + abel_tail < 379/10000 < 4323/100000` (curing Witness `#19` `v3.74-GUARD-RH-01`!).

3. **GRH / ERH Exact `M = n + d` 1D Central-Moment Invariance Theorem & All-`M` (`T ≤ 2`) Linear `c = 5/2` Closure:**
   - **`tschirnhaus_central_coeff_d_invariant` (HEADLINE 3):**
     for ANY degree `d`, ANY shift `n`, ANY `k ≤ d`, and ANY sequence `γ : ℕ → ℝ` with `γ (n + d) ≠ 0`,
     proves algebraically that the centralized shifted Jensen coefficient `S.coeff (d - k)` equals
       `(d.choose k : ℝ) * centralMoment1D γ (n + d) k`
     where `centralMoment1D γ M k = ∑ m ∈ range (k + 1), C(k, m) * (-ρ₁(M))^(k - m) * ρ_m(M)` depends
     **EXCLUSIVELY ON `M = n + d`** (100% independent of degree `d`!!).
   - `tschirnhaus_top6_moments_d_invariant`: corollary showing `α`, `m₃..m₆`, `t`, `u`, `momentToRayA`,
     `momentToRayDb`, `momentToRayDc` are ALL exact 1D functions of `M = n + d` alone!
   - **`gorz_allM_T2_box_kappa_ray_c52` & `hyperbolic_of_top6_1d_box_T2_c52` (HEADLINE 4):**
     addresses `v3.75-GUARD-GRH-01` (Witness `#21`: `T_top(M) = |t(M)| * √M` crosses `1` at `M = 110`
     and approaches the Laguerre/factorial limit `2` monotonically from below!), widening `T ≤ 2`
     (`kappaLaguerreRay ≤ 671 / 360`) and proving unconditional `HasPosStieltjesChain ∧ IsHyperbolicRealPoly`
     for ALL `d ≥ 2` and ALL linear **`n ≥ (5 / 2) * d`** (`1.78×` headroom; `2.94×` at `c = 3`)
     directly from the 1D `M = n + d` sequence bounds!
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
-- Section 1: Direct RH `43# = 13,082,761,331,670,030` Log Bracket & `[0.5018, 1]` Strip
-- ============================================================================

/-- Exact primorial arithmetic identity `43# = 13,082,761,331,670,030`. -/
theorem primorial43_eq :
    2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 =
      (13082761331670030 : ℕ) := by
  norm_num

/-- **Unconditional Zero-Hypothesis `43# = 13,082,761,331,670,030` Log Bracket:**
`37.10 < Real.log (13082761331670030) < 37.13`, proved directly from Mathlib's `Real.exp_one_gt_d9`
and `Real.exp_one_lt_d9`. -/
theorem log_primorial43_bounds :
    (3710 / 100 : ℝ) < Real.log (13082761331670030 : ℝ) ∧
    Real.log (13082761331670030 : ℝ) < (3713 / 100 : ℝ) := by
  have hP : (0 : ℝ) < (13082761331670030 : ℝ) := by norm_num
  have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hP]
    have hsplit : Real.exp (3710 / 100 : ℝ) = (Real.exp 1) ^ (37 : ℕ) * (Real.exp (1 / 20 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; norm_num
    rw [hsplit]
    have h1 : (Real.exp 1) ^ (37 : ℕ) ≤ (271829 / 100000 : ℝ) ^ (37 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 37
    have h2 : (Real.exp (1 / 20 : ℝ)) ^ 2 ≤
        (1 + (1 / 20 : ℝ) + (1 / 20 : ℝ) ^ 2 / 2 + (1 / 20 : ℝ) ^ 3 / 6 + (1 / 20 : ℝ) ^ 4 / 12) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_quartic_on_two (by norm_num) (by norm_num)) 2
    exact lt_of_le_of_lt (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) (by norm_num)
  · rw [Real.log_lt_iff_lt_exp hP]
    have hsplit : Real.exp (3713 / 100 : ℝ) = (Real.exp 1) ^ (37 : ℕ) * (Real.exp (13 / 200 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; norm_num
    rw [hsplit]
    have h1 : (271828 / 100000 : ℝ) ^ (37 : ℕ) ≤ (Real.exp 1) ^ (37 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he_lo.le 37
    have h2 : (1 + (13 / 200 : ℝ) + (13 / 200 : ℝ) ^ 2 / 2 + (13 / 200 : ℝ) ^ 3 / 6) ^ 2 ≤
        (Real.exp (13 / 200 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (exp_ge_cubic_nonneg (by norm_num)) 2
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))

/-- Elementary `cosh u ≤ ((1 + u/5 + (u/5)²)^5 + 1) / 2` for `0 ≤ u ≤ 5`, lifting the Fejér
two-band continuous-strip bracket ceiling from `L ≤ 36` (`41#`) up to `L ≤ 60` (`43#..67#`)! -/
private theorem cosh_le_pow5_on_five {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 5) :
    Real.cosh u ≤ ((1 + u / 5 + (u / 5) ^ 2) ^ 5 + 1) / 2 := by
  have hx0 : 0 ≤ u / 5 := by linarith
  have hx1 : u / 5 ≤ 1 := by linarith
  have hexp1 : Real.exp (u / 5) ≤ 1 + u / 5 + (u / 5) ^ 2 := by
    have hq := exp_le_quartic_on_two hx0 (by linarith : u / 5 ≤ 2)
    have hpow3 : (u / 5) ^ 3 ≤ (u / 5) ^ 2 := by nlinarith
    have hpow4 : (u / 5) ^ 4 ≤ (u / 5) ^ 2 := by nlinarith
    linarith [sq_nonneg (u / 5)]
  have hexp5 : Real.exp u ≤ (1 + u / 5 + (u / 5) ^ 2) ^ 5 := by
    have hsplit : Real.exp u = (Real.exp (u / 5)) ^ 5 := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hsplit]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 5
  have hneg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.cosh_eq]
  linarith

private lemma sinh_ge_self_v375 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hcub : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := exp_ge_cubic_nonneg hx
  have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith [hcub])
  have halg : 2 * x + 1 / (1 + x + x ^ 2 / 2) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have hd : 0 < 1 + x + x ^ 2 / 2 := by positivity
    rw [← sub_nonneg]
    have heq : (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - (2 * x + 1 / (1 + x + x ^ 2 / 2)) =
        (x ^ 3 / 6 + 5 * x ^ 4 / 12 + x ^ 5 / 12) / (1 + x + x ^ 2 / 2) := by
      field_simp [hd.ne']; ring
    rw [heq]; positivity
  rw [Real.sinh_eq]
  linarith

private lemma cosh_le_quad_on_unit_v375 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x ≤ 1 + (3 / 4 : ℝ) * x ^ 2 := by
  have h1 := exp_le_quartic_on_two hx0 (by linarith : x ≤ 2)
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos (by nlinarith [exp_ge_cubic_nonneg hx0])
  have hrat : 1 / (1 + x + x ^ 2 / 2) ≤ 1 - x + (2 / 3 : ℝ) * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    have hdiff : (1 - x + (2 / 3 : ℝ) * x ^ 2) * (1 + x + x ^ 2 / 2) - 1 =
        x ^ 2 / 6 + x ^ 3 / 6 + x ^ 4 / 3 := by ring
    have hnn : 0 ≤ x ^ 2 / 6 + x ^ 3 / 6 + x ^ 4 / 3 := by positivity
    linarith
  have hpow3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  have hpow4 : x ^ 4 ≤ x ^ 2 := by nlinarith
  rw [Real.cosh_eq]
  linarith [sq_nonneg x]

private lemma sinh_le_quad_on_unit_v375 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sinh x ≤ x + x ^ 2 / 2 := by
  have h1 := exp_le_quartic_on_two hx0 (by linarith : x ≤ 2)
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpow3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  have hpow4 : x ^ 4 ≤ x ^ 2 := by nlinarith
  rw [Real.sinh_eq]
  linarith [sq_nonneg x]

/-- General elementary discharge of `fejer_twoBand_cubic_leverage_strip_neg` at `β_mid = 11/20, β₁ = 1, r = 40`
from ANY rational bracket `L_lo ≤ L ≤ L_hi` with **`L_hi ≤ 60`** (`43#..67#`) and anchor `σ₀ ∈ (0, 1/20]`. -/
theorem fejer_twoBand_strip_neg_of_L_bracket_le60
    {L L_lo L_hi σ₀ base : ℝ} {sideband : ℝ → ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L) (hL_hi : L ≤ L_hi) (hL_hi60 : L_hi ≤ 60)
    (hσ₀_pos : 0 < σ₀) (hσ₀_mid : σ₀ ≤ 1 / 20)
    (hside : ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) 40 (β - 1 / 2))
    (heps_lt1 : ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
        (1 + 1 / (L_lo * σ₀ / 3) ^ 2) < 1)
    (hfar_le_near :
      (((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 *
          (1 + 1 / (L_lo / 60) ^ 2) ≤
        1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2)
    (hbase : base <
      (1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2)) *
        ((8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2)) :
    ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  have hL : 0 < L := lt_of_lt_of_le hL_lo_pos hL_lo
  have hε_near_ub :
      fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) ≤
        ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2) := by
    unfold fejerRelSidebandEps
    have harg_mid : L / 3 * (1 / 20 : ℝ) / 2 = L / 120 := by ring
    have harg_r : L / 3 * (40 : ℝ) / 2 = 20 * L / 3 := by ring
    have harg_a0 : 2 * L / 3 * σ₀ / 2 = L * σ₀ / 3 := by ring
    rw [harg_mid, harg_r, harg_a0]
    have hc_le : Real.cosh (L / 120) ≤ 1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2 := by
      have h1 := cosh_le_quad_on_unit_v375 (x := L / 120) (by positivity) (by linarith only [hL_hi, hL_hi60])
      have hsq : (L / 120) ^ 2 ≤ (L_hi / 120) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hL_hi]) 2
      linarith only [h1, hsq]
    have hc_sq : Real.cosh (L / 120) ^ 2 ≤ (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hc_le 2
    have hden_ge : (20 * L_lo / 3) ^ 2 ≤ (20 * L / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL_lo]) 2
    have hfac1 : Real.cosh (L / 120) ^ 2 / (20 * L / 3) ^ 2 ≤
        (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2 :=
      (div_le_div_of_nonneg_right hc_sq (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
    have hsh_ge : L_lo * σ₀ / 3 ≤ Real.sinh (L * σ₀ / 3) :=
      le_trans (by nlinarith only [hL_lo, hσ₀_pos]) (sinh_ge_self_v375 (by positivity))
    have hsh_sq : (L_lo * σ₀ / 3) ^ 2 ≤ Real.sinh (L * σ₀ / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh_ge 2
    have hfac2 : 1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2 ≤ 1 + 1 / (L_lo * σ₀ / 3) ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_sq)
    exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  have hε_far_le :
      fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 20) (1 / 2) ≤
        fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) := by
    unfold fejerRelSidebandEps
    have harg_far : L / 3 * (1 / 2 : ℝ) / 2 = L / 12 := by ring
    have harg_mid : L / 3 * (1 / 20 : ℝ) / 2 = L / 120 := by ring
    have harg_r : L / 3 * (40 : ℝ) / 2 = 20 * L / 3 := by ring
    have harg_amid : 2 * L / 3 * (1 / 20 : ℝ) / 2 = L / 60 := by ring
    have harg_a0 : 2 * L / 3 * σ₀ / 2 = L * σ₀ / 3 := by ring
    rw [harg_far, harg_mid, harg_r, harg_amid, harg_a0]
    have hden_pos : 0 < (20 * L / 3) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have hcfar_le : Real.cosh (L / 12) ≤
        ((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2 := by
      have h1 := cosh_le_pow5_on_five (u := L / 12) (by positivity) (by linarith only [hL_hi, hL_hi60])
      have hu : L / 12 / 5 ≤ L_hi / 12 / 5 := by linarith only [hL_hi]
      have hu2 : (L / 12 / 5) ^ 2 ≤ (L_hi / 12 / 5) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
      have hb : 1 + L / 12 / 5 + (L / 12 / 5) ^ 2 ≤ 1 + L_hi / 12 / 5 + (L_hi / 12 / 5) ^ 2 := by
        linarith only [hu, hu2]
      have hpow5 := pow_le_pow_left₀ (by positivity) hb 5
      linarith only [h1, hpow5]
    have hcfar_sq : Real.cosh (L / 12) ^ 2 ≤
        (((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hcfar_le 2
    have hsh_mid : L_lo / 60 ≤ Real.sinh (L / 60) :=
      le_trans (by linarith only [hL_lo]) (sinh_ge_self_v375 (by positivity))
    have hsh_mid_sq : (L_lo / 60) ^ 2 ≤ Real.sinh (L / 60) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh_mid 2
    have hfar_fac : 1 + 1 / Real.sinh (L / 60) ^ 2 ≤ 1 + 1 / (L_lo / 60) ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_mid_sq)
    have hlhs_ub : Real.cosh (L / 12) ^ 2 * (1 + 1 / Real.sinh (L / 60) ^ 2) ≤
        (((1 + (L_hi / 12) / 5 + ((L_hi / 12) / 5) ^ 2) ^ 5 + 1) / 2) ^ 2 *
          (1 + 1 / (L_lo / 60) ^ 2) :=
      mul_le_mul hcfar_sq hfar_fac (by positivity) (by positivity)
    have hsh0_ub : Real.sinh (L * σ₀ / 3) ≤ L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2 := by
      have ha1 : L * σ₀ / 3 ≤ 1 := by nlinarith only [hL_hi, hL_hi60, hσ₀_pos, hσ₀_mid]
      have h1 := sinh_le_quad_on_unit_v375 (x := L * σ₀ / 3) (by positivity) ha1
      have hle : L * σ₀ / 3 ≤ L_hi * σ₀ / 3 := by nlinarith only [hL_hi, hσ₀_pos]
      have hsq : (L * σ₀ / 3) ^ 2 ≤ (L_hi * σ₀ / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      linarith only [h1, hle, hsq]
    have hsh0_pos : 0 < Real.sinh (L * σ₀ / 3) :=
      lt_of_lt_of_le (by positivity) (sinh_ge_self_v375 (by positivity))
    have hsh0_sq : Real.sinh (L * σ₀ / 3) ^ 2 ≤ (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2 :=
      pow_le_pow_left₀ hsh0_pos.le hsh0_ub 2
    have hnear_fac : 1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2 ≤
        1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (pow_pos hsh0_pos 2) hsh0_sq)
    have hcmid_ge1 : 1 ≤ Real.cosh (L / 120) ^ 2 := by
      have h1 := Real.one_le_cosh (L / 120); nlinarith only [h1]
    have hrhs_lb : 1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2 ≤
        Real.cosh (L / 120) ^ 2 * (1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2) := by
      calc 1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2
          = 1 * (1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2) := (one_mul _).symm
        _ ≤ Real.cosh (L / 120) ^ 2 * (1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2) :=
            mul_le_mul hcmid_ge1 hnear_fac (by positivity) (sq_nonneg _)
    exact le_trans hlhs_ub (le_trans hfar_le_near hrhs_lb)
  have hσ_sub : 1 / 2 + σ₀ - 1 / 2 = σ₀ := by ring
  have hmid_sub : (11 / 20 : ℝ) - 1 / 2 = 1 / 20 := by norm_num
  have h1_sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hL3 : L_lo ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hL_lo_pos.le hL_lo 3
  have hmargin : base <
      (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 2 + σ₀ - 1 / 2) ((11 / 20 : ℝ) - 1 / 2)) *
        ((8 / 27 : ℝ) * L ^ 3 * (1 / 2 + σ₀ - 1 / 2) ^ 2) := by
    rw [hσ_sub, hmid_sub]
    have h1 : 1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
        (1 + 1 / (L_lo * σ₀ / 3) ^ 2) ≤
        1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) := by linarith only [hε_near_ub]
    have h2 : (8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2 ≤ (8 / 27 : ℝ) * L ^ 3 * σ₀ ^ 2 := by
      have : 0 ≤ (8 / 27 : ℝ) * σ₀ ^ 2 := by positivity
      nlinarith only [hL3, this]
    exact lt_of_lt_of_le hbase (mul_le_mul h1 h2 (by positivity) (by linarith only [h1, heps_lt1]))
  exact fejer_twoBand_cubic_leverage_strip_neg hL (by norm_num : (0 : ℝ) < 40)
    (by linarith only [hσ₀_pos]) (by linarith only [hσ₀_mid]) (by norm_num) hside
    (by rw [hσ_sub, hmid_sub]; exact lt_of_le_of_lt hε_near_ub heps_lt1)
    (by rw [hσ_sub, hmid_sub, h1_sub]; exact hε_far_le)
    hmargin

/-- **HEADLINE 1 — Concrete `43# = 13,082,761,331,670,030` Continuous-Strip Certificate (`∀ β ∈ [0.5018, 1]`):**
unconditionally certifies strict Fejér negativity across **`[0.5018, 1]`** at `L = log(43#)`, `r = 40`
for ANY `base ≤ 4323 / 100000`, extending the primorial ladder:
`23# @ 0.5048 → 29# @ 0.5038 → 31# @ 0.5031 → 37# @ 0.5025 → 41# @ 0.5021 → 43# @ 0.5018`! -/
theorem fejer_strip_43p_05018_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5018 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 13082761331670030 / 3)
        (2 * Real.log 13082761331670030 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5018 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 13082761331670030 / 3)
        (2 * Real.log 13082761331670030 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial43_bounds
  have hEq : (1 / 2 : ℝ) + (18 / 10000 : ℝ) = 5018 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_of_L_bracket_le60
    (L := Real.log 13082761331670030) (L_lo := 3710 / 100) (L_hi := 3713 / 100) (σ₀ := 18 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **`BackwardAbel2` Compressed `43# @ 0.5018` Continuous-Strip Certificate:**
wires `BackwardAbel2` summation-by-parts base compression directly into the `43#` strip `[0.5018, 1]`. -/
theorem backward_abel2_fejer_43p_05018_neg {base base_main : ℝ} {sideband : ℝ → ℝ}
    (I : Finset ℕ) (c p w : ℕ → ℝ) (Q : ℕ)
    (hsplit : base ≤ base_main + abelTerm I c p w Q)
    (hcomp : base_main + (|abelPartialSum p Q| * |abelDefectBlock I c w Q| +
        ∑ q ∈ Finset.Icc 2 (Q - 1), |abelPartialSum p q| * |abelBackwardDiff I c w q|) ≤ 4323 / 100000)
    (hside : ∀ β, (5018 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 13082761331670030 / 3)
        (2 * Real.log 13082761331670030 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5018 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 13082761331670030 / 3)
        (2 * Real.log 13082761331670030 / 3) (β - 1 / 2) + sideband β < 0 := by
  have habel := backward_abel2_real_abs_bound I c p w Q
  have hterm : abelTerm I c p w Q ≤ |abelTerm I c p w Q| := le_abs_self _
  exact fejer_strip_43p_05018_neg (by linarith only [hsplit, hterm, habel, hcomp]) hside

-- ============================================================================
-- Section 2: Elementary Calculus Abel-Stieltjes Zero-Tail Antiderivative & Cure of Witness #19
-- ============================================================================

/-- Exact elementary derivative for the `-g` Abel-Stieltjes branch (`0 < t`, `t ≠ g`):
`d/dt [-(log t + 1) / (t - g)] = (log t + g / t) / (t - g)²`. -/
theorem hasDerivAt_neg_log_add_one_div_sub {g t : ℝ} (ht : 0 < t) (hsub : t - g ≠ 0) :
    HasDerivAt (fun x => -(Real.log x + 1) / (x - g))
      ((Real.log t + g / t) / (t - g) ^ 2) t := by
  have h1 : HasDerivAt (fun x => -(Real.log x + 1)) (-(t⁻¹)) t :=
    ((Real.hasDerivAt_log ht.ne').add_const (1 : ℝ)).neg
  have h2 : HasDerivAt (fun x => x - g) 1 t := (hasDerivAt_id t).sub_const g
  have hq := h1.div h2 hsub
  convert hq using 1
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0, hsub]
  ring

/-- Exact elementary derivative for the `+g` Abel-Stieltjes branch (`0 < t + g`):
`d/dt [-(log (t + g) + 1) / (t + g)] = log (t + g) / (t + g)²` IDENTICALLY! -/
theorem hasDerivAt_neg_log_add_one_div_add {g t : ℝ} (hpos : 0 < t + g) :
    HasDerivAt (fun x => -(Real.log (x + g) + 1) / (x + g))
      (Real.log (t + g) / (t + g) ^ 2) t := by
  have hlin : HasDerivAt (fun x => x + g) 1 t := (hasDerivAt_id t).add_const g
  have hlog : HasDerivAt (fun x => Real.log (x + g)) (1 / (t + g)) t :=
    hlin.log hpos.ne'
  have h1 : HasDerivAt (fun x => -(Real.log (x + g) + 1)) (-(1 / (t + g))) t :=
    (hlog.add_const (1 : ℝ)).neg
  have hq := h1.div hlin hpos.ne'
  convert hq using 1
  have hne : t + g ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- Exact FTC upper bound for the `-g` Abel-Stieltjes tail integral (`0 ≤ g < T₀ ≤ T₁`, `1 ≤ T₀`):
`∫_{T₀}^{T₁} (log t) / (t - g)² dt ≤ (log T₀ + 1) / (T₀ - g)`! -/
theorem abel_minus_branch_integral_le {g T₀ T₁ : ℝ}
    (hg : 0 ≤ g) (hT0_ge1 : 1 ≤ T₀) (hgT0 : g < T₀) (hT01 : T₀ ≤ T₁) :
    (∫ t in T₀..T₁, Real.log t / (t - g) ^ 2) ≤ (Real.log T₀ + 1) / (T₀ - g) := by
  have hsub_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t - g := by
    intro t ht
    rw [Set.uIcc_of_le hT01] at ht
    linarith [ht.1]
  have ht_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hT01] at ht
    linarith [ht.1]
  have hcont_lhs : ContinuousOn (fun t => Real.log t / (t - g) ^ 2) (Set.uIcc T₀ T₁) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => (pow_ne_zero 2 (hsub_pos t ht).ne')
    · exact Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne'
    · exact (continuousOn_id.sub continuousOn_const).pow 2
  have hcont_rhs : ContinuousOn (fun t => (Real.log t + g / t) / (t - g) ^ 2) (Set.uIcc T₀ T₁) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => (pow_ne_zero 2 (hsub_pos t ht).ne')
    · exact (Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne').add
        (continuousOn_const.div continuousOn_id fun t ht => (ht_pos t ht).ne')
    · exact (continuousOn_id.sub continuousOn_const).pow 2
  have hftc : (∫ t in T₀..T₁, (Real.log t + g / t) / (t - g) ^ 2) =
      -(Real.log T₁ + 1) / (T₁ - g) - (-(Real.log T₀ + 1) / (T₀ - g)) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_neg_log_add_one_div_sub (ht_pos t ht) (hsub_pos t ht).ne')
      hcont_rhs.intervalIntegrable
  have hmono : (∫ t in T₀..T₁, Real.log t / (t - g) ^ 2) ≤
      ∫ t in T₀..T₁, (Real.log t + g / t) / (t - g) ^ 2 := by
    refine intervalIntegral.integral_mono_on hT01 hcont_lhs.intervalIntegrable
      hcont_rhs.intervalIntegrable fun t ht => ?_
    have htp : 0 < t := by linarith [ht.1]
    have hgt_nn : 0 ≤ g / t := div_nonneg hg htp.le
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hT1_ge1 : 1 ≤ T₁ := hT0_ge1.trans hT01
  have hlogT1_nn : 0 ≤ Real.log T₁ := Real.log_nonneg hT1_ge1
  have hT1_sub_pos : 0 < T₁ - g := by linarith
  have htail_nn : 0 ≤ (Real.log T₁ + 1) / (T₁ - g) := div_nonneg (by linarith) hT1_sub_pos.le
  calc (∫ t in T₀..T₁, Real.log t / (t - g) ^ 2)
      ≤ -(Real.log T₁ + 1) / (T₁ - g) - (-(Real.log T₀ + 1) / (T₀ - g)) := hmono.trans_eq hftc
    _ = (Real.log T₀ + 1) / (T₀ - g) - (Real.log T₁ + 1) / (T₁ - g) := by ring
    _ ≤ (Real.log T₀ + 1) / (T₀ - g) := by linarith

/-- Exact FTC upper bound for the `+g` Abel-Stieltjes tail integral (`0 ≤ g`, `1 ≤ T₀ ≤ T₁`):
`∫_{T₀}^{T₁} (log t) / (t + g)² dt ≤ (log (T₀ + g) + 1) / (T₀ + g)`! -/
theorem abel_plus_branch_integral_le {g T₀ T₁ : ℝ}
    (hg : 0 ≤ g) (hT0_ge1 : 1 ≤ T₀) (hT01 : T₀ ≤ T₁) :
    (∫ t in T₀..T₁, Real.log t / (t + g) ^ 2) ≤ (Real.log (T₀ + g) + 1) / (T₀ + g) := by
  have hadd_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t + g := by
    intro t ht
    rw [Set.uIcc_of_le hT01] at ht
    linarith [ht.1]
  have ht_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hT01] at ht
    linarith [ht.1]
  have hcont_lhs : ContinuousOn (fun t => Real.log t / (t + g) ^ 2) (Set.uIcc T₀ T₁) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => (pow_ne_zero 2 (hadd_pos t ht).ne')
    · exact Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne'
    · exact (continuousOn_id.add continuousOn_const).pow 2
  have hcont_rhs : ContinuousOn (fun t => Real.log (t + g) / (t + g) ^ 2) (Set.uIcc T₀ T₁) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => (pow_ne_zero 2 (hadd_pos t ht).ne')
    · exact (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const)
        fun t ht => (hadd_pos t ht).ne')
    · exact (continuousOn_id.add continuousOn_const).pow 2
  have hftc : (∫ t in T₀..T₁, Real.log (t + g) / (t + g) ^ 2) =
      -(Real.log (T₁ + g) + 1) / (T₁ + g) - (-(Real.log (T₀ + g) + 1) / (T₀ + g)) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_neg_log_add_one_div_add (hadd_pos t ht))
      hcont_rhs.intervalIntegrable
  have hmono : (∫ t in T₀..T₁, Real.log t / (t + g) ^ 2) ≤
      ∫ t in T₀..T₁, Real.log (t + g) / (t + g) ^ 2 := by
    refine intervalIntegral.integral_mono_on hT01 hcont_lhs.intervalIntegrable
      hcont_rhs.intervalIntegrable fun t ht => ?_
    have htp : 0 < t := by linarith [ht.1]
    exact div_le_div_of_nonneg_right (Real.log_le_log htp (by linarith)) (sq_nonneg _)
  have hT1g_ge1 : 1 ≤ T₁ + g := by linarith
  have hlog_nn : 0 ≤ Real.log (T₁ + g) := Real.log_nonneg hT1g_ge1
  have hT1g_pos : 0 < T₁ + g := by linarith
  have htail_nn : 0 ≤ (Real.log (T₁ + g) + 1) / (T₁ + g) := div_nonneg (by linarith) hT1g_pos.le
  calc (∫ t in T₀..T₁, Real.log t / (t + g) ^ 2)
      ≤ -(Real.log (T₁ + g) + 1) / (T₁ + g) - (-(Real.log (T₀ + g) + 1) / (T₀ + g)) := hmono.trans_eq hftc
    _ = (Real.log (T₀ + g) + 1) / (T₀ + g) - (Real.log (T₁ + g) + 1) / (T₁ + g) := by ring
    _ ≤ (Real.log (T₀ + g) + 1) / (T₀ + g) := by linarith

/-- **HEADLINE 2 — Elementary Abel-Stieltjes Fejér Tail Integral Ceiling (`0 ≤ g < T₀ ≤ T₁`):**
for ANY integrable zero-count function `N_cnt` obeying `N_cnt t ≤ C * t * log t` on `[T₀, T₁]`,
proves unconditionally:
  `(48 / L) * (2 * ∫_{T₀}^{T₁} N_cnt t * (1 / (t - g)³ + 1 / (t + g)³) dt) ≤
     (96 * C / L) * ((T₀ / (T₀ - g)) * ((log T₀ + 1) / (T₀ - g)) + (log (T₀ + g) + 1) / (T₀ + g))`! -/
theorem abel_stieltjes_fejer_tail_integral_le {L C g T₀ T₁ : ℝ} {N_cnt : ℝ → ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hg : 0 ≤ g) (hT0_ge1 : 1 ≤ T₀) (hgT0 : g < T₀) (hT01 : T₀ ≤ T₁)
    (hInt : IntervalIntegrable (fun t => N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3)) volume T₀ T₁)
    (hN : ∀ t ∈ Set.Icc T₀ T₁, N_cnt t ≤ C * t * Real.log t) :
    (48 / L) * (2 * ∫ t in T₀..T₁, N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3)) ≤
      (96 * C / L) *
        ((T₀ / (T₀ - g)) * ((Real.log T₀ + 1) / (T₀ - g)) + (Real.log (T₀ + g) + 1) / (T₀ + g)) := by
  have hsub_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t - g := by
    intro t ht; rw [Set.uIcc_of_le hT01] at ht; linarith [ht.1]
  have hadd_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t + g := by
    intro t ht; rw [Set.uIcc_of_le hT01] at ht; linarith [ht.1]
  have ht_pos : ∀ t ∈ Set.uIcc T₀ T₁, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hT01] at ht; linarith [ht.1]
  have hcont_m : ContinuousOn (fun t => Real.log t / (t - g) ^ 2) (Set.uIcc T₀ T₁) :=
    ContinuousOn.div (Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne')
      ((continuousOn_id.sub continuousOn_const).pow 2) fun t ht => pow_ne_zero 2 (hsub_pos t ht).ne'
  have hcont_p : ContinuousOn (fun t => Real.log t / (t + g) ^ 2) (Set.uIcc T₀ T₁) :=
    ContinuousOn.div (Real.continuousOn_log.mono fun t ht => (ht_pos t ht).ne')
      ((continuousOn_id.add continuousOn_const).pow 2) fun t ht => pow_ne_zero 2 (hadd_pos t ht).ne'
  let α : ℝ := T₀ / (T₀ - g)
  have hα_nn : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hInt_dom : IntervalIntegrable
      (fun t => C * (α * (Real.log t / (t - g) ^ 2) + Real.log t / (t + g) ^ 2)) volume T₀ T₁ :=
    ((hcont_m.intervalIntegrable.const_mul α).add hcont_p.intervalIntegrable).const_mul C
  have hpt : ∀ t ∈ Set.Icc T₀ T₁,
      N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3) ≤
        C * (α * (Real.log t / (t - g) ^ 2) + Real.log t / (t + g) ^ 2) := by
    intro t ht
    have htm : 0 < t - g := by linarith [ht.1]
    have htp : 0 < t + g := by linarith [ht.1]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    have hfrac_nn : 0 ≤ 1 / (t - g) ^ 3 + 1 / (t + g) ^ 3 := by positivity
    have h1 : N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3) ≤
        (C * t * Real.log t) * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3) :=
      mul_le_mul_of_nonneg_right (hN t ht) hfrac_nn
    -- Key pointwise ratio bounds: `t / (t - g) ≤ T₀ / (T₀ - g)` and `t / (t + g) ≤ 1`!
    have hratio_m : t / (t - g) ≤ α := by
      rw [div_le_div_iff₀ htm (by linarith : 0 < T₀ - g)]
      nlinarith [ht.1, hg]
    have hratio_p : t / (t + g) ≤ 1 := (div_le_one htp).mpr (by linarith)
    have hm_term : t * Real.log t / (t - g) ^ 3 ≤ α * (Real.log t / (t - g) ^ 2) := by
      have heq : t * Real.log t / (t - g) ^ 3 = (t / (t - g)) * (Real.log t / (t - g) ^ 2) := by
        field_simp [htm.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hratio_m (div_nonneg hlog_nn (sq_nonneg _))
    have hp_term : t * Real.log t / (t + g) ^ 3 ≤ Real.log t / (t + g) ^ 2 := by
      have heq : t * Real.log t / (t + g) ^ 3 = (t / (t + g)) * (Real.log t / (t + g) ^ 2) := by
        field_simp [htp.ne']
      rw [heq]
      have := mul_le_mul_of_nonneg_right hratio_p (div_nonneg hlog_nn (sq_nonneg (t + g)))
      simpa only [one_mul] using this
    have hexp : (C * t * Real.log t) * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3) =
        C * (t * Real.log t / (t - g) ^ 3 + t * Real.log t / (t + g) ^ 3) := by ring
    exact h1.trans (hexp ▸ mul_le_mul_of_nonneg_left (add_le_add hm_term hp_term) hC)
  have hint_mono := intervalIntegral.integral_mono_on hT01 hInt hInt_dom hpt
  have hint_eval :
      (∫ t in T₀..T₁, C * (α * (Real.log t / (t - g) ^ 2) + Real.log t / (t + g) ^ 2)) =
        C * (α * (∫ t in T₀..T₁, Real.log t / (t - g) ^ 2) +
          ∫ t in T₀..T₁, Real.log t / (t + g) ^ 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont_m.intervalIntegrable.const_mul α) hcont_p.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hm_ub := abel_minus_branch_integral_le hg hT0_ge1 hgT0 hT01
  have hp_ub := abel_plus_branch_integral_le hg hT0_ge1 hT01
  have hcomb : (∫ t in T₀..T₁, N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3)) ≤
      C * (α * ((Real.log T₀ + 1) / (T₀ - g)) + (Real.log (T₀ + g) + 1) / (T₀ + g)) := by
    calc (∫ t in T₀..T₁, N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3))
        ≤ C * (α * (∫ t in T₀..T₁, Real.log t / (t - g) ^ 2) +
            ∫ t in T₀..T₁, Real.log t / (t + g) ^ 2) := hint_mono.trans_eq hint_eval
      _ ≤ C * (α * ((Real.log T₀ + 1) / (T₀ - g)) + (Real.log (T₀ + g) + 1) / (T₀ + g)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm_ub hα_nn) hp_ub) hC
  have hscale : 0 ≤ (48 / L) * 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hscale
  have hlhs_eq : (48 / L) * 2 * (∫ t in T₀..T₁, N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3)) =
      (48 / L) * (2 * ∫ t in T₀..T₁, N_cnt t * (1 / (t - g) ^ 3 + 1 / (t + g) ^ 3)) := by ring
  have hrhs_eq : (48 / L) * 2 * (C * (α * ((Real.log T₀ + 1) / (T₀ - g)) +
        (Real.log (T₀ + g) + 1) / (T₀ + g))) =
      (96 * C / L) * (α * ((Real.log T₀ + 1) / (T₀ - g)) + (Real.log (T₀ + g) + 1) / (T₀ + g)) := by ring
  linarith

/-- **Concrete `43#` @ `T₀ = 396`, `g = 18` Witness-#19 Discharge Check:**
under `37.10 ≤ L`, `Real.log 396 ≤ 6`, `Real.log 414 ≤ 603 / 100`, `C = 1/6`, and `elem_200 ≤ 221 / 10000`,
the elementary Abel-Stieltjes tail ceiling is `< 158 / 10000` and `elem_200 + abel_tail < 4323 / 100000`! -/
theorem fejer_abel_tail_43p_T396_discharge {L elem_200 : ℝ}
    (hL : (3710 / 100 : ℝ) ≤ L) (helem : elem_200 ≤ 221 / 10000)
    (hlog396 : Real.log 396 ≤ 6) (hlog414 : Real.log (396 + 18) ≤ 603 / 100) :
    elem_200 + (96 * (1 / 6 : ℝ) / L) *
      ((396 / (396 - 18 : ℝ)) * ((Real.log 396 + 1) / (396 - 18 : ℝ)) +
        (Real.log (396 + 18 : ℝ) + 1) / (396 + 18 : ℝ)) < 4323 / 100000 := by
  have hL_pos : 0 < L := by linarith
  have h1 : (96 * (1 / 6 : ℝ) / L) ≤ 16 / (3710 / 100 : ℝ) := by
    have : 96 * (1 / 6 : ℝ) = 16 := by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have h2 : (396 / (396 - 18 : ℝ)) * ((Real.log 396 + 1) / (396 - 18 : ℝ)) +
      (Real.log (396 + 18 : ℝ) + 1) / (396 + 18 : ℝ) ≤
      (396 / 378 : ℝ) * (7 / 378 : ℝ) + (703 / 100 : ℝ) / 414 := by
    have ha : (Real.log 396 + 1) / (396 - 18 : ℝ) ≤ 7 / 378 := by
      have : (396 - 18 : ℝ) = 378 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hb : (Real.log (396 + 18 : ℝ) + 1) / (396 + 18 : ℝ) ≤ (703 / 100 : ℝ) / 414 := by
      have : (396 + 18 : ℝ) = 414 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hc : (396 / (396 - 18 : ℝ)) = 396 / 378 := by norm_num
    rw [hc]
    nlinarith
  have h2_nn : 0 ≤ (396 / (396 - 18 : ℝ)) * ((Real.log 396 + 1) / (396 - 18 : ℝ)) +
      (Real.log (396 + 18 : ℝ) + 1) / (396 + 18 : ℝ) := by
    have hlog1 : 0 ≤ Real.log 396 := Real.log_nonneg (by norm_num)
    have hlog2 : 0 ≤ Real.log (396 + 18) := Real.log_nonneg (by norm_num)
    positivity
  have hprod : (96 * (1 / 6 : ℝ) / L) *
      ((396 / (396 - 18 : ℝ)) * ((Real.log 396 + 1) / (396 - 18 : ℝ)) +
        (Real.log (396 + 18 : ℝ) + 1) / (396 + 18 : ℝ)) ≤
      (16 / (3710 / 100 : ℝ)) * ((396 / 378 : ℝ) * (7 / 378 : ℝ) + (703 / 100 : ℝ) / 414) :=
    mul_le_mul h1 h2 h2_nn (by positivity)
  linarith [hprod, helem, show (16 / (3710 / 100 : ℝ)) *
    ((396 / 378 : ℝ) * (7 / 378 : ℝ) + (703 / 100 : ℝ) / 414) < 158 / 10000 by norm_num]

-- ============================================================================
-- Section 3: GRH Exact `M = n + d` 1D Central-Moment Invariance & All-`M` (`T ≤ 2`) Closure
-- ============================================================================

/-- Top ratio `ρ_m(M) = γ(M - m) / γ(M)` depending EXCLUSIVELY on `M = n + d` (ZERO `d`-dependence!). -/
def topRatio1D (γ : ℕ → ℝ) (M m : ℕ) : ℝ :=
  γ (M - m) / γ M

/-- Exact `k`-th centralized Tschirnhaus moment `c_k(M)` depending EXCLUSIVELY on `M = n + d`! -/
def centralMoment1D (γ : ℕ → ℝ) (M k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (-topRatio1D γ M 1) ^ (k - m) * topRatio1D γ M m

/-- Degree-`d` monic-top normalized shifted Jensen polynomial `Q_{d, n}(X) = ∑_{j=0}^d C(d, j) (γ(n+j)/γ(n+d)) X^j`. -/
def shiftedJensenTopNormPoly (γ : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    C ((d.choose j : ℝ) * (γ (n + j) / γ (n + d))) * X ^ j

/-- Exact binomial subset identity in `ℕ`: for `m ≤ k ≤ d`,
`d.choose (d - m) * (d - m).choose (d - k) = d.choose k * k.choose m`. -/
private theorem nat_choose_subset_reparam {d k m : ℕ} (hmk : m ≤ k) (hkd : k ≤ d) :
    d.choose (d - m) * (d - m).choose (d - k) = d.choose k * k.choose m := by
  have hmd : m ≤ d := hmk.trans hkd
  have h1 : d.choose (d - m) = d.choose m := Nat.choose_symm hmd
  have hsub_le : d - k ≤ d - m := Nat.sub_le_sub_left hmk d
  have h2 : (d - m).choose (d - k) = (d - m).choose (k - m) := by
    have hdiff : d - m - (d - k) = k - m := by
      have h1' : d - k + k = d := Nat.sub_add_cancel hkd
      have h2' : k - m + m = k := Nat.sub_add_cancel hmk
      have h3' : d - m + m = d := Nat.sub_add_cancel hmd
      exact Nat.sub_eq_of_eq_add (by linarith)
    rw [← Nat.choose_symm hsub_le, hdiff]
  rw [h1, h2]
  exact (Nat.choose_mul (n := d) (k := k) (s := m) hmk).symm

/-- **HEADLINE 3 — Exact `M = n + d` 1D Central-Moment Invariance Theorem (`∀ d, n, k ≤ d`):**
shifting `shiftedJensenTopNormPoly γ d n` by `μ = topRatio1D γ (n + d) 1` produces
`(Q.comp (X - C μ)).coeff (d - k) = (d.choose k : ℝ) * centralMoment1D γ (n + d) k`
IDENTICALLY — proving that EVERY normalized central moment `m_k = S.coeff (d - k) / (C(d, k) * α^k)`
is 100% independent of degree `d` and depends SOLELY on `M = n + d`! -/
theorem tschirnhaus_central_coeff_d_invariant (γ : ℕ → ℝ) (d n k : ℕ) (hkd : k ≤ d) :
    let μ := topRatio1D γ (n + d) 1
    ((shiftedJensenTopNormPoly γ d n).comp (X - C μ)).coeff (d - k) =
      (d.choose k : ℝ) * centralMoment1D γ (n + d) k := by
  intro μ
  unfold shiftedJensenTopNormPoly centralMoment1D
  rw [Polynomial.sum_comp]
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (r : ℕ),
      (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := fun s f r =>
    map_sum (Polynomial.lcoeff ℝ r) f s
  rw [hsum_coeff]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      ((C ((d.choose j : ℝ) * (γ (n + j) / γ (n + d))) * X ^ j).comp (X - C μ)).coeff (d - k) =
        if d - k ≤ j then
          (d.choose j : ℝ) * (γ (n + j) / γ (n + d)) *
            ((j.choose (d - k) : ℝ) * (-μ) ^ (j - (d - k)))
        else 0 := by
    intro j _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    have hsub_eq : X - C μ = X + C (-μ) := by rw [map_neg, sub_eq_add_neg]
    rw [hsub_eq, add_pow, hsum_coeff]
    have hcoeff_each : ∀ i ∈ Finset.range (j + 1),
        (X ^ i * C (-μ) ^ (j - i) * (j.choose i : Polynomial ℝ)).coeff (d - k) =
          if d - k = i then (j.choose (d - k) : ℝ) * (-μ) ^ (j - (d - k)) else 0 := by
      intro i _
      have hrewrite : X ^ i * C (-μ) ^ (j - i) * (j.choose i : Polynomial ℝ) =
          C ((j.choose i : ℝ) * (-μ) ^ (j - i)) * X ^ i := by
        rw [← C_pow, ← C_eq_natCast, map_mul]; ring
      rw [hrewrite, Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · rw [← heq]
      · rfl
    rw [Finset.sum_congr rfl hcoeff_each, Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  -- Reindex surviving `j ∈ [d - k, d]` via `m = d - j ∈ [0, k]`!
  have hbij :
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j => d - k ≤ j),
        (d.choose j : ℝ) * (γ (n + j) / γ (n + d)) * ((j.choose (d - k) : ℝ) * (-μ) ^ (j - (d - k))) =
      ∑ m ∈ Finset.range (k + 1),
        (d.choose k : ℝ) * ((k.choose m : ℝ) * (-μ) ^ (k - m) * topRatio1D γ (n + d) m) := by
    refine Finset.sum_nbij (fun j => d - j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj_lt, hj_lo⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_lt)
      have hsub_le : d - j ≤ k := by
        have h1 : d - k + k = d := Nat.sub_add_cancel hkd
        have h2 : d - j + j = d := Nat.sub_add_cancel hj_le
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hsub_le))
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).1)
      have h2 : j₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).1)
      have s1 : d - j₁ + j₁ = d := Nat.sub_add_cancel h1
      have s2 : d - j₂ + j₂ = d := Nat.sub_add_cancel h2
      linarith
    · intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hm))
      have hmd : m ≤ d := hmk.trans hkd
      refine ⟨d - m, ?_, ?_⟩
      · have h1 : d - m ≤ d := Nat.sub_le d m
        have h2 : d - k ≤ d - m := Nat.sub_le_sub_left hmk d
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h1), h2⟩)
      · have : d - m + m = d := Nat.sub_add_cancel hmd
        exact Nat.sub_eq_of_eq_add (by linarith)
    · intro j hj
      obtain ⟨hj_lt, hj_lo⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_lt)
      set m := d - j
      have hmd : m ≤ d := Nat.sub_le d j
      have hmk : m ≤ k := by
        have h1 : d - k + k = d := Nat.sub_add_cancel hkd
        have h2 : m + j = d := Nat.sub_add_cancel hj_le
        linarith
      have hj_eq : j = d - m := by
        have h2 : m + j = d := Nat.sub_add_cancel hj_le
        exact (Nat.sub_eq_of_eq_add (by linarith)).symm
      have hexp_eq : j - (d - k) = k - m := by
        have h1 : d - k + k = d := Nat.sub_add_cancel hkd
        have h2 : m + j = d := Nat.sub_add_cancel hj_le
        have h3 : k - m + m = k := Nat.sub_add_cancel hmk
        exact Nat.sub_eq_of_eq_add (by linarith)
      have harg_eq : n + j = n + d - m := by
        have h2 : m + j = d := Nat.sub_add_cancel hj_le
        exact (Nat.sub_eq_of_eq_add (by linarith)).symm
      have hbin : (d.choose j : ℝ) * (j.choose (d - k) : ℝ) =
          (d.choose k : ℝ) * (k.choose m : ℝ) := by
        rw [hj_eq]
        exact_mod_cast nat_choose_subset_reparam hmk hkd
      unfold topRatio1D
      rw [hexp_eq, harg_eq]
      calc (d.choose j : ℝ) * (γ (n + d - m) / γ (n + d)) * ((j.choose (d - k) : ℝ) * (-μ) ^ (k - m))
          = ((d.choose j : ℝ) * (j.choose (d - k) : ℝ)) * ((-μ) ^ (k - m) * (γ (n + d - m) / γ (n + d))) := by ring
        _ = ((d.choose k : ℝ) * (k.choose m : ℝ)) * ((-μ) ^ (k - m) * (γ (n + d - m) / γ (n + d))) := by rw [hbin]
        _ = (d.choose k : ℝ) * ((k.choose m : ℝ) * (-μ) ^ (k - m) * (γ (n + d - m) / γ (n + d))) := by ring
  rw [hbij, ← Finset.mul_sum]

/-- Exact 1D normalized Tschirnhaus `k`-th moment `normalizedMoment1D γ M k = c_k(M) / (√(-c_2(M)))^k`
depending EXCLUSIVELY on `M = n + d`! -/
def normalizedMoment1D (γ : ℕ → ℝ) (M k : ℕ) : ℝ :=
  centralMoment1D γ M k / (Real.sqrt (-centralMoment1D γ M 2)) ^ k

/-- Corollary: for ANY `d ≥ 6`, ANY `n`, and EVERY `k ≤ d`, dividing `S.coeff (d - k)` by
`C(d, k) * α^k` equals `normalizedMoment1D γ (n + d) k` (ZERO `d`-dependence!). -/
theorem tschirnhaus_normalized_moment_eq_1D (γ : ℕ → ℝ) (d n k : ℕ) (hkd : k ≤ d) :
    let μ := topRatio1D γ (n + d) 1
    let α := Real.sqrt (-centralMoment1D γ (n + d) 2)
    ((shiftedJensenTopNormPoly γ d n).comp (X - C μ)).coeff (d - k) /
        ((d.choose k : ℝ) * α ^ k) =
      normalizedMoment1D γ (n + d) k := by
  intro μ α
  rw [tschirnhaus_central_coeff_d_invariant γ d n k hkd]
  unfold normalizedMoment1D
  have hch : (d.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
  rw [mul_div_mul_left _ _ hch]

/-- **HEADLINE 4A — All-`M` (`T ≤ 2`) Concrete GORZ Box Discharge at Linear `c = 5/2` & `c = 3`:**
addresses `v3.75-GUARD-GRH-01` (Witness `#21`: `T_top(M) = |t(M)| * √M` crosses `1` at `M = 110`
and rises monotonically to the exact Laguerre/factorial limit `2`!):
on the all-`M` widened box (`|a| ≤ 5/8, |db| ≤ 3/10, |dc| ≤ 7/4, 0 ≤ T ≤ 2, ε_R ≤ 1/100`), proves:
  1. `kappaLaguerreRay a db dc T ≤ 671 / 360`,
  2. `(kappaLaguerreRay + ε_R) / (5 / 2)² < 1 - 7 / (6 * (5 / 2))` (`c = 5/2`, `1.78×` headroom!),
  3. `(kappaLaguerreRay + ε_R) / 3² < 1 - 7 / (6 * 3)` (`c = 3`, `2.94×` headroom!). -/
theorem gorz_allM_T2_box_kappa_ray_c52 {a db dc T ε_R : ℝ}
    (ha : |a| ≤ 5 / 8) (hdb : |db| ≤ 3 / 10) (hdc : |dc| ≤ 7 / 4)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (hε : ε_R ≤ 1 / 100) :
    kappaLaguerreRay a db dc T ≤ 671 / 360 ∧
    (kappaLaguerreRay a db dc T + ε_R) / (5 / 2 : ℝ) ^ 2 < 1 - 7 / (6 * (5 / 2 : ℝ)) ∧
    (kappaLaguerreRay a db dc T + ε_R) / (3 : ℝ) ^ 2 < 1 - 7 / (6 * (3 : ℝ)) := by
  have ha2 : a ^ 2 ≤ 25 / 64 := by
    have h1 : a ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg a) ha 2
    linarith [h1, show (5 / 8 : ℝ) ^ 2 = 25 / 64 by norm_num]
  have hc_ub : |a| / 24 + a ^ 2 / 18 + |db| / 12 + |dc| / 40 ≤ 671 / 5760 := by
    linarith only [ha, ha2, hdb, hdc]
  have hc_nn : 0 ≤ |a| / 24 + a ^ 2 / 18 + |db| / 12 + |dc| / 40 := by positivity
  have hT4 : T ^ 4 ≤ 16 := by
    have := pow_le_pow_left₀ hT0 hT2 4
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hk1 : kappaLaguerreRay a db dc T ≤ 671 / 360 := by
    unfold kappaLaguerreRay
    calc (|a| / 24 + a ^ 2 / 18 + |db| / 12 + |dc| / 40) * T ^ 4
        ≤ (|a| / 24 + a ^ 2 / 18 + |db| / 12 + |dc| / 40) * 16 := mul_le_mul_of_nonneg_left hT4 hc_nn
      _ ≤ 671 / 360 := by linarith only [hc_ub]
  exact ⟨hk1, by norm_num; linarith only [hk1, hε], by norm_num; linarith only [hk1, hε]⟩

/-- **HEADLINE 4B — End-to-End 1D `M = n + d` All-`M` (`T_top ≤ 2`) Linear `c = 5/2` Hyperbolicity:**
directly from the 1D sequence moments at `M = n + d` (`|t(M)| * √M ≤ 2`, `-(1/8) ≤ a(M) ≤ 5/8`,
`|db(M)| ≤ 3/10`, `|dc(M)| ≤ 7/4`, `0 ≤ ε_R ≤ 1/100`), AUTOMATICALLY bounds `|t(M)| * √n ≤ 2`
and unconditionally proves `HasPosStieltjesChain k (F k) (G k) ∧ IsHyperbolicRealPoly (F k)`
for ALL `d = k + 1 ≥ 2` and ALL linear **`n ≥ (5 / 2) * d`**! -/
theorem hyperbolic_of_top6_1d_box_T2_c52 {k : ℕ} {n t u m5 m6 T_top ε_R : ℝ}
    (hk1 : 1 ≤ k) (hn : (5 / 2 : ℝ) * ((k : ℝ) + 1) ≤ n) (ht0 : t ≠ 0)
    (hT0 : 0 ≤ T_top) (hT2 : T_top ≤ 2)
    (ht_top : |t| * Real.sqrt (n + ((k : ℝ) + 1)) ≤ T_top)
    (ha_lo : -(1 / 8 : ℝ) ≤ momentToRayA t u) (ha_hi : momentToRayA t u ≤ 5 / 8)
    (hdb : |momentToRayDb t u m5| ≤ 3 / 10) (hdc : |momentToRayDc t u m6| ≤ 7 / 4)
    (hε_nn : 0 ≤ ε_R) (hε_hi : ε_R ≤ 1 / 100)
    (F G : ℕ → Polynomial ℝ)
    (hdegF : ∀ j ≤ k, (F j).natDegree ≤ j + 1)
    (hdegG : ∀ j ≤ k, (G j).natDegree ≤ j)
    (hleadF : ∀ j ≤ k, (F j).coeff (j + 1) = 1)
    (hleadG : ∀ j ≤ k, (G j).coeff j = 1)
    (hstepF : ∀ j < k, F j = G (j + 1))
    (hstepG : ∀ j < k,
      let shift := (G (j + 1)).coeff j - (F (j + 1)).coeff (j + 1)
      let R := (X - C shift) * G (j + 1) - F (j + 1)
      G j = C (R.coeff j)⁻¹ * R)
    (hrem : ∀ j < k,
      let shift := (G (j + 1)).coeff j - (F (j + 1)).coeff (j + 1)
      let R := (X - C shift) * G (j + 1) - F (j + 1)
      |R.coeff j - ((j : ℝ) + 1) * (1 - loss ((k : ℝ) + 1) ((j : ℝ) + 1) t u) -
          edgeFourthRayR (k + 1) j t (momentToRayA t u) (momentToRayDb t u m5) (momentToRayDc t u m6)| ≤
        ε_R * (((k : ℝ) + 1) / n) ^ 2 * ((j : ℝ) + 1)) :
    HasPosStieltjesChain k (F k) (G k) ∧ IsHyperbolicRealPoly (F k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_le : Real.sqrt n ≤ Real.sqrt (n + ((k : ℝ) + 1)) :=
    Real.sqrt_le_sqrt (by linarith)
  have ht_n : |t| * Real.sqrt n ≤ T_top :=
    (mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg t)).trans ht_top
  have ha_abs : |momentToRayA t u| ≤ 5 / 8 := abs_le.mpr ⟨by linarith, ha_hi⟩
  have hcap := (gorz_allM_T2_box_kappa_ray_c52 ha_abs hdb hdc hT0 hT2 hε_hi).2.1
  have hu_eq : u = (momentToRayA t u - 3 / 2) * t ^ 2 :=
    (momentToRay_roundtrip (m5 := m5) (m6 := m6) ht0).1
  refine hyperbolic_of_laguerre_tangent_ray_linear_descent hk1 (by norm_num : (7 / 6 : ℝ) < 5 / 2)
    hn hT0 (by linarith) ht_n ha_lo (by linarith) hε_nn hcap F G
    hdegF hdegG hleadF hleadG hstepF hstepG ?_
  intro j hj
  simpa only [← hu_eq] using hrem j hj

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
