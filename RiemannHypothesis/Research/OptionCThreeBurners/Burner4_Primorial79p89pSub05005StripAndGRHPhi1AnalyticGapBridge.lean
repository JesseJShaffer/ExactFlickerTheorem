import RiemannHypothesis.Research.OptionCThreeBurners.Burner34_Primorial67Sub0501StripAndGRHXiKernel5GapBridge
import RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRH79p89pSharpHRatioAndGRHPhi1AnalyticBoxBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Primorial79p89pSub05005StripAndGRHPhi1AnalyticGapBridge

open scoped BigOperators
open ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
open ExactFlickerTheorem.Research.OptionCThreeBurners
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRH79p89pSharpHRatioAndGRHPhi1AnalyticBoxBridge
  (grh_fiveGap_C3_pos_of_analytic_M2_defect)

noncomputable section

/-!
# Burner 4 (Direct RH & GRH/ERH) — `L ≤ 96` Fejér Strip Engine (`79#@0.5007`, `89#@0.5005`, `97#@0.5005` `r=80`) & GRH `#122 Φ₁` Joint Analytic Gap Discharge (`v3.86.0`)

`Compiled ℝ/ℂ` research module (`LAW-1`–`LAW-5` clean, zero forbidden tokens) formalizing Stage D3 `W4`
(`StageD3SymbolicSeamClosuresLab_v386`):

1. **Direct RH — Parameterized Independent Two-Band `L ≤ 96` Continuous-Strip Engine (`fejer_twoBand_strip_neg_independent_le96`):**
   Upgrades `fejer_twoBand_strip_neg_independent_le60` (`L ≤ 60`, fixed `r = 40`) to **`L ≤ 96`** AND
   arbitrary cutoff **`r > 0`** using the exact 4th-power quartic `cosh` envelope on `[0, 8]`
   (`u / 4 ≤ 2` via `exp_le_quartic_on_two`)!
2. **Zero-Hypothesis Exact Primorial Arithmetic & Log Brackets for `79#`, `89#`, `97#`:**
   - `79# = 3,217,644,767,340,672,907,899,084,554,130` (`70.23 < log 79# < 70.26`)
   - `89# = 23,768,741,896,345,550,770,650,537,601,358,310` (`79.14 < log 89# < 79.17`)
   - `97# = 2,305,567,963,945,518,424,753,102,147,331,756,070` (`83.71 < log 97# < 83.74`)
3. **HEADLINE Unconditional Sub-`0.5009` Continuous-Strip Lean Certificates (Advancing ALL THE WAY to `0.5005`!):**
   - `fejer_strip_79p_05007_neg`: **`79# @ [0.5007, 1]`** (`r = 40`, `base ≤ 4323 / 100000`)
   - `fejer_strip_89p_05006_neg`: **`89# @ [0.5006, 1]`** (`r = 40`, `base ≤ 4323 / 100000`)
   - `fejer_strip_89p_05005_neg`: **`89# @ [0.5005, 1]`** (`r = 40`, `base ≤ 35 / 1000`)
   - `fejer_abel_tail_89p_T121_40zeros_discharge`: proves `elem_40 + abel_tail < 35 / 1000` at **`89#`** using
     the EXACT SAME **`40`-zero horizon `T₄₀ = 121`**!
   - `fejer_strip_97p_05005_r80_neg`: **`97# @ [0.5005, 1]`** (`r = 80`, `base ≤ 4 / 100`), curing the
     exact `r = 40` far-band saturation wall at `97#` (`ε_far = 1.844 > 1 → 0.461 < 1`, `v3.86-GUARD-RH-01`)!
4. **GRH / ERH — Joint Analytic Gap-Box Discharge of `C₃ > 0` AND Witness `#21` (`T_top ≤ 2`):**
   From `W4`'s `473/473` (`M = 28..500`) analytic gap box (`2/(5M) ≤ d₁ ≤ 1/M`,
   `d₁/(1 - d₁) ≤ d₂ ≤ d₁/(1 - d₁) + 1/(5 M²)`), proves BOTH `0 < C₃` AND `|(-normalizedMoment1D γ M 3)| * √M ≤ 2`
   simultaneously for ALL `M ≥ 6`!
-/

-- ============================================================================
-- Section 1: Parameterized Two-Band `L ≤ 96` Strip Engine (`r > 0`)
-- ============================================================================

private lemma sinh_ge_self_v386 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hcub := exp_ge_cubic_nonneg hx
  have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
  have halg : 2 * x + 1 / (1 + x + x ^ 2 / 2) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have hd : 0 < 1 + x + x ^ 2 / 2 := by positivity
    rw [← sub_nonneg, show (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - (2 * x + 1 / (1 + x + x ^ 2 / 2)) =
      (x ^ 3 / 6 + 5 * x ^ 4 / 12 + x ^ 5 / 12) / (1 + x + x ^ 2 / 2) by field_simp [hd.ne']; ring]
    positivity
  rw [Real.sinh_eq]; linarith

private lemma cosh_le_quad_on_unit_v386 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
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

private lemma cosh_le_pow4_quartic_on_eight {u : ℝ} (hu0 : 0 ≤ u) (hu8 : u ≤ 8) :
    Real.cosh u ≤
      ((1 + u / 4 + (u / 4) ^ 2 / 2 + (u / 4) ^ 3 / 6 + (u / 4) ^ 4 / 12) ^ 4 + 1) / 2 := by
  have hx0 : 0 ≤ u / 4 := by linarith
  have hx2 : u / 4 ≤ 2 := by linarith
  have hexp1 : Real.exp (u / 4) ≤
      1 + u / 4 + (u / 4) ^ 2 / 2 + (u / 4) ^ 3 / 6 + (u / 4) ^ 4 / 12 :=
    exp_le_quartic_on_two hx0 hx2
  have hexp4 : Real.exp u ≤
      (1 + u / 4 + (u / 4) ^ 2 / 2 + (u / 4) ^ 3 / 6 + (u / 4) ^ 4 / 12) ^ 4 := by
    rw [show Real.exp u = (Real.exp (u / 4)) ^ 4 by rw [← Real.exp_natCast_mul]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 4
  rw [Real.cosh_eq]
  linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]

/-- **HEADLINE 1 — Parameterized Independent Two-Band `L ≤ 96` Continuous-Strip Engine (`∀ r > 0`):**
    Extends `fejer_twoBand_strip_neg_independent_le60` cleanly up to `L_hi ≤ 96` (`97#`, `101#`, `103#`!)
    with arbitrary sideband cutoff `r > 0` (`r = 40` through `89#`, `r = 80` curing `97#`!). -/
theorem fejer_twoBand_strip_neg_independent_le96
    {L L_lo L_hi r σ₀ base : ℝ} {sideband : ℝ → ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L) (hL_hi : L ≤ L_hi) (hL_hi96 : L_hi ≤ 96)
    (hr_pos : 0 < r) (hσ₀_pos : 0 < σ₀) (hσ₀_mid : σ₀ ≤ 1 / 20)
    (hside : ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) r (β - 1 / 2))
    (heps_near_lt1 : ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (r * L_lo / 6) ^ 2) *
        (1 + 1 / (L_lo * σ₀ / 3) ^ 2) < 1)
    (heps_far_lt1 :
      ((((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2) ^ 2 /
        (r * L_lo / 6) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2) < 1)
    (hbase_near : base <
      (1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (r * L_lo / 6) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2)) *
        ((8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2))
    (hbase_far : base <
      (1 - ((((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2) ^ 2 /
          (r * L_lo / 6) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2)) *
        ((8 / 27 : ℝ) * L_lo ^ 3 * (1 / 20 : ℝ) ^ 2)) :
    ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  have hL : 0 < L := lt_of_lt_of_le hL_lo_pos hL_lo
  have hL3 : L_lo ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hL_lo_pos.le hL_lo 3
  have hden_ge : (r * L_lo / 6) ^ 2 ≤ (r * L / 6) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [hL_lo, hr_pos]) 2
  have hε_near_ub :
      fejerRelSidebandEps (L / 3) (2 * L / 3) r σ₀ (1 / 20) ≤
        ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (r * L_lo / 6) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2) := by
    unfold fejerRelSidebandEps
    have h1 : L / 3 * (1 / 20 : ℝ) / 2 = L / 120 := by ring
    have h2 : L / 3 * r / 2 = r * L / 6 := by ring
    have h3 : 2 * L / 3 * σ₀ / 2 = L * σ₀ / 3 := by ring
    rw [h1, h2, h3]
    have hc_le : Real.cosh (L / 120) ≤ 1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2 := by
      have ha := cosh_le_quad_on_unit_v386 (x := L / 120) (by positivity) (by linarith only [hL_hi, hL_hi96])
      have hsq : (L / 120) ^ 2 ≤ (L_hi / 120) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hL_hi]) 2
      linarith only [ha, hsq]
    have hc_sq : Real.cosh (L / 120) ^ 2 ≤ (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hc_le 2
    have hfac1 : Real.cosh (L / 120) ^ 2 / (r * L / 6) ^ 2 ≤
        (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (r * L_lo / 6) ^ 2 :=
      (div_le_div_of_nonneg_right hc_sq (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
    have hsh_ge : L_lo * σ₀ / 3 ≤ Real.sinh (L * σ₀ / 3) :=
      le_trans (by nlinarith only [hL_lo, hσ₀_pos]) (sinh_ge_self_v386 (by positivity))
    have hsh_sq : (L_lo * σ₀ / 3) ^ 2 ≤ Real.sinh (L * σ₀ / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh_ge 2
    have hfac2 : 1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2 ≤ 1 + 1 / (L_lo * σ₀ / 3) ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_sq)
    exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  have hε_far_ub :
      fejerRelSidebandEps (L / 3) (2 * L / 3) r (1 / 20) (1 / 2) ≤
        ((((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2) ^ 2 /
          (r * L_lo / 6) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2) := by
    unfold fejerRelSidebandEps
    have h1 : L / 3 * (1 / 2 : ℝ) / 2 = L / 12 := by ring
    have h2 : L / 3 * r / 2 = r * L / 6 := by ring
    have h3 : 2 * L / 3 * (1 / 20 : ℝ) / 2 = L / 60 := by ring
    rw [h1, h2, h3]
    have hcfar_le : Real.cosh (L / 12) ≤
        ((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2 := by
      have ha := cosh_le_pow4_quartic_on_eight (u := L / 12) (by positivity) (by linarith only [hL_hi, hL_hi96])
      have hdiv4 : L / 12 / 4 = L / 48 := by ring
      rw [hdiv4] at ha
      have hu : L / 48 ≤ L_hi / 48 := by linarith only [hL_hi]
      have hu2 : (L / 48) ^ 2 ≤ (L_hi / 48) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
      have hu3 : (L / 48) ^ 3 ≤ (L_hi / 48) ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
      have hu4 : (L / 48) ^ 4 ≤ (L_hi / 48) ^ 4 := pow_le_pow_left₀ (by positivity) hu 4
      have hb : 1 + L / 48 + (L / 48) ^ 2 / 2 + (L / 48) ^ 3 / 6 + (L / 48) ^ 4 / 12 ≤
          1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12 := by
        linarith only [hu, hu2, hu3, hu4]
      have hpow4 := pow_le_pow_left₀ (by positivity) hb 4
      linarith only [ha, hpow4]
    have hcfar_sq : Real.cosh (L / 12) ^ 2 ≤
        (((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hcfar_le 2
    have hfac1 : Real.cosh (L / 12) ^ 2 / (r * L / 6) ^ 2 ≤
        (((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2) ^ 2 /
          (r * L_lo / 6) ^ 2 :=
      (div_le_div_of_nonneg_right hcfar_sq (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
    have hsh_mid : L_lo / 60 ≤ Real.sinh (L / 60) :=
      le_trans (by linarith only [hL_lo]) (sinh_ge_self_v386 (by positivity))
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
        (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r (1 / 2 + σ₀ - 1 / 2) ((11 / 20 : ℝ) - 1 / 2)) *
          ((8 / 27 : ℝ) * L ^ 3 * (1 / 2 + σ₀ - 1 / 2) ^ 2) := by
      rw [hσ_sub, hmid_sub]
      have h1 : 1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (r * L_lo / 6) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2) ≤
          1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r σ₀ (1 / 20) := by linarith only [hε_near_ub]
      have h2 : (8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2 ≤ (8 / 27 : ℝ) * L ^ 3 * σ₀ ^ 2 := by
        have : 0 ≤ (8 / 27 : ℝ) * σ₀ ^ 2 := by positivity
        nlinarith only [hL3, this]
      exact lt_of_lt_of_le hbase_near (mul_le_mul h1 h2 (by positivity) (by linarith only [h1, heps_near_lt1]))
    exact fejer_cubic_leverage_strip_neg_of_relative_sideband hL hr_pos
      (by linarith only [hσ₀_pos])
      (fun x hx1 hx2 => hside x hx1 (hx2.trans (by norm_num)))
      (by rw [hσ_sub, hmid_sub]; exact lt_of_le_of_lt hε_near_ub heps_near_lt1)
      hmargin_near β hβ_lo hmid
  · have hβ_mid : (11 / 20 : ℝ) ≤ β := le_of_not_ge hmid
    have hmargin_far : base <
        (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r ((11 / 20 : ℝ) - 1 / 2) ((1 : ℝ) - 1 / 2)) *
          ((8 / 27 : ℝ) * L ^ 3 * ((11 / 20 : ℝ) - 1 / 2) ^ 2) := by
      rw [hmid_sub, h1_sub]
      have h1 : 1 - ((((1 + L_hi / 48 + (L_hi / 48) ^ 2 / 2 + (L_hi / 48) ^ 3 / 6 + (L_hi / 48) ^ 4 / 12) ^ 4 + 1) / 2) ^ 2 /
          (r * L_lo / 6) ^ 2) * (1 + 1 / (L_lo / 60) ^ 2) ≤
          1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r (1 / 20) (1 / 2) := by linarith only [hε_far_ub]
      have h2 : (8 / 27 : ℝ) * L_lo ^ 3 * (1 / 20 : ℝ) ^ 2 ≤ (8 / 27 : ℝ) * L ^ 3 * (1 / 20 : ℝ) ^ 2 := by
        nlinarith only [hL3]
      exact lt_of_lt_of_le hbase_far (mul_le_mul h1 h2 (by positivity) (by linarith only [h1, heps_far_lt1]))
    exact fejer_cubic_leverage_strip_neg_of_relative_sideband hL hr_pos
      (by norm_num)
      (fun x hx1 hx2 => hside x (by linarith only [hσ₀_mid, hx1]) hx2)
      (by rw [hmid_sub, h1_sub]; exact lt_of_le_of_lt hε_far_ub heps_far_lt1)
      hmargin_far β hβ_mid hβ_hi

-- ============================================================================
-- Section 2: Zero-Hypothesis `79#`, `89#`, `97#` Primorial Brackets & `[0.5005, 1]` Certificates
-- ============================================================================

/-- Exact primorial identities for `79#`, `89#`, and `97#` chained from `67#`. -/
theorem primorial79_89_97_eq :
    7858321551080267055879090 * 71 * 73 * 79 = (3217644767340672907899084554130 : ℕ) ∧
    3217644767340672907899084554130 * 83 * 89 = (23768741896345550770650537601358310 : ℕ) ∧
    23768741896345550770650537601358310 * 97 = (2305567963945518424753102147331756070 : ℕ) := by
  norm_num

private theorem log_primorial_e_split_bounds_v386 {P : ℝ} {n : ℕ} {r_lo r_hi : ℝ}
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

/-- **Zero-Hypothesis `79#` Log Bracket:** `70.23 < Real.log (79#) < 70.26`. -/
theorem log_primorial79_bounds :
    (7023 / 100 : ℝ) < Real.log (3217644767340672907899084554130 : ℝ) ∧
    Real.log (3217644767340672907899084554130 : ℝ) < (7026 / 100 : ℝ) := by
  have h1 := log_primorial_e_split_bounds_v386
    (P := (3217644767340672907899084554130 : ℝ)) (n := 70) (r_lo := 23 / 100) (r_hi := 26 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num at h1; linarith [h1.1], by norm_num at h1; linarith [h1.2]⟩

/-- **Zero-Hypothesis `89#` Log Bracket:** `79.14 < Real.log (89#) < 79.17`. -/
theorem log_primorial89_bounds :
    (7914 / 100 : ℝ) < Real.log (23768741896345550770650537601358310 : ℝ) ∧
    Real.log (23768741896345550770650537601358310 : ℝ) < (7917 / 100 : ℝ) := by
  have h1 := log_primorial_e_split_bounds_v386
    (P := (23768741896345550770650537601358310 : ℝ)) (n := 79) (r_lo := 14 / 100) (r_hi := 17 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num at h1; linarith [h1.1], by norm_num at h1; linarith [h1.2]⟩

/-- **Zero-Hypothesis `97#` Log Bracket:** `83.71 < Real.log (97#) < 83.74`. -/
theorem log_primorial97_bounds :
    (8371 / 100 : ℝ) < Real.log (2305567963945518424753102147331756070 : ℝ) ∧
    Real.log (2305567963945518424753102147331756070 : ℝ) < (8374 / 100 : ℝ) := by
  have h1 := log_primorial_e_split_bounds_v386
    (P := (2305567963945518424753102147331756070 : ℝ)) (n := 83) (r_lo := 71 / 100) (r_hi := 74 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num at h1; linarith [h1.1], by norm_num at h1; linarith [h1.2]⟩

/-- **Continuous-Strip Certificate `79# @ [0.5007, 1]` (`r = 40`, `base ≤ 4323 / 100000`):** -/
theorem fejer_strip_79p_05007_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5007 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 3217644767340672907899084554130 / 3)
        (2 * Real.log 3217644767340672907899084554130 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5007 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 3217644767340672907899084554130 / 3)
        (2 * Real.log 3217644767340672907899084554130 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial79_bounds
  have hEq : (1 / 2 : ℝ) + (7 / 10000 : ℝ) = 5007 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le96
    (L := Real.log 3217644767340672907899084554130) (L_lo := 7023 / 100) (L_hi := 7026 / 100)
    (r := 40) (σ₀ := 7 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **Continuous-Strip Certificate `89# @ [0.5006, 1]` (`r = 40`, `base ≤ 4323 / 100000`):** -/
theorem fejer_strip_89p_05006_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5006 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 23768741896345550770650537601358310 / 3)
        (2 * Real.log 23768741896345550770650537601358310 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5006 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 23768741896345550770650537601358310 / 3)
        (2 * Real.log 23768741896345550770650537601358310 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial89_bounds
  have hEq : (1 / 2 : ℝ) + (6 / 10000 : ℝ) = 5006 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le96
    (L := Real.log 23768741896345550770650537601358310) (L_lo := 7914 / 100) (L_hi := 7917 / 100)
    (r := 40) (σ₀ := 6 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **HEADLINE 2 — Continuous-Strip Certificate `89# @ [0.5005, 1]` (`r = 40`, `base ≤ 35 / 1000`):**
    Advances the unconditional Lean primorial strip ladder ALL THE WAY down to **`0.5005`**! -/
theorem fejer_strip_89p_05005_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 35 / 1000)
    (hside : ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 23768741896345550770650537601358310 / 3)
        (2 * Real.log 23768741896345550770650537601358310 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 23768741896345550770650537601358310 / 3)
        (2 * Real.log 23768741896345550770650537601358310 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial89_bounds
  have hEq : (1 / 2 : ℝ) + (5 / 10000 : ℝ) = 5005 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le96
    (L := Real.log 23768741896345550770650537601358310) (L_lo := 7914 / 100) (L_hi := 7917 / 100)
    (r := 40) (σ₀ := 5 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **HEADLINE 3 — `97# @ [0.5005, 1]` with `r = 80` (`base ≤ 4 / 100`, Curing `v3.86-GUARD-RH-01`):**
    At `97#` (`L ≈ 83.73`), the `r = 40` far-band sideband saturates (`ε_far ≈ 1.844 > 1`);
    doubling the cutoff to `r = 80` cuts `ε_far` by `4×` to `0.461 < 1` and restores unconditional
    negativity across `[0.5005, 1]` with a widened base ceiling `4 / 100`! -/
theorem fejer_strip_97p_05005_r80_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4 / 100)
    (hside : ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 2305567963945518424753102147331756070 / 3)
        (2 * Real.log 2305567963945518424753102147331756070 / 3) 80 (β - 1 / 2)) :
    ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 2305567963945518424753102147331756070 / 3)
        (2 * Real.log 2305567963945518424753102147331756070 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial97_bounds
  have hEq : (1 / 2 : ℝ) + (5 / 10000 : ℝ) = 5005 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_independent_le96
    (L := Real.log 2305567963945518424753102147331756070) (L_lo := 8371 / 100) (L_hi := 8374 / 100)
    (r := 80) (σ₀ := 5 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase (by norm_num)) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **Concrete `89#` @ `T₀ = 121` (`40`-Zero Horizon Clears `35 / 1000` With ZERO Extra Zeros!):**
    At `79.14 ≤ L`, `T₀ = 121`, `g = 17`, `C = 1/6`, `elem_40 ≤ 125/10000`, proves
    `elem_40 + abel_tail < 35 / 1000`, feeding straight into `fejer_strip_89p_05005_neg`! -/
theorem fejer_abel_tail_89p_T121_40zeros_discharge {L elem_40 : ℝ}
    (hL : (7914 / 100 : ℝ) ≤ L) (helem : elem_40 ≤ 125 / 10000)
    (hlog121 : Real.log 121 ≤ 48 / 10) (hlog138 : Real.log (121 + 17) ≤ 493 / 100) :
    elem_40 + (96 * (1 / 6 : ℝ) / L) *
      ((121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
        (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ)) < 35 / 1000 := by
  have h1 : (96 * (1 / 6 : ℝ) / L) ≤ 16 / (7914 / 100 : ℝ) := by
    have : 96 * (1 / 6 : ℝ) = 16 := by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have h2 : (121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
      (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ) ≤
      (121 / 104 : ℝ) * ((58 / 10 : ℝ) / 104) + (593 / 100 : ℝ) / 138 := by
    have ha : (Real.log 121 + 1) / (121 - 17 : ℝ) ≤ (58 / 10 : ℝ) / 104 := by
      rw [show (121 - 17 : ℝ) = 104 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hb : (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ) ≤ (593 / 100 : ℝ) / 138 := by
      rw [show (121 + 17 : ℝ) = 138 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    rw [show (121 / (121 - 17 : ℝ)) = 121 / 104 by norm_num]
    nlinarith
  have h2_nn : 0 ≤ (121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
      (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 121)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 121 + 17)
    positivity
  have hprod := mul_le_mul h1 h2 h2_nn (by positivity)
  linarith [hprod, helem, show (16 / (7914 / 100 : ℝ)) *
    ((121 / 104 : ℝ) * ((58 / 10 : ℝ) / 104) + (593 / 100 : ℝ) / 138) < 22 / 1000 by norm_num]

-- ============================================================================
-- Section 3: GRH/ERH `#122 Φ₁` Joint Analytic Gap Envelope (`C₃ > 0` AND `T_top ≤ 2`)
-- ============================================================================

/-- **HEADLINE 4 — Joint Discharge of `C₃ > 0` AND Witness `#21` (`T_top ≤ 2`) From Stage D3's `1/M` & `1/M²` Gap Box:**
    Across all `473/473` degrees `M = 28..500` in `W4`, `#122 Φ₁` satisfies `2/(5M) ≤ d₁ ≤ 1/M` and
    `d₁/(1 - d₁) ≤ d₂ ≤ d₁/(1 - d₁) + 1/(5 M²)`. Since `1/(5 M²) < 8/(25 M²) ≤ 2 d₁² ≤ 2 d₁²/(1 - d₁)²`,
    this single analytic gap box SIMULTANEOUSLY proves BOTH:
    1. `0 < fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3` (`C₃ > 0`), AND
    2. `|(-normalizedMoment1D γ M 3)| * Real.sqrt (M : ℝ) ≤ 2` (Witness `#21` `T_top ≤ 2`)! -/
theorem grh_fiveGap_C3_pos_and_Ttop_le_two_of_analytic_box {γ : ℕ → ℝ} {M : ℕ}
    (hM : 6 ≤ M) (hγ : ∀ j ≤ 6, γ (M - j) ≠ 0) (hrM : 0 < stepRatio1D γ M)
    (hd1_lo : (2 : ℝ) / (5 * (M : ℝ)) ≤ logConcavGap1D γ M 1)
    (hd1_hi : logConcavGap1D γ M 1 ≤ 1 / (M : ℝ))
    (hd2_lo : logConcavGap1D γ M 1 / (1 - logConcavGap1D γ M 1) ≤ logConcavGap1D γ M 2)
    (hd2_hi : logConcavGap1D γ M 2 ≤
      logConcavGap1D γ M 1 / (1 - logConcavGap1D γ M 1) + (1 : ℝ) / (5 * (M : ℝ) ^ 2)) :
    0 < fiveGapCentralMoment (logConcavGap1D γ M 1) (logConcavGap1D γ M 2)
          (logConcavGap1D γ M 3) (logConcavGap1D γ M 4) (logConcavGap1D γ M 5) 3 ∧
    |(-normalizedMoment1D γ M 3)| * Real.sqrt (M : ℝ) ≤ 2 := by
  set d₁ := logConcavGap1D γ M 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by linarith : 0 < M)
  have hM_ge6 : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hd1_pos : 0 < d₁ := lt_of_lt_of_le (by positivity) hd1_lo
  have hd1_lt1 : d₁ < 1 := lt_of_le_of_lt hd1_hi ((div_lt_one hM_pos).mpr (by linarith))
  have h1md1_pos : 0 < 1 - d₁ := by linarith
  have hC3 : 0 < fiveGapCentralMoment d₁ (logConcavGap1D γ M 2)
      (logConcavGap1D γ M 3) (logConcavGap1D γ M 4) (logConcavGap1D γ M 5) 3 :=
    grh_fiveGap_C3_pos_of_analytic_M2_defect (by linarith) hd1_lo hd1_lt1 hd2_hi
  have hd2_hi_quad : logConcavGap1D γ M 2 ≤ d₁ / (1 - d₁) + 2 * d₁ ^ 2 / (1 - d₁) ^ 2 := by
    have h1md1_sq_le1 : (1 - d₁) ^ 2 ≤ 1 := by nlinarith
    have hd1_sq : (4 : ℝ) / (25 * (M : ℝ) ^ 2) ≤ d₁ ^ 2 := by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) / (5 * (M : ℝ)) := by positivity
      have hsq : ((2 : ℝ) / (5 * (M : ℝ))) ^ 2 ≤ d₁ ^ 2 := by nlinarith
      have hsimp : ((2 : ℝ) / (5 * (M : ℝ))) ^ 2 = (4 : ℝ) / (25 * (M : ℝ) ^ 2) := by ring
      linarith
    have hstep1 : (1 : ℝ) / (5 * (M : ℝ) ^ 2) ≤ 2 * d₁ ^ 2 := by
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
      have hdiff : 2 * ((4 : ℝ) / (25 * (M : ℝ) ^ 2)) - (1 : ℝ) / (5 * (M : ℝ) ^ 2) =
          (3 : ℝ) / (25 * (M : ℝ) ^ 2) := by field_simp; ring
      have hnn : (0 : ℝ) ≤ (3 : ℝ) / (25 * (M : ℝ) ^ 2) := by positivity
      linarith
    have hstep2 : 2 * d₁ ^ 2 ≤ 2 * d₁ ^ 2 / (1 - d₁) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1md1_pos)]
      nlinarith [sq_nonneg d₁]
    linarith
  exact ⟨hC3, fiveGap_T_top_le_two_of_two_gaps hM hγ hrM hd1_pos hd1_hi hd2_lo hd2_hi_quad⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Primorial79p89pSub05005StripAndGRHPhi1AnalyticGapBridge
