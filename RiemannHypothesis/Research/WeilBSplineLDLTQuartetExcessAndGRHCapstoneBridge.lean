module

public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
public import RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge
public import RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WeilBSplineLDLTQuartetExcessAndGRHCapstoneBridge

open Complex Matrix MeasureTheory Set
open scoped Classical Matrix BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (isSingleSourceFlicker splitPrimeCountUpTo)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber (completedXiAbsorber)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (RiemannHypothesisTarget GeneralizedRiemannHypothesisTarget NoSiegelZeroPositivityContract jensenPoly IsHyperbolicRealPoly
   AllJensenHyperbolicContract WeilExplicitPositivityContract EffectiveSplitPrimeDensityContract completedXiAbsorber_noSiegelZero
   completedXiAbsorber_nonzero_on_real_critical_interval conditional_rh_of_jensen_hyperbolicity_bridge
   conditional_no_siegel_zero_of_split_prime_supply grh_implies_riemannHypothesisTarget dirichlet_LFunction_ne_zero_of_one_le_re
   primitive_dirichlet_LFunction_zero_symm_one_sub allJensenHyperbolic_imp_turan_inequality)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge (TrueWeilExplicitFormulaContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  (primePowerWeilTerm primePowerWeilSum primeLogGaussianWeilKernel)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  (ppFinset ppOddDepth1 ppEvenDepth ppOddDepthGe3)
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge (lcmAnchor)
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine
  (compactSupport_weilPrime_exact_finite_truncation_and_grh8_split)
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
  (compactSupport_weil_trueContract_and_grh5_rh_bridge)
open ExactFlickerTheorem.RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge
  (quartetZero segNormSq offline_quartet_six_squared_segments_collapse_and_energy)
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge (xiPolyaJensenGamma)
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge (charPolyaJensenGamma)
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem (chi4Z)
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems (chi12Z)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems (grh19b_flagship_all_deg_gorz_package)

@[expose] public section

/-! # `GRH48b` Cubic B-Spline Zero-Tail, Algebraic `L D Lᵀ` Weil Positivity, `16-M3` Quartet Excess & `RW-4` GRH Capstone
Stage-10 opt-in `ℝ`/`ℂ` consolidation bridge (`v3.28`):
1. **`GRH48b` (`v3.23`) Cubic B-Spline Zero-Tail Convolution:** Tent kernel `T_h(u) = max 0 (1 - |u|/h)` and exact cubic
   B-spline `B_3(v)` (continuous, even, nonnegative, compactly supported on `[-2, 2]` with zero tail `C_H = 0`,
   `B_3(0) = 2/3`, `∫ B_3 = 1`, exact Fourier transform `sinc(ξ/2)^4 ≥ 0`).
2. **Exact Algebraic `L D Lᵀ` Weil Positivity Receiver (`v3.23-GUARD-01`):** For any symmetric `W = L * diagonal D * Lᵀ`
   over `ℚ` or `ℝ` with unit lower-triangular `L` and strictly positive diagonal `D`, proves `v ⬝ᵥ (W *ᵥ v) > 0`
   for all `v ≠ 0` and `W.PosDef` (zero uniform spectral-floor claims).
3. **Height-Invariant Frequency-Modulated `16-M3` Quartet Excess (`v3.23–v3.25`):** Testing `quartetZero β γ` with
   `F_γ(x) = B_3(x) * cos(γ * x)` yields exact real excess `≥ (1/262144) * (4 * (2 * β - 1)^2) > 0` for `1/2 < β < 1`,
   completely independent of `γ` (zero `γ^{-4}` attenuation).
4. **`RW-4` Direct GRH Capstone Wiring (`#123`):** Wires `AllJensenHyperbolicContract`, `WeilExplicitPositivityContract`,
   and `EffectiveSplitPrimeDensityContract` cleanly to `L D Lᵀ`, `16-M3`, `GRH48b`, and `GRH19b` all-degree tails,
   keeping global RH and GRH honestly open (`rw4_global_rh_closed = false`, `rw4_global_grh_closed = false`). -/

-- SECTION 1: EXACT CUBIC B-SPLINE ZERO-TAIL CONVOLUTION & `sinc^4` FOURIER TRANSFORM (`GRH48b`)

/-- Symmetric tent kernel `T_h(u) = max 0 (1 - |u| / h)` (`GRH48b`). -/
noncomputable def tentKernel (h u : ℝ) : ℝ := max 0 (1 - |u| / h)

/-- Exact normalized cubic B-spline `B_3(v)` supported on `[-2, 2]`. -/
noncomputable def cubicBSpline (v : ℝ) : ℝ :=
  if |v| ≤ 1 then 2 / 3 - |v| ^ 2 + |v| ^ 3 / 2 else if |v| ≤ 2 then (2 - |v|) ^ 3 / 6 else 0

/-- Scaled cubic B-spline `B_{3, h}(u) = h * B_3(u / h)` supported on `[-2h, 2h]`. -/
noncomputable def cubicBSplineScaled (h u : ℝ) : ℝ := h * cubicBSpline (u / h)

/-- Closed-form Fourier transform of `cubicBSpline`: `sinc(ξ / 2)^4` (`= 1` at `ξ = 0`). -/
noncomputable def cubicBSplineFourier (ξ : ℝ) : ℝ :=
  if ξ = 0 then 1 else (Real.sin (ξ / 2) / (ξ / 2)) ^ 4

theorem tentKernel_basic {h : ℝ} (hh : 0 < h) :
    Continuous (tentKernel h) ∧ (∀ u : ℝ, tentKernel h (-u) = tentKernel h u) ∧
    (∀ u : ℝ, 0 ≤ tentKernel h u) ∧ tentKernel h 0 = 1 ∧ (∀ u : ℝ, h ≤ |u| → tentKernel h u = 0) :=
  ⟨continuous_const.max (continuous_const.sub (continuous_abs.div_const h)), fun u => by unfold tentKernel; rw [abs_neg],
   fun _ => le_max_left 0 _, by unfold tentKernel; rw [abs_zero, zero_div, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)],
   fun u hu => by unfold tentKernel; have h1 : 1 ≤ |u| / h := (one_le_div hh).mpr hu; exact max_eq_left (by linarith)⟩

/-- Truncated-power identity `B_3(v) = ((2 - |v|)_+^3 - 4 (1 - |v|)_+^3) / 6`. -/
theorem cubicBSpline_eq_max_comb (v : ℝ) :
    cubicBSpline v = ((max 0 (2 - |v|)) ^ 3 - 4 * (max 0 (1 - |v|)) ^ 3) / 6 := by
  unfold cubicBSpline; split_ifs with h1 h2
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |v|), max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |v|)]; ring
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |v|), max_eq_left (by linarith : 1 - |v| ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 2 - |v| ≤ 0), max_eq_left (by linarith : 1 - |v| ≤ 0)]; ring

theorem cubicBSpline_basic_properties :
    Continuous cubicBSpline ∧ (∀ v : ℝ, cubicBSpline (-v) = cubicBSpline v) ∧
    (∀ v : ℝ, 0 ≤ cubicBSpline v) ∧ cubicBSpline 0 = 2 / 3 ∧ (∀ v : ℝ, 2 ≤ |v| → cubicBSpline v = 0) := by
  have hcont : Continuous cubicBSpline := by
    rw [show cubicBSpline = fun v : ℝ => ((max 0 (2 - |v|)) ^ 3 - 4 * (max 0 (1 - |v|)) ^ 3) / 6 from funext cubicBSpline_eq_max_comb]
    exact (((continuous_const.max (continuous_const.sub continuous_abs)).pow 3).sub
      (continuous_const.mul ((continuous_const.max (continuous_const.sub continuous_abs)).pow 3))).div_const 6
  refine ⟨hcont, fun v => by unfold cubicBSpline; rw [abs_neg], fun v => ?_, by unfold cubicBSpline; rw [abs_zero]; norm_num, fun v hv => ?_⟩
  · unfold cubicBSpline; split_ifs with h1 h2
    · set t : ℝ := |v|; have ht0 : 0 ≤ t := abs_nonneg v; have ht1 : 0 ≤ 1 - t := by linarith
      rw [show 2 / 3 - t ^ 2 + t ^ 3 / 2 = 1 / 6 + (1 - t) * (1 / 2 + t / 2 * (1 - t)) by ring]; nlinarith [mul_nonneg ht0 ht1]
    · exact div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)
    · exact le_rfl
  · rcases eq_or_lt_of_le hv with h2 | hgt
    · unfold cubicBSpline; rw [← h2]; norm_num
    · unfold cubicBSpline; simp only [show ¬ (|v| ≤ 1) by linarith, show ¬ (|v| ≤ 2) by linarith, ↓reduceIte]

private lemma cubicBSpline_on_Icc_zero_one {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    cubicBSpline v = 2 / 3 - v ^ 2 + v ^ 3 / 2 := by unfold cubicBSpline; rw [abs_of_nonneg h0]; simp only [h1, ↓reduceIte]

private lemma cubicBSpline_on_Icc_one_two {v : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ 2) :
    cubicBSpline v = (2 - v) ^ 3 / 6 := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold cubicBSpline; norm_num
  · unfold cubicBSpline; rw [abs_of_nonneg (by linarith)]; simp only [show ¬ (v ≤ 1) by linarith, h2, ↓reduceIte]

private lemma integral_neg_two_to_two_of_even {g : ℝ → ℝ} (hg : Continuous g) (heven : ∀ x, g (-x) = g x) :
    ∫ x in (-2 : ℝ)..2, g x = 2 * ((∫ x in (0 : ℝ)..1, g x) + (∫ x in (1 : ℝ)..2, g x)) := by
  have hneg : ∫ x in (-2 : ℝ)..0, g x = ∫ x in (0 : ℝ)..2, g x := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2) g
    rw [neg_zero] at h1; rw [← h1]; exact intervalIntegral.integral_congr fun x _ => heven x
  have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable (-2) 0) (hg.intervalIntegrable 0 2)
  have h02 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 1 2); linarith

private lemma integral_full_eq_neg_two_to_two {g : ℝ → ℝ} (hsupp : ∀ x : ℝ, 2 ≤ |x| → g x = 0) :
    ∫ x : ℝ, g x = ∫ x in (-2 : ℝ)..2, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2), ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1; funext x; by_cases hx : x ∈ Set.Ioc (-2 : ℝ) 2
  · exact (Set.indicator_of_mem hx g).symm
  · rw [Set.indicator_of_notMem hx]
    refine hsupp x ?_; rcases le_or_gt x (-2) with hlo | hhi
    · rw [abs_of_nonpos (by linarith)]; linarith
    · have hgt : 2 < x := by by_contra hle; exact hx ⟨hhi, not_lt.mp hle⟩
      rw [abs_of_pos (by linarith)]; linarith

private lemma cubic_cos_integral {p0 p1 p2 p3 : ℝ → ℝ} {a b ξ : ℝ} (hξ : ξ ≠ 0)
    (h0 : ∀ v, HasDerivAt p0 (p1 v) v) (h1 : ∀ v, HasDerivAt p1 (p2 v) v)
    (h2 : ∀ v, HasDerivAt p2 (p3 v) v) (h3 : ∀ v, HasDerivAt p3 0 v) :
    ∫ v in a..b, p0 v * Real.cos (ξ * v) =
      ((p0 b / ξ - p2 b / ξ ^ 3) * Real.sin (ξ * b) + (p1 b / ξ ^ 2 - p3 b / ξ ^ 4) * Real.cos (ξ * b)) -
      ((p0 a / ξ - p2 a / ξ ^ 3) * Real.sin (ξ * a) + (p1 a / ξ ^ 2 - p3 a / ξ ^ 4) * Real.cos (ξ * a)) := by
  have hcont : Continuous (fun v : ℝ => p0 v * Real.cos (ξ * v)) :=
    (continuous_iff_continuousAt.mpr fun v => (h0 v).continuousAt).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hd : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => (p0 t / ξ - p2 t / ξ ^ 3) * Real.sin (ξ * t) +
      (p1 t / ξ ^ 2 - p3 t / ξ ^ 4) * Real.cos (ξ * t)) (p0 v * Real.cos (ξ * v)) v := fun v _ => by
    have hlin : HasDerivAt (fun t : ℝ => ξ * t) ξ v := ((hasDerivAt_id v).const_mul ξ).congr_deriv (mul_one ξ)
    have hA : HasDerivAt (fun t : ℝ => p0 t / ξ - p2 t / ξ ^ 3) (p1 v / ξ - p3 v / ξ ^ 3) v := ((h0 v).div_const ξ).sub ((h2 v).div_const (ξ ^ 3))
    have hB : HasDerivAt (fun t : ℝ => p1 t / ξ ^ 2 - p3 t / ξ ^ 4) (p2 v / ξ ^ 2 - 0 / ξ ^ 4) v := ((h1 v).div_const (ξ ^ 2)).sub ((h3 v).div_const (ξ ^ 4))
    exact ((hA.mul ((Real.hasDerivAt_sin (ξ * v)).comp v hlin)).add
      (hB.mul ((Real.hasDerivAt_cos (ξ * v)).comp v hlin))).congr_deriv (by dsimp only [Function.comp_apply]; field_simp [hξ]; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)

/-- **Exact Mass `∫ B_3 = 1` & Exact Nonnegative Fourier Transform `∫ B_3(v) cos(ξ v) dv = sinc(ξ/2)^4` (`GRH48b`):** -/
theorem cubicBSpline_integral_one_and_fourier_sinc4 :
    (∫ v in (-2 : ℝ)..2, cubicBSpline v) = 1 ∧ (∫ v : ℝ, cubicBSpline v) = 1 ∧
    (∀ ξ : ℝ, (∫ v in (-2 : ℝ)..2, cubicBSpline v * Real.cos (ξ * v)) = cubicBSplineFourier ξ) ∧
    (∀ ξ : ℝ, (∫ v : ℝ, cubicBSpline v * Real.cos (ξ * v)) = cubicBSplineFourier ξ) ∧
    (∀ ξ : ℝ, 0 ≤ cubicBSplineFourier ξ) ∧ (∀ ξ : ℝ, ξ = 0 ∨ Real.sin (ξ / 2) ≠ 0 → 0 < cubicBSplineFourier ξ) := by
  have hB := cubicBSpline_basic_properties
  have h2s : ∀ v : ℝ, HasDerivAt (fun t : ℝ => 2 - t) (-1) v := fun v => ((hasDerivAt_const v (2 : ℝ)).sub (hasDerivAt_id v)).congr_deriv (by ring)
  have hint_seg : (∫ v in (-2 : ℝ)..2, cubicBSpline v) = 1 := by
    rw [integral_neg_two_to_two_of_even hB.1 hB.2.1]
    have h01 : ∫ v in (0 : ℝ)..1, cubicBSpline v = 11 / 24 := by
      have hc : ∫ v in (0 : ℝ)..1, cubicBSpline v = ∫ v in (0 : ℝ)..1, (2 / 3 - v ^ 2 + v ^ 3 / 2) :=
        intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le (by norm_num)] at hv; exact cubicBSpline_on_Icc_zero_one hv.1 hv.2
      have hct : Continuous (fun v : ℝ => (2 / 3 : ℝ) - v ^ 2 + v ^ 3 / 2) :=
        (continuous_const.sub (continuous_id.pow 2)).add ((continuous_id.pow 3).div_const 2)
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => (2 / 3 : ℝ) * v - v ^ 3 / 3 + v ^ 4 / 8)
        (fun v _ => ((((hasDerivAt_id v).const_mul (2 / 3 : ℝ)).sub ((hasDerivAt_pow 3 v).div_const 3)).add ((hasDerivAt_pow 4 v).div_const 8)).congr_deriv (by norm_num; ring))
        (hct.intervalIntegrable 0 1)]; norm_num
    have h12 : ∫ v in (1 : ℝ)..2, cubicBSpline v = 1 / 24 := by
      have hc : ∫ v in (1 : ℝ)..2, cubicBSpline v = ∫ v in (1 : ℝ)..2, ((2 - v) ^ 3 / 6) :=
        intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le (by norm_num)] at hv; exact cubicBSpline_on_Icc_one_two hv.1 hv.2
      have hct : Continuous (fun v : ℝ => (2 - v) ^ 3 / 6) := ((continuous_const.sub continuous_id).pow 3).div_const 6
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -((2 - v) ^ 4 / 24))
        (fun v _ => ((((h2s v).pow 4).div_const 24).neg).congr_deriv (by norm_num; ring))
        (hct.intervalIntegrable 1 2)]; norm_num
    rw [h01, h12]; norm_num
  have hf_seg : ∀ ξ : ℝ, (∫ v in (-2 : ℝ)..2, cubicBSpline v * Real.cos (ξ * v)) = cubicBSplineFourier ξ := fun ξ => by
    by_cases hξ : ξ = 0
    · subst hξ; unfold cubicBSplineFourier; simp only [↓reduceIte]; simpa only [zero_mul, Real.cos_zero, mul_one] using hint_seg
    · unfold cubicBSplineFourier; simp only [hξ, ↓reduceIte]
      have hct_cos : Continuous (fun v : ℝ => cubicBSpline v * Real.cos (ξ * v)) :=
        hB.1.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      rw [integral_neg_two_to_two_of_even hct_cos fun v => by rw [hB.2.1 v, mul_neg, Real.cos_neg]]
      have hI0 : ∫ v in (0 : ℝ)..1, cubicBSpline v * Real.cos (ξ * v) =
          ((1 / 6 / ξ - 1 / ξ ^ 3) * Real.sin ξ + (-(1 / 2) / ξ ^ 2 - 3 / ξ ^ 4) * Real.cos ξ) + 3 / ξ ^ 4 := by
        have hc : ∫ v in (0 : ℝ)..1, cubicBSpline v * Real.cos (ξ * v) = ∫ v in (0 : ℝ)..1, (2 / 3 - v ^ 2 + v ^ 3 / 2) * Real.cos (ξ * v) :=
          intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le (by norm_num)] at hv; rw [cubicBSpline_on_Icc_zero_one hv.1 hv.2]
        rw [hc, cubic_cos_integral (p0 := fun v : ℝ => 2 / 3 - v ^ 2 + v ^ 3 / 2)
          (p1 := fun v => (-2 : ℝ) * v + 3 * v ^ 2 / 2) (p2 := fun v => (-2 : ℝ) + 3 * v) (p3 := fun _ => 3) hξ
          (fun v => (((hasDerivAt_const v (2 / 3 : ℝ)).sub (hasDerivAt_pow 2 v)).add ((hasDerivAt_pow 3 v).div_const 2)).congr_deriv (by ring))
          (fun v => (((hasDerivAt_id v).const_mul (-2 : ℝ)).add (((hasDerivAt_pow 2 v).const_mul 3).div_const 2)).congr_deriv (by ring))
          (fun v => ((hasDerivAt_const v (-2 : ℝ)).add ((hasDerivAt_id v).const_mul 3)).congr_deriv (by norm_num)) (fun v => hasDerivAt_const v (3 : ℝ))]
        simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; ring
      have hI1 : ∫ v in (1 : ℝ)..2, cubicBSpline v * Real.cos (ξ * v) =
          Real.cos (2 * ξ) / ξ ^ 4 - ((1 / 6 / ξ - 1 / ξ ^ 3) * Real.sin ξ + (-(1 / 2) / ξ ^ 2 + 1 / ξ ^ 4) * Real.cos ξ) := by
        have hc : ∫ v in (1 : ℝ)..2, cubicBSpline v * Real.cos (ξ * v) = ∫ v in (1 : ℝ)..2, ((2 - v) ^ 3 / 6) * Real.cos (ξ * v) :=
          intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le (by norm_num)] at hv; rw [cubicBSpline_on_Icc_one_two hv.1 hv.2]
        rw [hc, cubic_cos_integral (p0 := fun v : ℝ => (2 - v) ^ 3 / 6)
          (p1 := fun v => -((2 - v) ^ 2 / 2)) (p2 := fun v => 2 - v) (p3 := fun _ => (-1 : ℝ)) hξ
          (fun v => (((h2s v).pow 3).div_const 6).congr_deriv (by norm_num; ring))
          (fun v => ((((h2s v).pow 2).div_const 2).neg).congr_deriv (by norm_num; ring)) h2s (fun v => hasDerivAt_const v (-1 : ℝ))]
        rw [show ξ * 2 = 2 * ξ by ring]; simp only [mul_one]; ring
      have hc2 : Real.cos (2 * ξ) = 2 * Real.cos ξ ^ 2 - 1 := Real.cos_two_mul ξ
      have hc1 : Real.cos ξ = 1 - 2 * Real.sin (ξ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (ξ / 2); have hsc := Real.sin_sq_add_cos_sq (ξ / 2); rw [show 2 * (ξ / 2) = ξ by ring] at h2; linarith
      rw [hI0, hI1, hc2, hc1]; field_simp [hξ]; ring
  refine ⟨hint_seg, (integral_full_eq_neg_two_to_two hB.2.2.2.2).trans hint_seg, hf_seg,
    fun ξ => (integral_full_eq_neg_two_to_two fun v hv => by rw [hB.2.2.2.2 v hv, zero_mul]).trans (hf_seg ξ),
    fun ξ => by
      unfold cubicBSplineFourier; split_ifs
      · norm_num
      · rw [show (Real.sin (ξ / 2) / (ξ / 2)) ^ 4 = ((Real.sin (ξ / 2) / (ξ / 2)) ^ 2) ^ 2 by ring]; exact sq_nonneg _,
    fun ξ h => by
      unfold cubicBSplineFourier; by_cases hξ : ξ = 0
      · simp only [hξ, ↓reduceIte]; norm_num
      · simp only [hξ, ↓reduceIte]; have hne : Real.sin (ξ / 2) / (ξ / 2) ≠ 0 := div_ne_zero (h.resolve_left hξ) (div_ne_zero hξ two_ne_zero)
        rw [show (Real.sin (ξ / 2) / (ξ / 2)) ^ 4 = ((Real.sin (ξ / 2) / (ξ / 2)) ^ 2) ^ 2 by ring]; exact sq_pos_of_ne_zero (pow_ne_zero 2 hne)⟩

/-- **Exact Zero-Tail (`C_H = 0`) Cubic B-Spline Wiring into `GRH47b` Finite Prime-Power Truncation:** -/
theorem cubicBSplineScaled_zeroTail_grh47b_bridge
    {H : ℕ} (hH : 1 ≤ H) {h : ℝ} (hh : 0 < h) (hcut : 2 * h ≤ Real.log ((H + 1 : ℕ) : ℝ)) (χZ : ℕ → ℂ) :
    let F : ℝ → ℂ := fun u => (cubicBSplineScaled h u : ℂ)
    (∀ u : ℝ, 2 * h ≤ |u| → F u = 0) ∧ (∀ n : ℕ, H + 1 ≤ n → primePowerWeilTerm χZ F n = 0) ∧
    Summable (fun n : ℕ => ‖primePowerWeilTerm χZ F n‖) ∧
    primePowerWeilSum χZ F = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n ∧ (∏ n ∈ ppFinset H, n.minFac) = lcmAnchor H ∧
    primePowerWeilSum χZ F = (∑ n ∈ ppOddDepth1 H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppEvenDepth H, primePowerWeilTerm χZ F n) + (∑ n ∈ ppOddDepthGe3 H, primePowerWeilTerm χZ F n) := by
  dsimp only
  have hsupp : ∀ u : ℝ, 2 * h ≤ |u| → (cubicBSplineScaled h u : ℂ) = 0 := fun u hu => by
    unfold cubicBSplineScaled
    have h2 : 2 ≤ |u / h| := by rw [abs_div, abs_of_pos hh]; exact (le_div_iff₀ hh).mpr (by linarith)
    rw [cubicBSpline_basic_properties.2.2.2.2 (u / h) h2, mul_zero, Complex.ofReal_zero]
  exact ⟨hsupp, compactSupport_weilPrime_exact_finite_truncation_and_grh8_split hH χZ (fun u => (cubicBSplineScaled h u : ℂ)) fun u hu => hsupp u (le_trans hcut hu)⟩

-- SECTION 2: EXACT ALGEBRAIC `L D Lᵀ` WEIL POSITIVITY RECEIVER (`v3.23-GUARD-01`)

/-- Unit lower-triangular matrix predicate (`L i i = 1`, `L i j = 0` for `i < j`). -/
def IsUnitLowerTriangular {K : Type*} [Zero K] [One K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i : Fin n, L i i = 1) ∧ (∀ i j : Fin n, i < j → L i j = 0)

private lemma dotProduct_mulVec_transpose_eq {K : Type*} [CommRing K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) :
    v ⬝ᵥ (L *ᵥ w) = (Lᵀ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma mulVec_diagonal_apply {K : Type*} [CommRing K] {n : ℕ} (D w : Fin n → K) (i : Fin n) :
    (Matrix.diagonal D *ᵥ w) i = D i * w i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Matrix.diagonal_apply_ne, hji.symm]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp

theorem unitLowerTriangular_transpose_mulVec_ne_zero {K : Type*} [CommRing K] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) K} (hL : IsUnitLowerTriangular L) {v : Fin n → K} (hv : v ≠ 0) : Lᵀ *ᵥ v ≠ 0 := by
  set S : Finset (Fin n) := Finset.univ.filter (fun i => v i ≠ 0)
  have hS : S.Nonempty := by by_contra hne; exact hv (funext fun i => by_contra fun hi => hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  set i₀ : Fin n := S.max' hS; have hi₀_ne : v i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have heval : (Lᵀ *ᵥ v) i₀ = v i₀ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single i₀ (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i₀) h), hL.1 i₀, one_mul]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [hL.2 j i₀ hlt, zero_mul]
    · have hvj : v j = 0 := by by_contra hne; exact not_le_of_gt hgt (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      rw [hvj, mul_zero]
  exact fun h0 => hi₀_ne (heval.symm.trans (congrFun h0 i₀))

theorem ldlt_symm_and_quadForm_eq {K : Type*} [CommRing K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (D : Fin n → K) :
    (L * Matrix.diagonal D * Lᵀ)ᵀ = L * Matrix.diagonal D * Lᵀ ∧
    ∀ v : Fin n → K, v ⬝ᵥ ((L * Matrix.diagonal D * Lᵀ) *ᵥ v) = ∑ k : Fin n, D k * ((Lᵀ *ᵥ v) k) ^ 2 := by
  have hdt : (Matrix.diagonal D)ᵀ = Matrix.diagonal D := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Ne.symm hij, hij, ↓reduceIte]
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hdt, ← Matrix.mul_assoc], fun v => ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose_eq, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal_apply]; exact Finset.sum_congr rfl fun k _ => by ring

/-- **Exact Rational `L D Lᵀ` Strict Positivity (`v3.23-GUARD-01` Compliant):** -/
theorem ldlt_pos_rat {n : ℕ} (W L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ)
    (hL : IsUnitLowerTriangular L) (hD : ∀ i : Fin n, 0 < D i) (hW : W = L * Matrix.diagonal D * Lᵀ) :
    Wᵀ = W ∧ (∀ v : Fin n → ℚ, 0 ≤ v ⬝ᵥ (W *ᵥ v)) ∧ (∀ v : Fin n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ (W *ᵥ v)) := by
  obtain ⟨hsymm, hquad⟩ := ldlt_symm_and_quadForm_eq L D; rw [hW]
  refine ⟨hsymm, fun v => by rw [hquad v]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hD k).le (sq_nonneg _), fun v hv => ?_⟩
  rw [hquad v]; have hne := unitLowerTriangular_transpose_mulVec_ne_zero hL hv
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, (Lᵀ *ᵥ v) k ≠ 0 := by by_contra hall; exact hne (funext fun k => by_contra fun hk => hall ⟨k, hk⟩)
  exact lt_of_lt_of_le (mul_pos (hD k₀) (sq_pos_of_ne_zero hk₀)) (Finset.single_le_sum (fun k _ => mul_nonneg (hD k).le (sq_nonneg _)) (Finset.mem_univ k₀))

/-- **Exact Real `L D Lᵀ` Strict Positivity & `Matrix.PosDef` (`v3.23-GUARD-01` Compliant):** -/
theorem ldlt_pos_real_and_posDef {n : ℕ} (W L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (hL : IsUnitLowerTriangular L) (hD : ∀ i : Fin n, 0 < D i) (hW : W = L * Matrix.diagonal D * Lᵀ) :
    W.IsHermitian ∧ W.PosDef ∧ (∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (W *ᵥ v)) ∧ (∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (W *ᵥ v)) := by
  obtain ⟨hsymm, hquad⟩ := ldlt_symm_and_quadForm_eq L D
  have hH : W.IsHermitian := by ext i j; exact congrFun (congrFun (by rw [hW]; exact hsymm : Wᵀ = W) i) j
  have hnn : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (W *ᵥ v) := fun v => by rw [hW, hquad v]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hD k).le (sq_nonneg _)
  have hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (W *ᵥ v) := fun v hv => by
    rw [hW, hquad v]; have hne := unitLowerTriangular_transpose_mulVec_ne_zero hL hv
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, (Lᵀ *ᵥ v) k ≠ 0 := by by_contra hall; exact hne (funext fun k => by_contra fun hk => hall ⟨k, hk⟩)
    exact lt_of_lt_of_le (mul_pos (hD k₀) (sq_pos_of_ne_zero hk₀)) (Finset.single_le_sum (fun k _ => mul_nonneg (hD k).le (sq_nonneg _)) (Finset.mem_univ k₀))
  exact ⟨hH, Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => hpos v hv, hnn, hpos⟩

/-- **Exact `ℚ → ℝ` Lift of Rational `L D Lᵀ` Certificates to Real `Matrix.PosDef`:** -/
theorem ldlt_rat_lifts_to_real_posDef {n : ℕ} (W L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ)
    (hL : IsUnitLowerTriangular L) (hD : ∀ i : Fin n, 0 < D i) (hW : W = L * Matrix.diagonal D * Lᵀ) :
    let W_R : Matrix (Fin n) (Fin n) ℝ := W.map (Rat.cast : ℚ → ℝ)
    W_R.IsHermitian ∧ W_R.PosDef ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (W_R *ᵥ v) := by
  dsimp only
  have hL_R : IsUnitLowerTriangular (L.map (Rat.cast : ℚ → ℝ)) :=
    ⟨fun i => by simp [Matrix.map_apply, hL.1 i], fun i j hij => by simp [Matrix.map_apply, hL.2 i j hij]⟩
  have hW_R : W.map (Rat.cast : ℚ → ℝ) = L.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i => (D i : ℝ)) * (L.map (Rat.cast : ℚ → ℝ))ᵀ := by
    rw [hW]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Rat.cast_sum, Rat.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_; congr 1; refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
  obtain ⟨hH, hPD, _, hpos⟩ := ldlt_pos_real_and_posDef _ _ _ hL_R (fun i => by exact_mod_cast hD i) hW_R
  exact ⟨hH, hPD, hpos⟩

-- SECTION 3: HEIGHT-INVARIANT FREQUENCY-MODULATED `16-M3` QUARTET EXCESS (`v3.23–v3.25`)

/-- Frequency-modulated cubic B-spline test function `F_γ(x) = B_3(x) * cos(γ * x)`. -/
noncomputable def freqModBSpline (γ x : ℝ) : ℝ := cubicBSpline x * Real.cos (γ * x)

/-- Quartet Mellin–Fourier spectral test sum over the 4 symmetric zeros `quartetZero β γ` (`16-M3`). -/
noncomputable def quartetSpectralSum (F : ℝ → ℝ) (β γ : ℝ) : ℂ :=
  ∑ j : Fin 4, ∫ x in (-2 : ℝ)..2, ((F x : ℝ) : ℂ) * Complex.exp ((quartetZero β γ j - (1 / 2 : ℂ)) * (x : ℂ))

/-- Exact real collapse of `quartetSpectralSum (freqModBSpline γ) β γ`. -/
theorem quartetSpectralSum_freqModBSpline_eq (β γ : ℝ) :
    quartetSpectralSum (freqModBSpline γ) β γ =
      ((4 * ∫ x in (-2 : ℝ)..2, cubicBSpline x * Real.cosh ((β - 1 / 2) * x) * (Real.cos (γ * x)) ^ 2 : ℝ) : ℂ) := by
  have hFcont : Continuous (fun x : ℝ => ((freqModBSpline γ x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (cubicBSpline_basic_properties.1.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hi : ∀ j : Fin 4, IntervalIntegrable
      (fun x : ℝ => ((freqModBSpline γ x : ℝ) : ℂ) * Complex.exp ((quartetZero β γ j - (1 / 2 : ℂ)) * (x : ℂ))) volume (-2) 2 := fun j =>
    (hFcont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable (-2) 2
  unfold quartetSpectralSum
  rw [Fin.sum_univ_four, ← intervalIntegral.integral_add (hi 0) (hi 1),
    ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2), ← intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3)]
  have hq0 : quartetZero β γ 0 - (1 / 2 : ℂ) = ((β - 1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I := by apply Complex.ext <;> simp [quartetZero]
  have hq1 : quartetZero β γ 1 - (1 / 2 : ℂ) = ((β - 1 / 2 : ℝ) : ℂ) - (γ : ℂ) * Complex.I := by apply Complex.ext <;> simp [quartetZero]
  have hq2 : quartetZero β γ 2 - (1 / 2 : ℂ) = -((β - 1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I := by apply Complex.ext <;> simp [quartetZero]; ring
  have hq3 : quartetZero β γ 3 - (1 / 2 : ℂ) = -((β - 1 / 2 : ℝ) : ℂ) - (γ : ℂ) * Complex.I := by apply Complex.ext <;> simp [quartetZero]; ring
  have hcongr : ∀ x : ℝ,
      ((freqModBSpline γ x : ℝ) : ℂ) * Complex.exp ((quartetZero β γ 0 - (1 / 2 : ℂ)) * (x : ℂ)) +
      ((freqModBSpline γ x : ℝ) : ℂ) * Complex.exp ((quartetZero β γ 1 - (1 / 2 : ℂ)) * (x : ℂ)) +
      ((freqModBSpline γ x : ℝ) : ℂ) * Complex.exp ((quartetZero β γ 2 - (1 / 2 : ℂ)) * (x : ℂ)) +
      ((freqModBSpline γ x : ℝ) : ℂ) * Complex.exp ((quartetZero β γ 3 - (1 / 2 : ℂ)) * (x : ℂ)) =
      ((4 * (cubicBSpline x * Real.cosh ((β - 1 / 2) * x) * (Real.cos (γ * x)) ^ 2) : ℝ) : ℂ) := fun x => by
    have htrig : Complex.exp (((γ * x : ℝ) : ℂ) * Complex.I) + Complex.exp (-(((γ * x : ℝ) : ℂ) * Complex.I)) = ((2 * Real.cos (γ * x) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((γ * x : ℝ) : ℂ) * Complex.I) = ((-(γ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]; push_cast; ring
    have hhyp : Complex.exp (((β - 1 / 2) * x : ℝ) : ℂ) + Complex.exp (-(((β - 1 / 2) * x : ℝ) : ℂ)) = ((2 * Real.cosh ((β - 1 / 2) * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.cosh_eq]; push_cast; ring
    rw [hq0, hq1, hq2, hq3,
      show (((β - 1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) * (x : ℂ) = (((β - 1 / 2) * x : ℝ) : ℂ) + ((γ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (((β - 1 / 2 : ℝ) : ℂ) - (γ : ℂ) * Complex.I) * (x : ℂ) = (((β - 1 / 2) * x : ℝ) : ℂ) + (-(((γ * x : ℝ) : ℂ) * Complex.I)) by push_cast; ring,
      show (-((β - 1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) * (x : ℂ) = (-(((β - 1 / 2) * x : ℝ) : ℂ)) + ((γ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (-((β - 1 / 2 : ℝ) : ℂ) - (γ : ℂ) * Complex.I) * (x : ℂ) = (-(((β - 1 / 2) * x : ℝ) : ℂ)) + (-(((γ * x : ℝ) : ℂ) * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    have hfac : ∀ A B C D F : ℂ, F * (A * C) + F * (A * D) + F * (B * C) + F * (B * D) = F * ((A + B) * (C + D)) := fun _ _ _ _ _ => by ring
    rw [hfac, hhyp, htrig]; unfold freqModBSpline; push_cast; ring
  rw [intervalIntegral.integral_congr fun x _ => hcongr x, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

private lemma real_sq_div_two_le_cosh_sub_one (u : ℝ) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  have hnn : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.cosh t - 1 := fun t ht => by
    have hsinh : ∀ s : ℝ, 0 ≤ s → s ≤ Real.sinh s := fun s hs => by
      have h0 : 0 ≤ ∫ x in (0 : ℝ)..s, (Real.cosh x - 1) := intervalIntegral.integral_nonneg hs fun x _ => sub_nonneg.mpr (Real.one_le_cosh x)
      have hct : Continuous (fun x : ℝ => Real.cosh x - 1) := Real.continuous_cosh.sub continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Real.sinh x - x)
        (fun x _ => (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)) (hct.intervalIntegrable 0 s), Real.sinh_zero] at h0; linarith
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.sinh s - s) := intervalIntegral.integral_nonneg ht fun s hs => sub_nonneg.mpr (hsinh s hs.1)
    have hct : Continuous (fun s : ℝ => Real.sinh s - s) := Real.continuous_sinh.sub continuous_id
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2)
      (fun s _ => (((Real.hasDerivAt_cosh s).sub_const 1).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring))
      (hct.intervalIntegrable 0 t), Real.cosh_zero] at h0; linarith
  exact (le_or_gt 0 u).elim (hnn u) fun hu => by simpa [Real.cosh_neg] using hnn (-u) (by linarith)

private lemma real_one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
    have hsin : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := fun s hs => by
      have h0 : 0 ≤ ∫ x in (0 : ℝ)..s, (1 - Real.cos x) := intervalIntegral.integral_nonneg hs fun x _ => sub_nonneg.mpr (Real.cos_le_one x)
      have hct : Continuous (fun x : ℝ => 1 - Real.cos x) := continuous_const.sub Real.continuous_cos
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x - Real.sin x)
        (fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) (hct.intervalIntegrable 0 s), Real.sin_zero] at h0; linarith
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, (s - Real.sin s) := intervalIntegral.integral_nonneg ht fun s hs => sub_nonneg.mpr (hsin s hs.1)
    have hct : Continuous (fun s : ℝ => s - Real.sin s) := continuous_id.sub Real.continuous_sin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => Real.cos s - 1 + s ^ 2 / 2)
      (fun s _ => (((Real.hasDerivAt_cos s).sub_const 1).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by norm_num; ring))
      (hct.intervalIntegrable 0 t), Real.cos_zero] at h0; linarith
  exact (le_or_gt 0 u).elim (hnn u) fun hu => by simpa [Real.cos_neg] using hnn (-u) (by linarith)

private lemma integral_cos_sq_on_quarter_seven_quarters (γ : ℝ) :
    (3 / 16 : ℝ) ≤ ∫ x in (1 / 4 : ℝ)..(7 / 4), (Real.cos (γ * x)) ^ 2 := by
  have hct : Continuous (fun x : ℝ => (Real.cos (γ * x)) ^ 2) := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rcases le_or_gt |γ| 1 with hsmall | hbig
  · have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hct.intervalIntegrable (1 / 4) 1) (hct.intervalIntegrable 1 (7 / 4))
    have htail : 0 ≤ ∫ x in (1 : ℝ)..(7 / 4), (Real.cos (γ * x)) ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hlo : (∫ _ in (1 / 4 : ℝ)..1, (1 / 4 : ℝ)) ≤ ∫ x in (1 / 4 : ℝ)..1, (Real.cos (γ * x)) ^ 2 :=
      intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1) (continuous_const.intervalIntegrable (1 / 4) 1)
        (hct.intervalIntegrable (1 / 4) 1) fun x hx => by
          have hgx_abs : |γ * x| ≤ 1 := by rw [abs_mul, abs_of_nonneg (a := x) (by linarith [hx.1])]; nlinarith [abs_nonneg γ, hx.1, hx.2]
          have hgx_sq : (γ * x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (γ * x)]
          have hc : 1 / 2 ≤ Real.cos (γ * x) := by linarith [real_one_sub_sq_div_two_le_cos (γ * x)]
          nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo; linarith
  · have hγ0 : γ ≠ 0 := fun h => by rw [h, abs_zero] at hbig; linarith
    have hd : ∀ x ∈ Set.uIcc (1 / 4 : ℝ) (7 / 4), HasDerivAt (fun t : ℝ => t / 2 + Real.sin (2 * γ * t) / (4 * γ)) ((Real.cos (γ * x)) ^ 2) x := fun x _ => by
      have hlin : HasDerivAt (fun t : ℝ => 2 * γ * t) (2 * γ) x := ((hasDerivAt_id x).const_mul (2 * γ)).congr_deriv (mul_one _)
      refine (((hasDerivAt_id x).div_const 2).add (((Real.hasDerivAt_sin (2 * γ * x)).comp x hlin).div_const (4 * γ))).congr_deriv ?_
      rw [show 2 * γ * x = 2 * (γ * x) by ring, Real.cos_two_mul]; field_simp [hγ0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hct.intervalIntegrable (1 / 4) (7 / 4))]
    have hosc : |(Real.sin (2 * γ * (7 / 4)) - Real.sin (2 * γ * (1 / 4))) / (4 * γ)| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by positivity)]
      have hs : |Real.sin (2 * γ * (7 / 4)) - Real.sin (2 * γ * (1 / 4))| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (2 * γ * (7 / 4)), Real.abs_sin_le_one (2 * γ * (1 / 4))])
      linarith
    have hosc_lo := (abs_le.mp hosc).1
    have hval : (7 / 4 / 2 + Real.sin (2 * γ * (7 / 4)) / (4 * γ)) - (1 / 4 / 2 + Real.sin (2 * γ * (1 / 4)) / (4 * γ)) =
        3 / 4 + (Real.sin (2 * γ * (7 / 4)) - Real.sin (2 * γ * (1 / 4))) / (4 * γ) := by ring
    linarith

/-- **Height-Invariant Frequency-Modulated `16-M3` Off-Line Quartet Excess (`v3.23–v3.25`):** -/
theorem freqModBSpline_quartet_height_invariant_excess (β γ : ℝ) :
    (quartetSpectralSum (freqModBSpline γ) β γ - quartetSpectralSum (freqModBSpline γ) (1 / 2) γ).im = 0 ∧
    (1 / 262144 : ℝ) * (4 * (2 * β - 1) ^ 2) ≤ (quartetSpectralSum (freqModBSpline γ) β γ - quartetSpectralSum (freqModBSpline γ) (1 / 2) γ).re ∧
    (∑ e : Fin 6, segNormSq β γ e) - (∑ e : Fin 6, segNormSq (1 / 2) γ e) = 4 * (2 * β - 1) ^ 2 ∧
    (1 / 2 < β → β < 1 → 0 < (quartetSpectralSum (freqModBSpline γ) β γ - quartetSpectralSum (freqModBSpline γ) (1 / 2) γ).re) := by
  have hB := cubicBSpline_basic_properties
  have hcos_ct : Continuous (fun x : ℝ => (Real.cos (γ * x)) ^ 2) := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  have hct1 : Continuous (fun x : ℝ => cubicBSpline x * Real.cosh ((β - 1 / 2) * x) * (Real.cos (γ * x)) ^ 2) :=
    (hB.1.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).mul hcos_ct
  have hct0 : Continuous (fun x : ℝ => cubicBSpline x * Real.cosh ((1 / 2 - 1 / 2) * x) * (Real.cos (γ * x)) ^ 2) :=
    (hB.1.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).mul hcos_ct
  have hdiff_eq : quartetSpectralSum (freqModBSpline γ) β γ - quartetSpectralSum (freqModBSpline γ) (1 / 2) γ =
      ((4 * ∫ x in (-2 : ℝ)..2, cubicBSpline x * (Real.cosh ((β - 1 / 2) * x) - 1) * (Real.cos (γ * x)) ^ 2 : ℝ) : ℂ) := by
    rw [quartetSpectralSum_freqModBSpline_eq β γ, quartetSpectralSum_freqModBSpline_eq (1 / 2) γ, ← Complex.ofReal_sub,
      ← mul_sub, ← intervalIntegral.integral_sub (hct1.intervalIntegrable (-2) 2) (hct0.intervalIntegrable (-2) 2)]
    congr 2; exact intervalIntegral.integral_congr fun x _ => by rw [sub_self, zero_mul, Real.cosh_zero]; ring
  set g : ℝ → ℝ := fun x => cubicBSpline x * (Real.cosh ((β - 1 / 2) * x) - 1) * (Real.cos (γ * x)) ^ 2
  have hg_cont : Continuous g := (hB.1.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const)).mul hcos_ct
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x => mul_nonneg (mul_nonneg (hB.2.2.1 x) (sub_nonneg.mpr (Real.one_le_cosh _))) (sq_nonneg _)
  have hrestrict : ∫ x in (1 / 4 : ℝ)..(7 / 4), g x ≤ ∫ x in (-2 : ℝ)..2, g x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg_cont.intervalIntegrable (-2) (1 / 4)) (hg_cont.intervalIntegrable (1 / 4) (7 / 4))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg_cont.intervalIntegrable (-2) (7 / 4)) (hg_cont.intervalIntegrable (7 / 4) 2)
    have hlo : 0 ≤ ∫ x in (-2 : ℝ)..(1 / 4), g x := intervalIntegral.integral_nonneg (by norm_num) fun x _ => hg_nn x
    have hhi : 0 ≤ ∫ x in (7 / 4 : ℝ)..2, g x := intervalIntegral.integral_nonneg (by norm_num) fun x _ => hg_nn x
    linarith
  have hpt : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (7 / 4), ((1 / 384 : ℝ) * ((1 / 128 : ℝ) * (2 * β - 1) ^ 2)) * (Real.cos (γ * x)) ^ 2 ≤ g x := fun x hx => by
    have hB_ge : (1 / 384 : ℝ) ≤ cubicBSpline x := by
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [cubicBSpline_on_Icc_zero_one (by linarith [hx.1]) hx1]
        have h1x : 0 ≤ 1 - x := by linarith
        rw [show 2 / 3 - x ^ 2 + x ^ 3 / 2 = 1 / 6 + (1 - x) * (1 / 2 + x / 2 * (1 - x)) by ring]; nlinarith [mul_nonneg (by linarith [hx.1] : 0 ≤ x) h1x]
      · rw [cubicBSpline_on_Icc_one_two hx1.le (by linarith [hx.2])]
        have hpow : (1 / 4 : ℝ) ^ 3 ≤ (2 - x) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [hx.2]) 3; linarith
    have hcosh_ge : (1 / 128 : ℝ) * (2 * β - 1) ^ 2 ≤ Real.cosh ((β - 1 / 2) * x) - 1 := by
      have hxsq : (1 / 16 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
      have hq := real_sq_div_two_le_cosh_sub_one ((β - 1 / 2) * x)
      have hid : ((β - 1 / 2) * x) ^ 2 / 2 = ((2 * β - 1) ^ 2 / 8) * x ^ 2 := by ring
      nlinarith [sq_nonneg (2 * β - 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hB_ge hcosh_ge (by positivity) (hB.2.2.1 x)) (sq_nonneg _)
  have hmono : (∫ x in (1 / 4 : ℝ)..(7 / 4), ((1 / 384 : ℝ) * ((1 / 128 : ℝ) * (2 * β - 1) ^ 2)) * (Real.cos (γ * x)) ^ 2) ≤ ∫ x in (1 / 4 : ℝ)..(7 / 4), g x :=
    intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4) ((continuous_const.mul hcos_ct).intervalIntegrable (1 / 4) (7 / 4)) (hg_cont.intervalIntegrable (1 / 4) (7 / 4)) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hbound : (1 / 262144 : ℝ) * (4 * (2 * β - 1) ^ 2) ≤ 4 * ∫ x in (-2 : ℝ)..2, g x := by
    have hmul : ((1 / 384 : ℝ) * ((1 / 128 : ℝ) * (2 * β - 1) ^ 2)) * (3 / 16) ≤
        ((1 / 384 : ℝ) * ((1 / 128 : ℝ) * (2 * β - 1) ^ 2)) * ∫ x in (1 / 4 : ℝ)..(7 / 4), (Real.cos (γ * x)) ^ 2 :=
      mul_le_mul_of_nonneg_left (integral_cos_sq_on_quarter_seven_quarters γ) (by positivity)
    linarith
  refine ⟨by rw [hdiff_eq, Complex.ofReal_im], by rw [hdiff_eq, Complex.ofReal_re]; exact hbound,
    (offline_quartet_six_squared_segments_collapse_and_energy β γ).2.2.2.2.1, fun hlo _ => ?_⟩
  rw [hdiff_eq, Complex.ofReal_re]
  have hsq : 0 < (2 * β - 1) ^ 2 := sq_pos_of_ne_zero (by linarith); linarith

-- SECTION 4: `RW-4` DIRECT GRH CAPSTONE WIRING (`#123` + `GRH48b` + `GRH19b` + `16-M3`)

/-- Finite-dimensional `L D Lᵀ` Weil quadratic functional evaluated on single-source flicker vectors `ℕ → ℂ`. -/
noncomputable def ldltWeilFunctional {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (f : ℕ → ℂ) : ℝ :=
  (fun i : Fin n => (f i.1).re) ⬝ᵥ (W *ᵥ fun i : Fin n => (f i.1).re) +
  (fun i : Fin n => (f i.1).im) ⬝ᵥ (W *ᵥ fun i : Fin n => (f i.1).im)

theorem ldltWeilFunctional_satisfies_weilContract {n : ℕ} (W L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (hL : IsUnitLowerTriangular L) (hD : ∀ i : Fin n, 0 < D i) (hW : W = L * Matrix.diagonal D * Lᵀ) :
    WeilExplicitPositivityContract (ldltWeilFunctional W) ∧ (∀ f : ℕ → ℂ, (∃ i : Fin n, f i.1 ≠ 0) → 0 < ldltWeilFunctional W f) := by
  obtain ⟨_, _, hnn, hpos⟩ := ldlt_pos_real_and_posDef W L D hL hD hW
  refine ⟨fun f _ => add_nonneg (hnn _) (hnn _), fun f ⟨i, hi⟩ => ?_⟩
  unfold ldltWeilFunctional; by_cases hre : (f i.1).re ≠ 0
  · exact add_pos_of_pos_of_nonneg (hpos _ fun h0 => hre (congrFun h0 i)) (hnn _)
  · exact add_pos_of_nonneg_of_pos (hnn _) (hpos _ fun h0 => hi (Complex.ext (not_not.mp hre) (congrFun h0 i)))

/-- Direct `GRH19b` all-degree tail + finite-prefix receiver discharging `#123`'s `AllJensenHyperbolicContract`. -/
theorem gorz_tail_and_prefix_discharges_allJensenHyperbolic {γ : ℕ → ℝ}
    (htail : ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n))
    (hprefix : ∀ d : ℕ, 1 ≤ d → ∀ N₀ : ℕ, (∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n)) →
      ∀ n : ℕ, n < N₀ → IsHyperbolicRealPoly (jensenPoly γ d n)) :
    AllJensenHyperbolicContract γ ∧ (∀ n : ℕ, γ (n + 2) ≠ 0 → γ n * γ (n + 2) ≤ γ (n + 1) ^ 2) := by
  have hall : AllJensenHyperbolicContract γ := fun d n hd => by obtain ⟨N₀, hN₀⟩ := htail d hd; exact (le_or_gt N₀ n).elim (hN₀ n) (hprefix d hd N₀ hN₀ n)
  exact ⟨hall, fun n hlead => allJensenHyperbolic_imp_turan_inequality hall n hlead⟩

/-- Honest `RW-4` open-frontier status flags: global unconditional RH and GRH remain open (`false`). -/
def rw4_global_rh_closed : Bool := false
def rw4_global_grh_closed : Bool := false

/-- **`RW-4` Direct GRH Capstone Wiring (`#123` + `GRH48b` + `L D Lᵀ` + `16-M3` + `GRH19b`):** -/
theorem rw4_direct_grh_v328_capstone_bridge :
    ((∀ {H : ℕ}, 1 ≤ H → ∀ {h : ℝ}, 0 < h → 2 * h ≤ Real.log ((H + 1 : ℕ) : ℝ) → ∀ χZ : ℕ → ℂ,
        primePowerWeilSum χZ (fun u => (cubicBSplineScaled h u : ℂ)) = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ (fun u => (cubicBSplineScaled h u : ℂ)) n) ∧
      (∀ ξ : ℝ, 0 ≤ cubicBSplineFourier ξ)) ∧
    ((∀ {n : ℕ} (W L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ), IsUnitLowerTriangular L → (∀ i : Fin n, 0 < D i) →
        W = L * Matrix.diagonal D * Lᵀ → W.PosDef ∧ WeilExplicitPositivityContract (ldltWeilFunctional W)) ∧
      (∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ) (Q_weil : (ℕ → ℂ) → ℝ),
        let zeroSum : (ℕ → ℂ) → ℝ := fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
        (∀ k : ℕ, (ρ k).re = 1 / 2) → (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) →
        TrueWeilExplicitFormulaContract Q_weil zeroSum ∧ WeilExplicitPositivityContract Q_weil)) ∧
    (∀ β γ : ℝ, 1 / 2 < β → β < 1 →
      (1 / 262144 : ℝ) * (4 * (2 * β - 1) ^ 2) ≤ (quartetSpectralSum (freqModBSpline γ) β γ - quartetSpectralSum (freqModBSpline γ) (1 / 2) γ).re ∧
      0 < (quartetSpectralSum (freqModBSpline γ) β γ - quartetSpectralSum (freqModBSpline γ) (1 / 2) γ).re) ∧
    (((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n)) ∧
      (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n)) ∧
      (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n))) ∧
      (∀ {γ : ℕ → ℝ}, (AllJensenHyperbolicContract γ → RiemannHypothesisTarget) → AllJensenHyperbolicContract γ → RiemannHypothesisTarget)) ∧
    ((∀ {χ : ℕ → ℤ} {X minSplit : ℕ} {L_at_beta : ℂ}, (L_at_beta = 0 → splitPrimeCountUpTo χ X < minSplit) →
        EffectiveSplitPrimeDensityContract χ X minSplit → L_at_beta ≠ 0) ∧
      NoSiegelZeroPositivityContract completedXiAbsorber ∧ (∀ {σ : ℝ}, 1 / 2 < σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0) ∧
      (GeneralizedRiemannHypothesisTarget → RiemannHypothesisTarget) ∧
      (∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}, (χ ≠ 1 ∨ s ≠ 1) → 1 ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0) ∧
      (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, χ.IsPrimitive → ∀ {s : ℂ}, 0 < s.re → s.re < 1 →
        (DirichletCharacter.LFunction χ s = 0 ↔ DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0))) ∧
    (rw4_global_rh_closed = false ∧ rw4_global_grh_closed = false) :=
  ⟨⟨fun {_} hH {_} hh hcut χZ => (cubicBSplineScaled_zeroTail_grh47b_bridge hH hh hcut χZ).2.2.2.1, cubicBSpline_integral_one_and_fourier_sinc4.2.2.2.2.1⟩,
   ⟨fun W L D hL hD hW => ⟨(ldlt_pos_real_and_posDef W L D hL hD hW).2.1, (ldltWeilFunctional_satisfies_weilContract W L D hL hD hW).1⟩,
     compactSupport_weil_trueContract_and_grh5_rh_bridge.1⟩,
   fun β γ hlo hhi => ⟨(freqModBSpline_quartet_height_invariant_excess β γ).2.1, (freqModBSpline_quartet_height_invariant_excess β γ).2.2.2 hlo hhi⟩,
   ⟨grh19b_flagship_all_deg_gorz_package, fun hpj hhyp => conditional_rh_of_jensen_hyperbolicity_bridge hpj hhyp⟩,
   ⟨fun hinert hsup => conditional_no_siegel_zero_of_split_prime_supply hinert hsup, completedXiAbsorber_noSiegelZero,
     fun hlo hhi => completedXiAbsorber_nonzero_on_real_critical_interval hlo hhi, grh_implies_riemannHypothesisTarget,
     fun {_} _ χ {_} hχs hs => dirichlet_LFunction_ne_zero_of_one_le_re χ hχs hs,
     fun {_} _ {_} hprim {_} h0 h1 => primitive_dirichlet_LFunction_zero_symm_one_sub hprim h0 h1⟩,
   ⟨rfl, rfl⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.WeilBSplineLDLTQuartetExcessAndGRHCapstoneBridge
