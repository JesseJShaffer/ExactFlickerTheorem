module

public import FlickerWaveform.PrimeFlicker_Definitions
public import FlickerWaveform.ExactSpeciesBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
public import RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge
public import RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Calculus.SmoothSeries

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators Real FourierTransform
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec primeDivisorSupport mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPhaseInt clockPhaseNat clockPeriod_pos clockPhaseInt_bounds
   clockPhaseNat_lt_period dvd_wave_iff_clock wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge (wavesetFlicker5MarkerPoly)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (mobiusUnitDiskU mobiusUnitInversion_criticalLine_iff_unitCircle)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  (isKPowerFree)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
  (kFreeLFunctionContinuation allK_absorber_strip_holomorphy_and_zero_isolation)
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
  (indexedRSC5_j_eq_zero_iff_B_eq_zero isGroup1PseudoSquare)
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge
  (eDepthExec_eq_factorization bigOmega_mul isGroup1PseudoSquare_iff_exists_sq_ge_two
   isSquarefree_iff_rsc_B_ell_zero)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  (shiftedGaussianConv gaussianToeplitzWeilKernel primePowerWeilSum)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
  (primePowerWeilSum_eq_vertical_contour_logDeriv_integral)

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

/-!
# SmoothFlicker WaveSet Poisson Bandpass & Analytic 5-Marker `Z_EFT` Smooth-Sphere Bridge

1. **Section 1 — WaveSet Pulse-Level Poisson Bandpass Smoothing (`waveset_pulse_and_bandpass_poisson_smoothing`):**
   Transforms `wavesetDepthPulse` (`D_{p,e}`) and `wavesetOrthogonalBand` (`H_{p,e} = p D_{p,e} - D_{p,e-1}`)
   via `Real.tsum_eq_tsum_fourier_of_rpow_decay`, cancelling DC (`k = 0`) and every `p ∣ k` harmonic when `p ⊥ A`.
2. **Section 2 — Analytic 5-Marker `zEFT5Marker` & Smooth-Sphere / Weil Bridge (`zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge`):**
   Weight-`1` prime derivative `∂_u Z_EFT|_{u=0} = ∑_{p ∤ W} χ(p) p^{-s}`, `W = 1` reconstitutions
   onto `LFunction χ s`, `LFunction (χ^2) (2s)`, and `kFreeLFunctionContinuation χ 2 s`, linked to `#085`
   `mobiusUnitDiskU` and `primePowerWeilSum_eq_vertical_contour_logDeriv_integral`.
-/

-- ============================================================================
-- SECTION 1: WAVESET PULSE-LEVEL POISSON BANDPASS SMOOTHING (`D_{p,e}` & `H_{p,e}`)
-- ============================================================================

/-- Orthogonal WaveSet depth band `H_{p,e}(A, t, r) = p D_{p,e}(A, t, r) - D_{p,e-1}(A, t, r)`. -/
def wavesetOrthogonalBand (A p e t r : ℕ) : ℤ :=
  if e = 0 then 0 else (p : ℤ) * wavesetDepthPulse A p e t r - wavesetDepthPulse A p (e - 1) t r

private lemma fourier_affine_comp {φ : ℝ → ℂ} {c d : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun u : ℝ => φ (c * u + d)) ξ =
      ((1 / c : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ * (d / c) : ℝ) : ℂ)) *
        𝓕 φ (ξ / c) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  have heq : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * φ (c * u + d)) =
      fun u : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * (d / c) : ℝ) : ℂ)) *
          (Complex.exp (((-2 * Real.pi * (c * u + d) * (ξ / c) : ℝ) : ℂ) * Complex.I) * φ (c * u + d)) := by
    funext u; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; field_simp [hc.ne']; ring
  rw [heq, MeasureTheory.integral_const_mul]
  have hshift :
      (∫ u : ℝ, Complex.exp (((-2 * Real.pi * (c * u + d) * (ξ / c) : ℝ) : ℂ) * Complex.I) *
        φ (c * u + d)) =
      ((1 / c : ℝ) : ℂ) * 𝓕 φ (ξ / c) := by
    let G : ℝ → ℂ := fun y =>
      Complex.exp (((-2 * Real.pi * y * (ξ / c) : ℝ) : ℂ) * Complex.I) * φ y
    have hmul : (∫ u : ℝ, G (c * u + d)) = ∫ u : ℝ, G (c * (u + d / c)) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; rw [show c * u + d = c * (u + d / c) by field_simp [hc.ne']]
    rw [hmul, integral_add_right_eq_self (fun u : ℝ => G (c * u)) (d / c),
      Measure.integral_comp_mul_left G c, abs_of_pos (inv_pos.mpr hc), Complex.real_smul, one_div]
    congr 1
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [G]
    rw [smul_eq_mul, mul_eq_mul_right_iff]
    left
    congr 1
  rw [hshift]; ring

private lemma tendsto_affine_cocompact {c d : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => c * u + d) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨((tendsto_id.const_mul_atBot hc).atBot_add tendsto_const_nhds).mono_right le_sup_left,
    ((tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds).mono_right le_sup_right⟩

private lemma isBigO_abs_affine_rpow {c d b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    (fun u : ℝ => |c * u + d| ^ (-b)) =O[cocompact ℝ] fun u : ℝ => |u| ^ (-b) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((c / 2) ^ (-b)) + 1, ?_⟩
  have hev : ∀ᶠ u : ℝ in cocompact ℝ, 2 * |d| / c + 1 ≤ |u| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨by filter_upwards [eventually_le_atBot (-(2 * |d| / c + 1))] with u hu
              exact (show 2 * |d| / c + 1 ≤ -u by linarith).trans (neg_le_abs u),
      by filter_upwards [eventually_ge_atTop (2 * |d| / c + 1)] with u hu
         exact hu.trans (le_abs_self u)⟩
  filter_upwards [hev] with u hu
  have hdc_nn : 0 ≤ 2 * |d| / c := by positivity
  have hu_pos : 0 < |u| := by linarith
  have h1 : (c / 2) * |u| ≤ |c * u + d| := by
    have hc_abs : |c * u| = c * |u| := by rw [abs_mul, abs_of_pos hc]
    have htri : c * |u| - |d| ≤ |c * u + d| := by
      have := abs_sub_abs_le_abs_sub (c * u) (-d); rw [sub_neg_eq_add, abs_neg, hc_abs] at this; exact this
    have hd_le : |d| ≤ (c / 2) * |u| := by
      have : 2 * |d| ≤ c * |u| := calc
        2 * |d| = c * (2 * |d| / c) := by field_simp [hc.ne']
        _ ≤ c * |u| := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith
    linarith
  have hhalf_pos : 0 < (c / 2) * |u| := by positivity
  have hrp : |c * u + d| ^ (-b) ≤ ((c / 2) * |u|) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hhalf_pos h1 (by linarith)
  have hmul : ((c / 2) * |u|) ^ (-b) = (c / 2) ^ (-b) * |u| ^ (-b) := Real.mul_rpow (by positivity) hu_pos.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc |c * u + d| ^ (-b) ≤ (c / 2) ^ (-b) * |u| ^ (-b) := hrp.trans_eq hmul
    _ ≤ ((c / 2) ^ (-b) + 1) * |u| ^ (-b) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma poisson_arith_prog_sum {φ : ℝ → ℂ} (hcont : Continuous φ)
    {b : ℝ} (hb : 1 < b)
    (hφ_dec : φ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b))
    (hF_dec : 𝓕 φ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b))
    (hsupp : ∀ y : ℝ, y ≤ 0 → φ y = 0)
    {L c₀ : ℕ} (hL : 1 ≤ L) (hc₀ : c₀ < L) {X : ℝ} (hX : 0 < X) :
    (∑' m : ℕ, φ (((L * m + c₀ : ℕ) : ℝ) / X)) =
      ((X / (L : ℝ) : ℝ) : ℂ) *
        ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((c₀ : ℝ) / (L : ℝ)) : ℝ)) *
          𝓕 φ ((k : ℝ) * X / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set c : ℝ := (L : ℝ) / X
  set d : ℝ := (c₀ : ℝ) / X
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let f : ℝ → ℂ := fun u => φ (c * u + d)
  have hf_cont : Continuous f := hcont.comp (by fun_prop)
  have hf_dec : f =O[cocompact ℝ] fun u : ℝ => |u| ^ (-b) :=
    (hφ_dec.comp_tendsto (tendsto_affine_cocompact hc_pos)).trans
      (isBigO_abs_affine_rpow hc_pos (zero_lt_one.trans hb).le)
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ =
      ((X / (L : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * ((c₀ : ℝ) / (L : ℝ)) : ℝ) : ℂ)) *
        𝓕 φ (ξ * X / (L : ℝ)) := fun ξ => by
    have hfa := fourier_affine_comp (φ := φ) (d := d) hc_pos ξ
    have hc1 : (1 / c : ℝ) = X / (L : ℝ) := by dsimp only [c]; field_simp [hX.ne', hL_pos.ne']
    have hdc : d / c = (c₀ : ℝ) / (L : ℝ) := by dsimp only [c, d]; field_simp [hX.ne', hL_pos.ne']
    have hxc : ξ / c = ξ * X / (L : ℝ) := by dsimp only [c]; field_simp [hX.ne', hL_pos.ne']
    simpa only [f, hc1, hdc, hxc] using hfa
  have hFf_dec : 𝓕 f =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b) := by
    have hnorm : (fun ξ : ℝ => 𝓕 f ξ) =O[cocompact ℝ] fun ξ : ℝ => 𝓕 φ (ξ * X / (L : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖((X / (L : ℝ) : ℝ) : ℂ)‖, Eventually.of_forall fun ξ => ?_⟩
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((ξ * ((c₀ : ℝ) / (L : ℝ)) : ℝ) : ℂ) =
          ((2 * Real.pi * (ξ * ((c₀ : ℝ) / (L : ℝ))) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      calc ‖𝓕 f ξ‖
          = ‖((X / (L : ℝ) : ℝ) : ℂ)‖ *
              (‖Complex.exp (2 * Real.pi * Complex.I * ((ξ * ((c₀ : ℝ) / (L : ℝ)) : ℝ) : ℂ))‖ *
              ‖𝓕 φ (ξ * X / (L : ℝ))‖) := by
            rw [hFf_eq ξ, norm_mul, norm_mul, mul_assoc]
        _ ≤ ‖((X / (L : ℝ) : ℝ) : ℂ)‖ * ‖𝓕 φ (ξ * X / (L : ℝ))‖ := by
            rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hlin : (fun ξ : ℝ => 𝓕 φ (ξ * X / (L : ℝ))) =O[cocompact ℝ]
        fun ξ : ℝ => |ξ * X / (L : ℝ)| ^ (-b) := by
      have ht : Tendsto (fun ξ : ℝ => ξ * (X / (L : ℝ))) (cocompact ℝ) (cocompact ℝ) :=
        (tendsto_affine_cocompact (d := 0) (div_pos hX hL_pos)).congr fun ξ => by ring
      exact (hF_dec.comp_tendsto ht).congr'
        (Eventually.of_forall fun ξ => by dsimp only [Function.comp_apply]; rw [mul_div_assoc])
        (Eventually.of_forall fun ξ => by dsimp only [Function.comp_apply]; rw [mul_div_assoc])
    have habs : (fun ξ : ℝ => |(X / (L : ℝ)) * ξ| ^ (-b)) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b) :=
      by simpa only [add_zero] using isBigO_abs_affine_rpow (d := 0) (div_pos hX hL_pos) (zero_lt_one.trans hb).le
    have hlin' : (fun ξ : ℝ => |ξ * X / (L : ℝ)| ^ (-b)) =O[cocompact ℝ] fun ξ : ℝ => |(X / (L : ℝ)) * ξ| ^ (-b) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => by
        rw [one_mul, show ξ * X / (L : ℝ) = (X / (L : ℝ)) * ξ by ring])
    exact hnorm.trans (hlin.trans (hlin'.trans habs))
  have hpoi := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont hb hf_dec hFf_dec 0
  simp only [zero_add] at hpoi
  have hLHS : (∑' m : ℤ, f m) = ∑' m : ℕ, φ (((L * m + c₀ : ℕ) : ℝ) / X) := by
    let fZ : ℤ → ℂ := fun m => f (m : ℝ)
    have hf_nat : ∀ m : ℕ, fZ (m : ℤ) = φ (((L * m + c₀ : ℕ) : ℝ) / X) := fun m => by
      dsimp only [fZ, f, c, d]; congr 1; push_cast; ring
    symm; rw [tsum_congr (fun m => (hf_nat m).symm)]
    exact Int.ofNat_injective.tsum_eq (f := fZ) fun z hz => by
      rw [Function.mem_support] at hz
      by_contra hlt; apply hz
      have hz_neg : z < 0 := not_le.mp fun hge => hlt ⟨z.toNat, Int.toNat_of_nonneg hge⟩
      have hz_le : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz_neg
      have hc0_le : (c₀ : ℝ) ≤ (L : ℝ) - 1 := by exact_mod_cast Nat.le_sub_one_of_lt hc₀
      have harg_le : c * (z : ℝ) + d ≤ 0 := by
        have hcd : c * (z : ℝ) + d = ((L : ℝ) * (z : ℝ) + (c₀ : ℝ)) / X := by
          dsimp only [c, d]; ring
        rw [hcd, div_nonpos_iff]; right; exact ⟨by nlinarith, hX.le⟩
      exact hsupp _ harg_le
  have hRHS : (∑' k : ℤ, 𝓕 f k * fourier k ((0 : ℝ) : UnitAddCircle)) =
      ((X / (L : ℝ) : ℝ) : ℂ) *
        ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((c₀ : ℝ) / (L : ℝ)) : ℝ)) *
          𝓕 φ ((k : ℝ) * X / (L : ℝ)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
    have hfk0 : fourier k ((0 : ℝ) : UnitAddCircle) = 1 := by rw [fourier_coe_apply]; simp
    rw [hfk0, mul_one, hFf_eq k, mul_assoc]
  rw [← hLHS, hpoi]; exact hRHS

private lemma fourier_rpow_summable {φ : ℝ → ℂ} {b : ℝ} (hb : 1 < b)
    (hF_dec : 𝓕 φ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b))
    {s : ℝ} (hs : 0 < s) :
    Summable fun k : ℤ => ‖𝓕 φ ((k : ℝ) * s)‖ := by
  have ht : Tendsto (fun ξ : ℝ => ξ * s) (cocompact ℝ) (cocompact ℝ) :=
    (tendsto_affine_cocompact (d := 0) hs).congr fun ξ => by ring
  have hdec1 : (fun ξ : ℝ => 𝓕 φ (ξ * s)) =O[cocompact ℝ] fun ξ : ℝ => |ξ * s| ^ (-b) := hF_dec.comp_tendsto ht
  have hdec2 : (fun ξ : ℝ => |s * ξ| ^ (-b)) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b) := by
    simpa only [add_zero] using isBigO_abs_affine_rpow (d := 0) hs (zero_lt_one.trans hb).le
  have hmulc : (fun ξ : ℝ => |ξ * s| ^ (-b)) = (fun ξ : ℝ => |s * ξ| ^ (-b)) :=
    funext fun ξ => by rw [mul_comm]
  have hdec : (fun ξ : ℝ => 𝓕 φ (ξ * s)) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b) :=
    hdec1.trans (hmulc ▸ hdec2)
  exact summable_of_isBigO (Real.summable_abs_int_rpow hb) (hdec.norm_left.comp_tendsto Int.tendsto_coe_cofinite)

/-- **WaveSet Pulse & Bandpass Poisson Smoothing Theorem (`SmoothFlicker.pdf` p. 48):** -/
theorem waveset_pulse_and_bandpass_poisson_smoothing
    {A p e r : ℕ} (hA : 1 ≤ A) (hp : 2 ≤ p) (he : 1 ≤ e) (hr : r < A) {X : ℝ} (hX : 0 < X)
    {φ : ℝ → ℂ} (hcont : Continuous φ) {b : ℝ} (hb : 1 < b)
    (hφ_dec : φ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b))
    (hF_dec : 𝓕 φ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b))
    (hsupp : ∀ y : ℝ, y ≤ 0 → φ y = 0) :
    (let g := A.gcd (p ^ e)
     let T := clockPeriod A (p ^ e)
     let L := A * T
     let β := clockPhaseNat A (p ^ e) (r : ℤ)
     ∑' t : ℕ, (wavesetDepthPulse A p e t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) =
       if g ∣ r then
         ((X / (L : ℝ) : ℝ) : ℂ) *
           ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * β + r : ℕ) : ℝ) / (L : ℝ)) : ℝ)) *
             𝓕 φ ((k : ℝ) * X / (L : ℝ))
       else 0) ∧
    (Nat.Coprime p A →
      let β := clockPhaseNat A (p ^ e) (r : ℤ)
      ∑' t : ℕ, (wavesetOrthogonalBand A p e t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) =
        ((X / ((A * p ^ (e - 1) : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' k : ℤ,
            if (p : ℤ) ∣ k then 0 else
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * β + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) *
                𝓕 φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ))) := by
  have hp_pos : 0 < p := by linarith
  have hD_eval : ∀ (d : ℕ), (ed : ℕ) →
      (let g := A.gcd (p ^ ed)
       let T := clockPeriod A (p ^ ed)
       let L := A * T
       let β := clockPhaseNat A (p ^ ed) (r : ℤ)
       ∑' t : ℕ, (wavesetDepthPulse A p ed t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) =
         if g ∣ r then
           ((X / (L : ℝ) : ℝ) : ℂ) *
             ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * β + r : ℕ) : ℝ) / (L : ℝ)) : ℝ)) *
               𝓕 φ ((k : ℝ) * X / (L : ℝ))
         else 0) := fun _ ed => by
    dsimp only
    set g := A.gcd (p ^ ed)
    set T := clockPeriod A (p ^ ed)
    set L := A * T
    set β := clockPhaseNat A (p ^ ed) (r : ℤ)
    have hped_pos : 0 < p ^ ed := pow_pos hp_pos ed
    have hT_pos : 0 < T := clockPeriod_pos hped_pos
    have hL_pos : 1 ≤ L := Nat.mul_pos hA hT_pos
    have hβ_lt : β < T := clockPhaseNat_lt_period (r : ℤ) hped_pos
    have hc₀_lt : A * β + r < L := by
      have h1 : A * β + r < A * β + A := Nat.add_lt_add_left hr _
      have h2 : A * β + A = A * (β + 1) := by ring
      exact h1.trans_le (h2.symm ▸ Nat.mul_le_mul_left A hβ_lt)
    have hpulse_iff : ∀ t : ℕ, wavesetDepthPulse A p ed t r =
        if g ∣ r ∧ ∃ m : ℕ, t = T * m + β then 1 else 0 := fun t => by
      rw [wavesetDepthPulse_eq_dvd_indicator hp_pos]
      have hiff : p ^ ed ∣ A * t + r ↔ g ∣ r ∧ ∃ m : ℕ, t = T * m + β := by
        have hz : ((A * t + r : ℕ) : ℤ) = (A : ℤ) * (t : ℤ) + (r : ℤ) := by push_cast; rfl
        rw [← Int.natCast_dvd_natCast, hz, dvd_wave_iff_clock (t : ℤ) (r : ℤ) hped_pos,
          Int.natCast_dvd_natCast]
        refine and_congr_right fun _ => ?_
        have hβ_cast : (β : ℤ) = clockPhaseInt A (p ^ ed) (r : ℤ) :=
          Int.toNat_of_nonneg (clockPhaseInt_bounds (r : ℤ) hped_pos).1
        rw [← hβ_cast]
        constructor
        · intro hm
          have hmod_le : t % T = β := by
            have h1 : (t : ℤ) % (T : ℤ) = (β : ℤ) % (T : ℤ) := hm
            have h2 : (β : ℤ) % (T : ℤ) = (β : ℤ) :=
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hβ_lt)
            rw [h2, ← Int.natCast_mod] at h1
            exact Int.ofNat.inj h1
          refine ⟨t / T, ?_⟩
          have hdm := Nat.div_add_mod t T
          linarith
        · rintro ⟨m, rfl⟩
          change ((T * m + β : ℕ) : ℤ) % (T : ℤ) = (β : ℤ) % (T : ℤ)
          rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mul_add_mod]
      by_cases hcond : g ∣ r ∧ ∃ m : ℕ, t = T * m + β
      · rw [ite_true_of (hiff.mpr hcond), ite_true_of hcond]
      · rw [ite_false_of (fun hd => hcond (hiff.mp hd)), ite_false_of hcond]
    by_cases hgr : g ∣ r
    · rw [ite_true_of hgr]
      have hcongr : (∑' t : ℕ, (wavesetDepthPulse A p ed t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X)) =
          ∑' m : ℕ, φ (((L * m + (A * β + r) : ℕ) : ℝ) / X) := by
        have hinj : Function.Injective (fun m : ℕ => T * m + β) := fun m₁ m₂ h =>
          Nat.mul_left_cancel hT_pos (Nat.add_right_cancel h)
        let Fpulse : ℕ → ℂ := fun t => (wavesetDepthPulse A p ed t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X)
        symm
        have h1 : (∑' m : ℕ, φ (((L * m + (A * β + r) : ℕ) : ℝ) / X)) =
            ∑' m : ℕ, Fpulse (T * m + β) := by
          refine tsum_congr fun m => ?_
          dsimp only [Fpulse]; rw [hpulse_iff, ite_true_of ⟨hgr, m, rfl⟩, Int.cast_one, one_mul]
          congr 2; dsimp only [L]; push_cast; ring
        rw [h1]
        exact hinj.tsum_eq (f := Fpulse) fun t ht => by
          rw [Function.mem_support] at ht
          by_cases hcond : g ∣ r ∧ ∃ m : ℕ, t = T * m + β
          · exact ⟨hcond.2.choose, hcond.2.choose_spec.symm⟩
          · exfalso; apply ht
            dsimp only [Fpulse]
            rw [hpulse_iff, ite_false_of hcond, Int.cast_zero, zero_mul]
      rw [hcongr]
      exact poisson_arith_prog_sum hcont hb hφ_dec hF_dec hsupp hL_pos hc₀_lt hX
    · rw [ite_false_of hgr]
      have h0 : ∀ t : ℕ, (wavesetDepthPulse A p ed t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) = 0 := fun t => by
        rw [hpulse_iff, ite_false_of (fun h => hgr h.1), Int.cast_zero, zero_mul]
      rw [tsum_congr h0, tsum_zero]
  refine ⟨hD_eval p e, fun hcop => ?_⟩
  have he0 : e ≠ 0 := Nat.ne_of_gt he
  have hband : ∀ t : ℕ,
      (wavesetOrthogonalBand A p e t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) =
      (p : ℂ) * ((wavesetDepthPulse A p e t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X)) -
        ((wavesetDepthPulse A p (e - 1) t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X)) := fun t => by
    unfold wavesetOrthogonalBand; rw [ite_false_of he0]; push_cast; ring
  have hsum_phi : ∀ (ed : ℕ), Summable fun t : ℕ =>
      (wavesetDepthPulse A p ed t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) := fun ed => by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hdiv : Tendsto (fun t : ℝ => (t * (A : ℝ) + (r : ℝ)) / X) (cocompact ℝ) (cocompact ℝ) :=
      (tendsto_affine_cocompact (d := (r : ℝ) / X) (div_pos hA_pos hX)).congr fun t => by ring
    have hO1 : (fun t : ℝ => φ ((t * (A : ℝ) + (r : ℝ)) / X)) =O[cocompact ℝ]
        fun t : ℝ => |(A : ℝ) / X * t + (r : ℝ) / X| ^ (-b) :=
      (hφ_dec.comp_tendsto hdiv).congr' EventuallyEq.rfl
        (Eventually.of_forall fun t => by dsimp only [Function.comp_apply]; rw [show (t * (A : ℝ) + (r : ℝ)) / X = (A : ℝ) / X * t + (r : ℝ) / X by ring])
    have hO2 : (fun t : ℝ => |(A : ℝ) / X * t + (r : ℝ) / X| ^ (-b)) =O[cocompact ℝ]
        fun t : ℝ => |t| ^ (-b) :=
      isBigO_abs_affine_rpow (div_pos hA_pos hX) (zero_lt_one.trans hb).le
    have hOnat : Summable fun t : ℕ => φ (((A * t + r : ℕ) : ℝ) / X) := by
      have hZ := summable_of_isBigO (Real.summable_abs_int_rpow hb)
        ((hO1.trans hO2).comp_tendsto Int.tendsto_coe_cofinite)
      refine (hZ.comp_injective Int.ofNat_injective).congr fun t => ?_
      dsimp only [Function.comp_apply]; congr 1; rw [Int.ofNat_eq_natCast]; push_cast; ring
    refine hOnat.norm.of_norm_bounded fun t => ?_
    rw [wavesetDepthPulse_eq_dvd_indicator hp_pos, norm_mul]
    split_ifs <;> simp
  simp_rw [hband]
  rw [((hsum_phi e).mul_left (p : ℂ)).tsum_sub (hsum_phi (e - 1)), tsum_mul_left,
    hD_eval p e, hD_eval p (e - 1)]
  have hgcd_eq : ∀ ed : ℕ, A.gcd (p ^ ed) = 1 := fun ed => (hcop.pow_left ed).symm
  have hT_eq : ∀ ed : ℕ, clockPeriod A (p ^ ed) = p ^ ed := fun ed => by
    unfold clockPeriod; rw [hgcd_eq ed, Nat.div_one]
  rw [hgcd_eq e, hgcd_eq (e - 1), hT_eq e, hT_eq (e - 1)]
  simp only [Nat.one_dvd, ↓reduceIte]
  set βe := clockPhaseNat A (p ^ e) (r : ℤ)
  set βm := clockPhaseNat A (p ^ (e - 1)) (r : ℤ)
  have hpe_pos : 0 < p ^ e := pow_pos hp_pos e
  have hpm_pos : 0 < p ^ (e - 1) := pow_pos hp_pos (e - 1)
  have hpe_eq : p ^ e = p * p ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hL_pos_e : (0 : ℝ) < ((A * p ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hA hpe_pos
  have hL_pos_m : (0 : ℝ) < ((A * p ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hA hpm_pos
  have hdiv_e : ((p ^ e : ℕ) : ℤ) ∣ (A : ℤ) * (βe : ℤ) + (r : ℤ) := by
    rw [dvd_wave_iff_clock (βe : ℤ) (r : ℤ) hpe_pos]
    exact ⟨by rw [hgcd_eq e]; exact one_dvd _,
      by rw [show (βe : ℤ) = clockPhaseInt A (p ^ e) (r : ℤ) from
           Int.toNat_of_nonneg (clockPhaseInt_bounds (r : ℤ) hpe_pos).1]⟩
  have hdiv_m : ((p ^ (e - 1) : ℕ) : ℤ) ∣ (A : ℤ) * (βm : ℤ) + (r : ℤ) := by
    rw [dvd_wave_iff_clock (βm : ℤ) (r : ℤ) hpm_pos]
    exact ⟨by rw [hgcd_eq (e - 1)]; exact one_dvd _,
      by rw [show (βm : ℤ) = clockPhaseInt A (p ^ (e - 1)) (r : ℤ) from
           Int.toNat_of_nonneg (clockPhaseInt_bounds (r : ℤ) hpm_pos).1]⟩
  have hphase_compat : ∀ j : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (((p * j : ℤ) : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * (((A * βm + r : ℕ) : ℝ) / ((A * p ^ (e - 1) : ℕ) : ℝ)) : ℝ)) := by
    intro j
    have hpm_dvd_e : ((p ^ (e - 1) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast (hpe_eq ▸ dvd_mul_left (p ^ (e - 1)) p)
    have hdiff_pm : ((p ^ (e - 1) : ℕ) : ℤ) ∣ (A : ℤ) * ((βe : ℤ) - (βm : ℤ)) := by
      have := Int.dvd_sub (hpm_dvd_e.trans hdiv_e) hdiv_m; convert this using 1; ring
    have hcop_pm : IsCoprime ((p ^ (e - 1) : ℕ) : ℤ) (A : ℤ) := by exact_mod_cast (hcop.pow_left (e - 1))
    obtain ⟨q, hq⟩ := hcop_pm.dvd_of_dvd_mul_left hdiff_pm
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨j * q, ?_⟩
    have hqr : ((βe : ℝ) - (βm : ℝ)) = (q : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hq; push_cast at this ⊢; linarith
    have hpR : ((p ^ e : ℕ) : ℝ) = (p : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast hpe_eq
    have hdiv_diff :
        ((j : ℝ) * (p : ℝ) * ((A : ℝ) * (βe : ℝ) + (r : ℝ)) / ((A : ℝ) * ((p : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ))) -
         (j : ℝ) * ((A : ℝ) * (βm : ℝ) + (r : ℝ)) / ((A : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ))) = (j : ℝ) * (q : ℝ) := by
      have hne1 : (p : ℝ) ≠ 0 := by positivity
      have hne2 : ((p ^ (e - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : (A : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      linear_combination (j : ℝ) * (A : ℝ) * hqr
    have hdivC := congrArg Complex.ofReal hdiv_diff
    push_cast [hpR] at hdivC ⊢
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hdivC
  have hsum_e : Summable fun k : ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) *
        𝓕 φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ)) := by
    refine Summable.of_norm_bounded (fourier_rpow_summable hb hF_dec (div_pos hX hL_pos_e)) fun k => ?_
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ) =
        ((2 * Real.pi * ((k : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [mul_div_assoc]; exact le_rfl
  have hfold_p :
      (∑' j : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * (((A * βm + r : ℕ) : ℝ) / ((A * p ^ (e - 1) : ℕ) : ℝ)) : ℝ)) *
        𝓕 φ ((j : ℝ) * X / ((A * p ^ (e - 1) : ℕ) : ℝ))) =
      ∑' k : ℤ, if (p : ℤ) ∣ k then
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) *
          𝓕 φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ))
      else 0 := by
    have hinj : Function.Injective (fun j : ℤ => (p : ℤ) * j) := fun j₁ j₂ h =>
      Int.eq_of_mul_eq_mul_left (by exact_mod_cast hp_pos.ne') h
    let Fband : ℤ → ℂ := fun k =>
      if (p : ℤ) ∣ k then
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) *
          𝓕 φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ))
      else 0
    have hcongr : (∑' j : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * (((A * βm + r : ℕ) : ℝ) / ((A * p ^ (e - 1) : ℕ) : ℝ)) : ℝ)) *
        𝓕 φ ((j : ℝ) * X / ((A * p ^ (e - 1) : ℕ) : ℝ))) =
        ∑' j : ℤ, Fband ((p : ℤ) * j) := by
      refine tsum_congr fun j => ?_
      dsimp only [Fband]
      rw [ite_true_of (dvd_mul_right (p : ℤ) j), hphase_compat j]
      have hpR : ((A * p ^ e : ℕ) : ℝ) = (A : ℝ) * (p : ℝ) * ((p : ℝ) ^ (e - 1)) := by
        rw [hpe_eq]; push_cast; ring
      have harg : ((p * j : ℤ) : ℝ) * X / ((A * p ^ e : ℕ) : ℝ) = (j : ℝ) * X / ((A * p ^ (e - 1) : ℕ) : ℝ) := by
        have hpm_ne : (p : ℝ) ^ (e - 1) ≠ 0 := by positivity
        rw [hpR]; push_cast; field_simp [(show (p : ℝ) ≠ 0 by positivity), hpm_ne, (show (A : ℝ) ≠ 0 by positivity)]
      rw [harg]
    rw [hcongr]
    exact hinj.tsum_eq (f := Fband) fun k hk => by
      rw [Function.mem_support] at hk
      dsimp only [Fband] at hk
      by_cases hd : (p : ℤ) ∣ k
      · obtain ⟨j, rfl⟩ := hd; exact ⟨j, rfl⟩
      · exfalso; exact hk (ite_false_of hd)
  have hsum_e_filter : Summable fun k : ℤ =>
      if (p : ℤ) ∣ k then
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * βe + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) *
          𝓕 φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ))
      else 0 := Summable.of_norm_bounded hsum_e.norm fun k => by split_ifs <;> simp
  have hpref : (p : ℂ) * ((X / ((A * p ^ e : ℕ) : ℝ) : ℝ) : ℂ) =
      ((X / ((A * p ^ (e - 1) : ℕ) : ℝ) : ℝ) : ℂ) := by
    suffices hR : (p : ℝ) * (X / ((A * p ^ e : ℕ) : ℝ)) = X / ((A * p ^ (e - 1) : ℕ) : ℝ) by
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using congrArg Complex.ofReal hR
    have hpR : ((A * p ^ e : ℕ) : ℝ) = (A : ℝ) * (p : ℝ) * ((p : ℝ) ^ (e - 1)) := by
      rw [hpe_eq]; push_cast; ring
    have hpm_ne : (p : ℝ) ^ (e - 1) ≠ 0 := by positivity
    rw [hpR]; push_cast; field_simp [(show (p : ℝ) ≠ 0 by positivity), hpm_ne, (show (A : ℝ) ≠ 0 by positivity)]
  rw [← mul_assoc (p : ℂ), hpref, hfold_p, ← mul_sub, ← hsum_e.tsum_sub hsum_e_filter]
  congr 1; refine tsum_congr fun k => ?_; by_cases hpk : (p : ℤ) ∣ k <;> simp [hpk]

-- ============================================================================
-- SECTION 2: ANALYTIC 5-MARKER `Z_EFT`, `W = 1` RECONSTITUTION & WEIL SPHERE
-- ============================================================================

/-- Assignment of the five analytic markers `(u, v₀, w, h, a)` onto `Fin 5 → ℂ`. -/
def fiveMarkerAssignment (u v₀ w h a : ℂ) : Fin 5 → ℂ
  | 0 => u
  | 1 => v₀
  | 2 => w
  | 3 => h
  | 4 => a

/-- Analytic 5-marker generating function `Z_EFT(s; χ; W; u, v₀, w, h, a)`. -/
noncomputable def zEFT5Marker {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (W : ℕ)
    (s u v₀ w h a : ℂ) : ℂ :=
  ∑' n : ℕ,
    if 1 ≤ n ∧ Nat.Coprime n W then
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fiveMarkerAssignment u v₀ w h a)
        (wavesetFlicker5MarkerPoly 1 n 0) *
        χ (n : ZMod N) * ((n : ℂ) ^ (-s))
    else 0

private lemma nat_mul_half_pow_le_two (k : ℕ) :
    (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) ≤ 2 := by
  have hpow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih =>
      calc m + 1 + 1 ≤ 2 * (m + 1) := by linarith
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by ring
  rcases k with _ | m
  · norm_num
  · have hm : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow m
    rw [Nat.succ_sub_one, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith

private lemma prime_iff_one_le_and_rsc_prime {n : ℕ} :
    Nat.Prime n ↔
      1 ≤ n ∧ (indexedRSC5Of n).k = 1 ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0 := by
  constructor
  · intro hp
    have hn1 : 1 ≤ n := hp.one_le
    have hsupp : primeDivisorSupport n = {n} := by
      ext q; rw [mem_primeDivisorSupport_iff hn1, Finset.mem_singleton]
      exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hd,
        fun hq => ⟨hq ▸ hp, hq ▸ dvd_refl n⟩⟩
    have hen : eDepthExec n n = 1 := by rw [eDepthExec_eq_factorization hn1 hp, hp.factorization_self]
    have hl1 : ExactSpecies.PrimeEX.PrimeExDefinitions.linExp 1 = 1 := rfl
    have hc1 : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp 1 = 0 := rfl
    have hs1 : ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd 1 = 0 := rfl
    have hcons := indexedRSC5_omega_and_bigOmega_conservation hn1
    have hj0 : (indexedRSC5Of n).j0 = 0 := by
      rw [hcons.2.2.1]
      have hj : (indexedRSC5Of n).j = 0 := by
        dsimp only [indexedRSC5Of]; change (∑ p ∈ primeDivisorSupport n, _) = 0
        rw [hsupp, Finset.sum_singleton, hen, hs1]
      rw [hj, Nat.zero_sub]
    refine ⟨hn1, ?_, hj0, ?_⟩ <;>
    · dsimp only [indexedRSC5Of]; change (∑ p ∈ primeDivisorSupport n, _) = _; rw [hsupp, Finset.sum_singleton, hen]; rfl
  · rintro ⟨hn1, hk1, hj0, hl0⟩
    have hcons := indexedRSC5_omega_and_bigOmega_conservation hn1
    have hs0 : (indexedRSC5Of n).s = 0 := Nat.eq_zero_of_le_zero (hl0 ▸ hcons.2.1)
    have hj : (indexedRSC5Of n).j = 0 := by
      have h := hcons.2.2.1; rw [hj0, hs0, Nat.sub_zero] at h; exact h.symm
    have hB0 : (indexedRSC5Of n).B = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero n).mp hj
    have hΩ1 : bigOmega n = 1 := by rw [← hcons.2.2.2.2.2.2, hk1, hB0, hl0]
    have hn_ne1 : n ≠ 1 := fun h1 => by
      subst h1
      have he : primeDivisorSupport 1 = ∅ := by ext q; unfold primeDivisorSupport; simp
      have h0 : bigOmega 1 = 0 := by unfold bigOmega; rw [he, Finset.sum_empty]
      linarith
    have hmin_pr : Nat.Prime n.minFac := Nat.minFac_prime hn_ne1
    have hfac := Nat.minFac_dvd n
    have hndiv : n = n.minFac := by
      by_contra hne
      have hpos : 1 ≤ n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn1 hfac) hmin_pr.pos
      have hne1 : n / n.minFac ≠ 1 := fun h1 => hne (by
        have := Nat.div_mul_cancel hfac; rw [h1, one_mul] at this; exact this.symm)
      have hsplit : bigOmega n = bigOmega n.minFac + bigOmega (n / n.minFac) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hfac]; exact bigOmega_mul hmin_pr.one_le hpos
      have h1a : 1 ≤ bigOmega n.minFac := by
        have hm := (mem_primeDivisorSupport_iff hmin_pr.one_le).mpr ⟨hmin_pr, dvd_refl _⟩
        have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (eDepthExec n.minFac x)) hm
        have he1 : eDepthExec n.minFac n.minFac = 1 := by
          rw [eDepthExec_eq_factorization hmin_pr.one_le hmin_pr, hmin_pr.factorization_self]
        unfold bigOmega; linarith
      have h1b : 1 ≤ bigOmega (n / n.minFac) := by
        set r := (n / n.minFac).minFac
        have hr := Nat.minFac_prime hne1
        have hrd := Nat.minFac_dvd (n / n.minFac)
        have hm := (mem_primeDivisorSupport_iff hpos).mpr ⟨hr, hrd⟩
        have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (eDepthExec (n / n.minFac) x)) hm
        have he1 : 1 ≤ eDepthExec (n / n.minFac) r := by
          rw [eDepthExec_eq_factorization hpos hr]; exact hr.factorization_pos_of_dvd (Nat.ne_of_gt hpos) hrd
        unfold bigOmega; linarith
      linarith
    exact hndiv ▸ hmin_pr

/-- **Analytic 5-Marker `Z_EFT` Derivative, `W = 1` Reconstitutions, `#085` Sphere & Weil Contour Bridge:** -/
theorem zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (W : ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun u : ℂ => zEFT5Marker χ W s u 0 0 1 1)
      (∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then χ (p : ZMod N) * ((p : ℂ) ^ (-s)) else 0) 0 ∧
    zEFT5Marker χ 1 s 1 1 1 1 1 = DirichletCharacter.LFunction χ s ∧
    zEFT5Marker χ 1 s 0 1 0 1 1 = DirichletCharacter.LFunction (χ ^ 2) (2 * s) ∧
    zEFT5Marker χ 1 s 1 0 0 1 1 = kFreeLFunctionContinuation χ 2 s ∧
    (∀ z : ℂ, z ≠ 0 → (‖mobiusUnitDiskU z‖ < 1 ↔ (1 / 2 : ℝ) < z.re)) ∧
    ‖mobiusUnitDiskU s‖ < 1 ∧
    (∀ {ι : Type} (S : Finset ι) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) {σ : ℝ}, 1 < σ →
      primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv S α t₀ x c) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ,
            (deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) *
                gaussianToeplitzWeilKernel S α t₀ x c (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
             deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) *
                gaussianToeplitzWeilKernel S α t₀ x c (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))))) := by
  have hs0 : s ≠ 0 := fun h0 => by subst h0; norm_num at hs
  have hs_nre : ∀ n : ℕ, 1 ≤ n → ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := fun n hn => by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  have hrpow_sum : Summable fun n : ℕ => (n : ℝ) ^ (-s.re) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div, one_div]
  have hu_sum : Summable fun n : ℕ => 2 * (n : ℝ) ^ (-s.re) := hrpow_sum.mul_left 2
  have heval_u : ∀ n : ℕ, ∀ u : ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fiveMarkerAssignment u 0 0 1 1)
        (wavesetFlicker5MarkerPoly 1 n 0) =
      if (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0 then u ^ (indexedRSC5Of n).k else 0 := fun n u => by
    simp only [wavesetFlicker5MarkerPoly, one_mul, add_zero, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, fiveMarkerAssignment]
    by_cases hj0 : (indexedRSC5Of n).j0 = 0 <;> by_cases hl0 : (indexedRSC5Of n).ell = 0 <;>
      simp [hj0, hl0]
  let g : ℕ → ℂ → ℂ := fun n u =>
    if 1 ≤ n ∧ Nat.Coprime n W then
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fiveMarkerAssignment u 0 0 1 1)
        (wavesetFlicker5MarkerPoly 1 n 0) * χ (n : ZMod N) * ((n : ℂ) ^ (-s))
    else 0
  let g' : ℕ → ℂ → ℂ := fun n u =>
    if 1 ≤ n ∧ Nat.Coprime n W ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0 then
      ((indexedRSC5Of n).k : ℂ) * u ^ ((indexedRSC5Of n).k - 1) * χ (n : ZMod N) * ((n : ℂ) ^ (-s))
    else 0
  have hderiv : HasDerivAt (fun u : ℂ => zEFT5Marker χ W s u 0 0 1 1)
      (∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then χ (p : ZMod N) * ((p : ℂ) ^ (-s)) else 0) 0 := by
    have hts : (∑' n : ℕ, g' n 0) =
        ∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then χ (p : ZMod N) * ((p : ℂ) ^ (-s)) else 0 := by
      refine tsum_congr fun n => ?_
      dsimp only [g']
      by_cases hpW : Nat.Prime n ∧ Nat.Coprime n W
      · have hpr := prime_iff_one_le_and_rsc_prime.mp hpW.1
        rw [ite_true_of ⟨hpr.1, hpW.2, hpr.2.2.1, hpr.2.2.2⟩, ite_true_of hpW, hpr.2.1]
        simp
      · by_cases hcond : 1 ≤ n ∧ Nat.Coprime n W ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0
        · rw [ite_true_of hcond, ite_false_of hpW]
          have hkne1 : (indexedRSC5Of n).k ≠ 1 := fun hk1 =>
            hpW ⟨prime_iff_one_le_and_rsc_prime.mpr ⟨hcond.1, hk1, hcond.2.2.1, hcond.2.2.2⟩, hcond.2.1⟩
          rcases hk_eq : (indexedRSC5Of n).k with _ | _ | m
          · simp
          · exact absurd hk_eq hkne1
          · simp [pow_succ]
        · rw [ite_false_of hcond, ite_false_of hpW]
    rw [← hts]
    refine hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
      (fun n y _ => ?_) (fun n y hy => ?_) (Metric.mem_ball_self (by norm_num)) ?_ (Metric.mem_ball_self (by norm_num))
    · dsimp only [g, g']
      by_cases h1W : 1 ≤ n ∧ Nat.Coprime n W
      · simp_rw [ite_true_of h1W, heval_u n]
        by_cases hje : (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0
        · simp_rw [ite_true_of hje,
            ite_true_of (P := 1 ≤ n ∧ Nat.Coprime n W ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0)
              ⟨h1W.1, h1W.2, hje.1, hje.2⟩]
          simpa only [mul_assoc] using ((hasDerivAt_pow (indexedRSC5Of n).k y).mul_const
            (χ (n : ZMod N) * ((n : ℂ) ^ (-s))))
        · simp_rw [ite_false_of hje,
            ite_false_of (P := 1 ≤ n ∧ Nat.Coprime n W ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0)
              (fun h => hje ⟨h.2.2.1, h.2.2.2⟩)]
          simpa using hasDerivAt_const y (0 : ℂ)
      · simp_rw [ite_false_of h1W,
          ite_false_of (P := 1 ≤ n ∧ Nat.Coprime n W ∧ (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0)
            (fun h => h1W ⟨h.1, h.2.1⟩)]
        exact hasDerivAt_const y 0
    · dsimp only [g']
      split_ifs with hc
      · have hy_lt : ‖y‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hy).le
        rw [norm_mul, norm_mul, norm_mul, norm_pow, hs_nre n hc.1]
        have h1 : ‖((indexedRSC5Of n).k : ℂ)‖ * ‖y‖ ^ ((indexedRSC5Of n).k - 1) ≤ 2 := by
          rw [Complex.norm_natCast]
          calc ((indexedRSC5Of n).k : ℝ) * ‖y‖ ^ ((indexedRSC5Of n).k - 1)
              ≤ ((indexedRSC5Of n).k : ℝ) * (1 / 2 : ℝ) ^ ((indexedRSC5Of n).k - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_lt _) (Nat.cast_nonneg _)
            _ ≤ 2 := nat_mul_half_pow_le_two _
        calc ‖((indexedRSC5Of n).k : ℂ)‖ * ‖y‖ ^ ((indexedRSC5Of n).k - 1) * ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-s.re)
            ≤ 2 * 1 * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 (DirichletCharacter.norm_le_one χ _)
                (norm_nonneg _) (by positivity)) (by positivity)
          _ = 2 * (n : ℝ) ^ (-s.re) := by ring
      · rw [norm_zero]; positivity
    · refine hrpow_sum.of_norm_bounded fun n => ?_
      change ‖g n 0‖ ≤ (n : ℝ) ^ (-s.re)
      dsimp only [g]
      split_ifs with hc
      · rw [heval_u n 0]
        by_cases hje : (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0
        · rw [ite_true_of hje, norm_mul, norm_mul, hs_nre n hc.1, norm_pow, norm_zero]
          have h0k : (0 : ℝ) ^ (indexedRSC5Of n).k ≤ 1 := by
            rcases (indexedRSC5Of n).k with _ | m <;> simp [pow_succ]
          calc (0 : ℝ) ^ (indexedRSC5Of n).k * ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-s.re)
              ≤ 1 * 1 * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h0k (DirichletCharacter.norm_le_one χ _)
                  (norm_nonneg _) zero_le_one) (by positivity)
            _ = (n : ℝ) ^ (-s.re) := by ring
        · rw [ite_false_of hje]; simp; positivity
      · simp; positivity
  have hterm_cpow : ∀ n : ℕ, 1 ≤ n →
      χ (n : ZMod N) * ((n : ℂ) ^ (-s)) = LSeries.term (fun m => χ (m : ZMod N)) s n := fun n hn => by
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [LSeries.term, hn0, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv]
  have h11111 : zEFT5Marker χ 1 s 1 1 1 1 1 = DirichletCharacter.LFunction χ s := by
    unfold zEFT5Marker
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [LSeries.term]
    · rw [ite_true_of ⟨hn1, Nat.coprime_one_right n⟩, wavesetFlicker5MarkerPoly]
      simp only [one_mul, add_zero, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X, fiveMarkerAssignment, one_pow, mul_one]
      exact hterm_cpow n hn1
  have h2s : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith
  have h01011 : zEFT5Marker χ 1 s 0 1 0 1 1 = DirichletCharacter.LFunction (χ ^ 2) (2 * s) := by
    have hL2 : DirichletCharacter.LFunction (χ ^ 2) (2 * s) =
        ∑' T : ℕ, if 1 ≤ T then χ ((T ^ 2 : ℕ) : ZMod N) * (((T ^ 2 : ℕ) : ℂ) ^ (-s)) else 0 := by
      rw [DirichletCharacter.LFunction_eq_LSeries (χ ^ 2) h2s, LSeries]
      refine tsum_congr fun T => ?_
      rcases Nat.eq_zero_or_pos T with rfl | hT1
      · simp [LSeries.term]
      · have hT0 : T ≠ 0 := Nat.ne_of_gt hT1
        have hT_1 : 1 ≤ T := hT1
        have hTC0 : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT0
        have hcp : ((T ^ 2 : ℕ) : ℂ) ^ (-s) = ((T : ℂ) ^ (2 * s))⁻¹ := by
          have hc2 : ((T ^ 2 : ℕ) : ℂ) = ((T : ℝ) : ℂ) * (T : ℂ) := by push_cast; ring
          rw [Complex.cpow_neg, hc2, Complex.ofReal_mul_cpow (Nat.cast_nonneg T) (T : ℂ) s,
            Complex.ofReal_natCast, ← Complex.cpow_add _ _ hTC0, ← two_mul]
        have hχ2 : (χ ^ 2) (T : ZMod N) = χ ((T ^ 2 : ℕ) : ZMod N) := by
          rw [pow_two, MulChar.mul_apply, Nat.cast_pow, pow_two, map_mul]
        rw [ite_true_of hT_1]
        simp only [LSeries.term, hT0, ↓reduceIte, div_eq_mul_inv, hcp, hχ2]
    have hsq_kl : ∀ {n : ℕ}, 1 ≤ n →
        ((indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).ell = 0 ↔ ∃ T : ℕ, 1 ≤ T ∧ n = T ^ 2) := by
      intro n hn1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · refine ⟨fun _ => ⟨1, le_rfl, rfl⟩, fun _ => ?_⟩
        have he : primeDivisorSupport 1 = ∅ := by ext q; unfold primeDivisorSupport; simp
        exact ⟨by dsimp only [indexedRSC5Of]; change (∑ p ∈ primeDivisorSupport 1, _) = 0; rw [he, Finset.sum_empty],
          by dsimp only [indexedRSC5Of]; change (∑ p ∈ primeDivisorSupport 1, _) = 0; rw [he, Finset.sum_empty]⟩
      · have hps_kl : isGroup1PseudoSquare n ↔ (indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).ell = 0 := by
          unfold isGroup1PseudoSquare ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
            ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
          set I := indexedRSC5Of n
          have hnot0 : ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) := fun h0 =>
            FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two hn2 (by
              unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
                ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
              simp [I, h0.1, h0.2.1, h0.2.2])
          constructor
          · intro h
            by_cases ha : (I.k == 0 && I.j == 0 && I.ell == 0) = true
            · simp [ha] at h
            · by_cases hb : (I.j == 0 && I.ell == 0) = true
              · by_cases hk1 : (I.k == 1) = true <;> simp [ha, hb, hk1] at h
              · by_cases hc : (I.k == 0 && I.ell == 0) = true
                · simpa [Bool.and_eq_true, beq_iff_eq] using hc
                · exfalso; simp only [ha, hb, hc, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h
          · rintro ⟨hk0, hl0⟩; have hj_ne : I.j ≠ 0 := fun hj0 => hnot0 ⟨hk0, hj0, hl0⟩; simp [hk0, hj_ne, hl0]
        rw [← hps_kl, isGroup1PseudoSquare_iff_exists_sq_ge_two hn2]
        refine ⟨fun ⟨T, hT2, hEq⟩ => ⟨T, by linarith, hEq⟩, fun ⟨T, hT1, hEq⟩ => ⟨T, ?_, hEq⟩⟩
        by_contra hlt
        have hTeq1 : T = 1 := by linarith
        rw [hTeq1, one_pow] at hEq
        linarith
    rw [hL2]
    unfold zEFT5Marker
    have hinj : Function.Injective (fun T : ℕ => T ^ 2) := fun a b h => by
      have : ((a ^ 2 : ℕ) : ℝ) = ((b ^ 2 : ℕ) : ℝ) := congrArg Nat.cast h
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    let Fsq : ℕ → ℂ := fun n =>
      if 1 ≤ n ∧ Nat.Coprime n 1 then
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fiveMarkerAssignment 0 1 0 1 1)
          (wavesetFlicker5MarkerPoly 1 n 0) * χ (n : ZMod N) * ((n : ℂ) ^ (-s))
      else 0
    have hcongr : (∑' T : ℕ, if 1 ≤ T then χ ((T ^ 2 : ℕ) : ZMod N) * (((T ^ 2 : ℕ) : ℂ) ^ (-s)) else 0) =
        ∑' T : ℕ, Fsq (T ^ 2) := by
      refine tsum_congr fun T => ?_
      dsimp only [Fsq]
      by_cases hT1 : 1 ≤ T
      · have hT2_1 : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT1
        have hkl := (hsq_kl hT2_1).mpr ⟨T, hT1, rfl⟩
        rw [ite_true_of hT1, ite_true_of ⟨hT2_1, Nat.coprime_one_right _⟩]
        simp [wavesetFlicker5MarkerPoly, fiveMarkerAssignment, hkl.1, hkl.2]
      · have hT0 : T = 0 := by linarith
        subst hT0; simp
    rw [hcongr]
    exact (hinj.tsum_eq (f := Fsq) fun n hn => by
      rw [Function.mem_support] at hn
      dsimp only [Fsq] at hn
      by_cases hn1 : 1 ≤ n
      · rw [ite_true_of ⟨hn1, Nat.coprime_one_right n⟩] at hn
        by_cases hkl : (indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).ell = 0
        · obtain ⟨T, _, hEq⟩ := (hsq_kl hn1).mp hkl; exact ⟨T, hEq.symm⟩
        · exfalso; apply hn
          simp only [wavesetFlicker5MarkerPoly, one_mul, add_zero, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, fiveMarkerAssignment]
          rcases not_and_or.mp hkl with hk | hl
          · simp [hk]
          · simp [hl]
      · exfalso; apply hn; rw [ite_false_of (fun h => hn1 h.1)]).symm
  have h10011 : zEFT5Marker χ 1 s 1 0 0 1 1 = kFreeLFunctionContinuation χ 2 s := by
    have hcont := (allK_absorber_strip_holomorphy_and_zero_isolation (by norm_num : 2 ≤ 2) χ
      (by linarith) (fun h => by
        have hre := congrArg Complex.re h
        simp only [one_div, Complex.inv_re] at hre
        norm_num at hre; linarith)).2.2.2.2.2.2.2.2 hs
    rw [hcont.2, LSeries]; unfold zEFT5Marker
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [LSeries.term]
    · have hn_ge1 : 1 ≤ n := hn1
      have hsf_iff : ((indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0) ↔ isKPowerFree 2 n := by
        have hcons := indexedRSC5_omega_and_bigOmega_conservation hn_ge1
        rw [isSquarefree_iff_rsc_B_ell_zero hn_ge1]
        constructor
        · rintro ⟨hj0, hl0⟩
          have hs0 : (indexedRSC5Of n).s = 0 := Nat.eq_zero_of_le_zero (hl0 ▸ hcons.2.1)
          have hj : (indexedRSC5Of n).j = 0 := by
            have h := hcons.2.2.1; rw [hj0, hs0, Nat.sub_zero] at h; exact h.symm
          rw [(indexedRSC5_j_eq_zero_iff_B_eq_zero n).mp hj, hl0]
        · intro hBl
          have hB0 := (Nat.add_eq_zero_iff.mp hBl).1
          have hl0 := (Nat.add_eq_zero_iff.mp hBl).2
          have hj0' : (indexedRSC5Of n).j = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero n).mpr hB0
          have hs0 : (indexedRSC5Of n).s = 0 := Nat.eq_zero_of_le_zero (hl0 ▸ hcons.2.1)
          have h := hcons.2.2.1; rw [hj0', hs0, Nat.sub_zero] at h
          exact ⟨h, hl0⟩
      rw [ite_true_of ⟨hn_ge1, Nat.coprime_one_right n⟩, wavesetFlicker5MarkerPoly]
      simp only [one_mul, add_zero, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X, fiveMarkerAssignment]
      by_cases hje : (indexedRSC5Of n).j0 = 0 ∧ (indexedRSC5Of n).ell = 0
      · have hsf := hsf_iff.mp hje
        rw [hje.1, hje.2]
        simp only [pow_zero, one_pow, one_mul, mul_one]
        rw [hterm_cpow n hn_ge1]
        simp only [LSeries.term, Nat.ne_of_gt hn_ge1, ↓reduceIte, ite_true_of hsf]
      · have hnsf : ¬ isKPowerFree 2 n := fun hsf => hje (hsf_iff.mpr hsf)
        simp only [LSeries.term, Nat.ne_of_gt hn_ge1, ↓reduceIte, ite_false_of hnsf, zero_div]
        rcases not_and_or.mp hje with h | h
        · simp [h]
        · simp [h]
  have hsphere : ∀ z : ℂ, z ≠ 0 → (‖mobiusUnitDiskU z‖ < 1 ↔ (1 / 2 : ℝ) < z.re) := fun z hz => by
    have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hz).2.2.2
    rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)] at hns
    exact hns.symm
  refine ⟨hderiv, h11111, h01011, h10011, hsphere, (hsphere s hs0).mpr (by linarith), ?_⟩
  intro ι S α hα t₀ x c σ hσ
  exact primePowerWeilSum_eq_vertical_contour_logDeriv_integral χ S hα t₀ x c hσ

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge
