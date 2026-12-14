module

public import RiemannHypothesis.Research.ComplexSmoothFlickerAndPseudoAbsorberBridge
public import RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
public import RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge
public import RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
public import RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Matched2DThetaWaxmanBeyondOneBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators FourierTransform
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerAndPseudoAbsorberBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
open ExactFlickerTheorem.RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (sHat tHat sHat_sub_add two_mul_tHat_sub_sHat four_mul_eq_sHat_sub rsc_three_channel_telescope_ring)

@[expose] public section

/-!
# Matched 2D Hecke-Theta, Waxman Beyond-One `FPSK`, `12k` Unit Invariance & Squier `ℂ` Cone
Unifies Run 7 / Run 8.1 / Run 8.2 analytic & algebraic bridges (`X_α = π * exp(α * L_avg)`, `Var(S_split)`,
weight-`12k` invariance + `M2.ColumnLatticeClock` + `tR_g → tS_g + tC_g`, 2D `#028` `Model-B r = -1`,
and `ℂ` Squier unitary cone `|cos(2θ)| > |sin(2θ)|` + `R8.2-GUARD-SC1` / `R8.2-GUARD-MOD12`). -/

-- SECTION 1: SCALE-MATCHED `X_α = π * exp(α * L_avg)` 2D THETA & `H_{π,e}` BANDPASS
/-- Canonical exponential scale `exp(α * L_avg)`. -/
noncomputable def canonicalScale (α L_avg : ℝ) : ℝ := Real.exp (α * L_avg)
/-- Scale-matched 2D theta scale `X_α = π * exp(α * L_avg)` matching `e^{-π |z|² / X_α}` to `e^{-|z|² / exp(α L_avg)}`. -/
noncomputable def matchedThetaScale (α L_avg : ℝ) : ℝ := Real.pi * Real.exp (α * L_avg)
/-- Self-dual 1D Gaussian unit decay `u ↦ exp(-π u²)`. -/
noncomputable def gaussUnitDecay (u : ℝ) : ℂ := Complex.exp (-((Real.pi * u ^ 2 : ℝ) : ℂ))
lemma canonicalScale_pos (α L_avg : ℝ) : 0 < canonicalScale α L_avg := Real.exp_pos _
lemma matchedThetaScale_pos (α L_avg : ℝ) : 0 < matchedThetaScale α L_avg := mul_pos Real.pi_pos (Real.exp_pos _)

theorem matchedThetaScale_exp_eq (α L_avg r : ℝ) :
    Complex.exp (-Real.pi * (r : ℂ) / (matchedThetaScale α L_avg : ℂ)) =
      Complex.exp (-(r : ℂ) / (canonicalScale α L_avg : ℂ)) := by
  congr 1; unfold matchedThetaScale canonicalScale
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : (Real.exp (α * L_avg) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  push_cast; field_simp [hpi, hexp]

lemma gaussUnitDecay_continuous : Continuous gaussUnitDecay := by unfold gaussUnitDecay; fun_prop

theorem gaussUnitDecay_fourier (ξ : ℝ) : 𝓕 gaussUnitDecay ξ = gaussUnitDecay ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]; simp_rw [smul_eq_mul]
  have hrew : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussUnitDecay u) =
      fun u : ℝ => Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := funext fun u => by
    unfold gaussUnitDecay; congr 1 <;> (congr 1; push_cast; ring)
  rw [hrew, fourierIntegral_gaussian (show (0 : ℝ) < (Real.pi : ℂ).re by simpa using Real.pi_pos) ((-2 * Real.pi * ξ : ℝ) : ℂ),
    div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul]
  unfold gaussUnitDecay; congr 1
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpiC]; ring

lemma gaussUnitDecay_isBigO : gaussUnitDecay =O[cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1 / Real.pi, ?_⟩
  have hev : ∀ᶠ u : ℝ in cocompact ℝ, 1 ≤ |u| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨by filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu; exact (by linarith : 1 ≤ -u).trans (neg_le_abs u),
      by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; exact hu.trans (le_abs_self u)⟩
  filter_upwards [hev] with u hu
  have hu_pos : 0 < |u| := by linarith
  have hu0 : u ≠ 0 := abs_pos.mp hu_pos
  have hcu2 : 0 < Real.pi * u ^ 2 := by positivity [Real.pi_pos]
  have hnorm : ‖gaussUnitDecay u‖ = Real.exp (-Real.pi * u ^ 2) := by
    unfold gaussUnitDecay; rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]; congr 1; ring
  have hinv : Real.exp (-Real.pi * u ^ 2) ≤ (Real.pi * u ^ 2)⁻¹ := by
    rw [show -Real.pi * u ^ 2 = -(Real.pi * u ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ hcu2 (by linarith [Real.add_one_le_exp (Real.pi * u ^ 2)])
  have hrp : |u| ^ (-(2 : ℝ)) = (u ^ 2)⁻¹ := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast, sq_abs]
  rw [hnorm, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), hrp]
  exact hinv.trans_eq (by rw [mul_inv, one_div])

theorem gaussUnitDecay_prod_eq_exp_matched {X_α : ℝ} (hX : 0 < X_α) (p : ℤ × ℤ) :
    gaussUnitDecay ((p.1 : ℝ) / Real.sqrt X_α) * gaussUnitDecay ((p.2 : ℝ) / Real.sqrt X_α) =
      Complex.exp (-Real.pi * ((gaussNormSq ⟨p.1, p.2⟩ : ℝ) : ℂ) / (X_α : ℂ)) := by
  unfold gaussUnitDecay gaussNormSq; dsimp only
  rw [← Complex.exp_add]; congr 1
  have hX_ne : (X_α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hsq : Real.sqrt X_α ^ 2 = X_α := Real.sq_sqrt hX.le
  push_cast; rw [div_pow, div_pow, ← Complex.ofReal_pow, hsq]
  field_simp [hX_ne]; ring

/-- **Scale-Matched 2D Hecke-Theta vs. `H_{π,e}` Bandpass Annihilation & `R6-GUARD-KS2` Bridge:** -/
theorem matched_2d_theta_bandpass_and_r6_guard_ks2 (k : ℕ) (α L_avg : ℝ) :
    let X_α := matchedThetaScale α L_avg
    let X_can := canonicalScale α L_avg
    let sX := Real.sqrt X_α
    (∀ (π : GaussInt) (_hπ : π ≠ 0) {e : ℕ} (_he : 1 ≤ e),
      let clk_e := gaussPowClock π e; let clk_prev := gaussPowClock π (e - 1)
      (∑' p : ℤ × ℤ, (bandpass2D (gaussNormSq π) clk_e clk_prev p.1 p.2 : ℂ) *
          Complex.exp (-((gaussNormSq ⟨p.1, p.2⟩ : ℝ) : ℂ) / (X_can : ℂ))) =
        ((X_α / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0
            else gaussUnitDecay (clockDualFreqX clk_e sX mn.1) *
              gaussUnitDecay (clockDualFreqY clk_e sX mn.1 mn.2)) ∧
    (∀ (π : EisenInt) (_hπ : π ≠ 0) {e : ℕ} (_he : 1 ≤ e),
      let clk_e := eisenPowClock π e; let clk_prev := eisenPowClock π (e - 1)
      (∑' p : ℤ × ℤ, (bandpass2D (eisenNormSq π) clk_e clk_prev p.1 p.2 : ℂ) *
          Complex.exp (-((gaussNormSq ⟨p.1, p.2⟩ : ℝ) : ℂ) / (X_can : ℂ))) =
        ((X_α / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0
            else gaussUnitDecay (clockDualFreqX clk_e sX mn.1) *
              gaussUnitDecay (clockDualFreqY clk_e sX mn.1 mn.2)) ∧
    ((1 ≤ k → (4 : ℂ) * ∑' z : {z : GaussInt // gaussInPrimaryQ1 z},
        (gaussIntToComplex z.1) ^ (4 * k) * Complex.exp (-((gaussNormSq z.1 : ℝ) : ℂ) / (X_can : ℂ)) =
        ((X_α ^ (4 * k + 1) * heckeTheta4k k X_α : ℝ) : ℂ)) ∧
      (6 : ℂ) * ∑' β : {β : EisenInt // eisenInPrimaryS6 β},
        (if 2 ≤ eisenNormSq β.1 then
          (eisenIntToComplex (eisenPrimaryPart (β.1 ^ 2))) ^ (6 * k) *
            Complex.exp (-((Real.sqrt (eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X_can : ℂ))
          else 0) =
        ((eisenTheta6k (2 * k) (1 / X_α) : ℝ) : ℂ) - 6 * Complex.exp (-(1 : ℂ) / (X_can : ℂ))) ∧
    (0 < L_avg → 1 < alphaThresh L_avg ∧ inertTwoOffset L_avg < 0 ∧
      uspOneLevelDensity (alphaThresh L_avg) = 1 / (2 * alphaThresh L_avg) ∧
      uspOneLevelDensity (alphaThresh L_avg) - (1 - alphaThresh L_avg / 2) = 2 / (L_avg * (L_avg + 2))) := by
  dsimp only
  set X_α := matchedThetaScale α L_avg; set X_can := canonicalScale α L_avg; set sX := Real.sqrt X_α
  have hX_pos : 0 < X_α := matchedThetaScale_pos α L_avg
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr hX_pos
  have hF_bd : 𝓕 gaussUnitDecay =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := by
    rw [show 𝓕 gaussUnitDecay = gaussUnitDecay from funext gaussUnitDecay_fourier]; exact gaussUnitDecay_isBigO
  have hbp := gauss_eisen_bandpass2D_poisson_annihilation hsX_pos hsX_pos gaussUnitDecay_continuous
    gaussUnitDecay_continuous (by norm_num : (1 : ℝ) < 2) gaussUnitDecay_isBigO hF_bd gaussUnitDecay_isBigO hF_bd
  have hsX_sq : sX * sX = X_α := Real.mul_self_sqrt hX_pos.le
  have h4k := heckeTheta4k_and_PSSQ_closed_form k hX_pos
  have h6k := smoothEisensteinPSSQTheta_exact k hX_pos
  refine ⟨fun π hπ e he => ?_, fun π hπ e he => ?_, ⟨fun hk => ?_, ?_⟩, fun hL => ?_⟩
  · have hg := (hbp.1 π hπ he).2
    rw [tsum_congr fun p => by rw [mul_assoc, gaussUnitDecay_prod_eq_exp_matched hX_pos p, matchedThetaScale_exp_eq α L_avg], hsX_sq] at hg
    simpa only [gaussUnitDecay_fourier] using hg
  · have heis := hbp.2 π hπ he; dsimp only at heis
    rw [tsum_congr fun p => by rw [mul_assoc, gaussUnitDecay_prod_eq_exp_matched hX_pos p, matchedThetaScale_exp_eq α L_avg], hsX_sq] at heis
    simpa only [gaussUnitDecay_fourier] using heis
  · have hq := h4k.2.1 hk; rwa [tsum_congr fun z => by rw [matchedThetaScale_exp_eq α L_avg]] at hq
  · have hs := h6k.2.2
    have h1 : Complex.exp (-Real.pi / (X_α : ℂ)) = Complex.exp (-(1 : ℂ) / (X_can : ℂ)) := by
      have h := matchedThetaScale_exp_eq α L_avg 1; simpa using h
    rw [tsum_congr fun β => ite_congr rfl (fun _ => congrArg (_ * ·) (matchedThetaScale_exp_eq α L_avg _)) (fun _ => rfl), h1] at hs; exact hs
  · exact ⟨(r6_guard_ks2_threshold_and_inert_offset.1 hL).1, r6_guard_ks2_threshold_and_inert_offset.2.1 hL,
      r6_guard_ks2_threshold_and_inert_offset.2.2.1 hL⟩

-- SECTION 2: `Var(S_split) = Diag + OffDiag` & `BeyondWaxmanFPSKRestorationContract`
/-- Pure `(1/2) ∑ c_p²` diagonal variance baseline over split-prime band `P`. -/
noncomputable def splitVarianceDiagBase (P : Finset ℕ) (c : ℕ → ℝ) : ℝ := ∑ p ∈ P, (c p) ^ 2 / 2
/-- Residual `2 φ_p` diagonal oscillatory sum over split-prime band `P`. -/
noncomputable def splitVarianceDiagOsc (K : ℕ) (P : Finset ℕ) (c φ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (c p) ^ 2 * (hannFamilyAvg K (2 * φ p) / 4)
lemma splitVarianceDiag_eq_base_add_osc (K : ℕ) (P : Finset ℕ) (c φ : ℕ → ℝ) :
    splitVarianceDiag K P c φ = splitVarianceDiagBase P c + splitVarianceDiagOsc K P c φ := by
  unfold splitVarianceDiag splitVarianceDiagBase splitVarianceDiagOsc; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **`Var(S_split) = Diag + OffDiag` Decomposition & Beyond-Waxman `α > 1` `FPSK` Wiring:** -/
theorem waxman_beyond_one_band_variance_bridge :
    (∀ {K : ℕ}, 1 ≤ K → ∀ (P : Finset ℕ) (c φ : ℕ → ℝ),
      ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (splitPrimeCosSum P c φ k) ^ 2 =
        splitVarianceDiag K P c φ + splitVarianceOffDiag K P c φ ∧
      0 ≤ splitVarianceDiag K P c φ + splitVarianceOffDiag K P c φ ∧
      splitVarianceDiag K P c φ = splitVarianceDiagBase P c + splitVarianceDiagOsc K P c φ) ∧
    (∀ (C : SymplecticOneLevelDensityChannels),
      (∀ α : ℝ, 0 < α → Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K α) atTop (𝓝 (1 - α / 2))) →
      (BeyondWaxmanFPSKRestorationContract C ↔
        (∀ α : ℝ, 0 < α → α ≤ 1 → Tendsto (fun K : ℕ => C.splitOffDiagHann K α) atTop (𝓝 0)) ∧
        (∀ α : ℝ, 1 < α → Tendsto (fun K : ℕ => C.splitOffDiagHann K α) atTop (𝓝 ((α - 1) ^ 2 / (2 * α)))) ∧
        (∀ α : ℝ, 0 < α → Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K α + C.splitOffDiagHann K α) atTop (𝓝 (uspOneLevelDensity α))))) ∧
    (∀ (C : SymplecticOneLevelDensityChannels), BeyondWaxmanFPSKRestorationContract C →
      ∀ {L_avg : ℝ}, 0 < L_avg →
        Tendsto (fun K : ℕ => C.splitOffDiagHann K (alphaThresh L_avg)) atTop
          (𝓝 ((alphaThresh L_avg - 1) ^ 2 / (2 * alphaThresh L_avg))) ∧
        Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K (alphaThresh L_avg) + C.splitOffDiagHann K (alphaThresh L_avg)) atTop
          (𝓝 (1 / (2 * alphaThresh L_avg)))) := by
  refine ⟨fun {K} hK P c φ => ?_, beyond_waxman_fpsk_explicit_formula_and_zero_free_wiring.1, fun C hC {L_avg} hL => ?_⟩
  · have hvar := hannFamily_splitPrime_variance_decomposition hK P c φ
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (splitPrimeCosSum P c φ k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hannFamilyWeight_nonneg_and_sum_eq_one.1 K k) (sq_nonneg _)
    exact ⟨hvar, hvar ▸ hnn, splitVarianceDiag_eq_base_add_osc K P c φ⟩
  · have ha := (r6_guard_ks2_threshold_and_inert_offset.1 hL).1
    have hbey := hC.2 (alphaThresh L_avg) ha; rw [(r6_guard_ks2_threshold_and_inert_offset.2.2.1 hL).1] at hbey; exact hbey

-- SECTION 3: WEIGHT-`12k` (`lcm(4,6) = 12`) INVARIANCE, CLOCK EQUIV & SCAN-LINE `tR_g → tS_g + tC_g`
/-- Primitive 12th root of unity `ζ_{12} = √3 / 2 + (1 / 2) i ∈ ℂ`. -/
noncomputable def zeta12C : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
/-- Transport between `UnifiedColumnLatticeFPSKClockBridge.ColumnLatticeClock` and `M2.ColumnLatticeClock`. -/
def toM2Clock (clk : ColumnLatticeClock) : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.ColumnLatticeClock :=
  ⟨clk.row_step, clk.period, clk.advance⟩
def ofM2Clock (clk : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.ColumnLatticeClock) : ColumnLatticeClock :=
  ⟨clk.row_step, clk.period, clk.advance⟩
/-- Transport between `M2.EisenInt` and `ImaginaryModularSignatureAndSpeciesBridge.EisenInt`. -/
def toRHEisen (z : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.EisenInt) : EisenInt := ⟨z.re, z.om⟩
def ofRHEisen (z : EisenInt) : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.EisenInt := ⟨z.re, z.om⟩
private lemma toRHEisen_pow (z : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.EisenInt) :
    ∀ k : ℕ, toRHEisen (z ^ k) = (toRHEisen z) ^ k
  | 0 => by ext <;> rfl
  | k + 1 => by rw [pow_succ, pow_succ, ← toRHEisen_pow z k]; ext <;> rfl

/-- **Weight-`12k` (`lcm(4, 6) = 12`) Cyclotomic Unit Invariance `(ζ_{12}^m)^{12k} = 1`:** -/
theorem zeta12C_powers_and_unit_invariance :
    Nat.lcm 4 6 = 12 ∧
    zeta12C ^ 2 = eisenIntToComplex eisenZeta6 ∧
    zeta12C ^ 3 = Complex.I ∧
    zeta12C ^ 4 = eisenIntToComplex eisenOmega ∧
    zeta12C ^ 6 = (-1 : ℂ) ∧
    zeta12C ^ 12 = (1 : ℂ) ∧
    Complex.normSq zeta12C = 1 ∧
    (∀ m k : ℕ, (zeta12C ^ m) ^ (12 * k) = 1) ∧
    (∀ (u : GaussInt) (k : ℕ), gaussNormSq u = 1 → (gaussIntToComplex u) ^ (12 * k) = 1) ∧
    (∀ (u : EisenInt) (k : ℕ), eisenNormSq u = 1 → (eisenIntToComplex u) ^ (12 * k) = 1) ∧
    (∀ (α : GaussInt) (β : EisenInt) (k : ℕ),
      (gaussIntToComplex α) ^ (12 * k) = (gaussIntToComplex α) ^ (4 * (3 * k)) ∧
      (eisenIntToComplex β) ^ (12 * k) = (eisenIntToComplex β) ^ (6 * (2 * k))) ∧
    (∀ (n k : ℕ),
      (gaussIntToComplex (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.q1GaugeRotor n)) ^ (12 * k) = 1 ∧
      (eisenIntToComplex (toRHEisen (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.s6GaugeRotor n))) ^ (12 * k) = 1) := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have h2 : zeta12C ^ 2 = eisenIntToComplex eisenZeta6 := by
    unfold zeta12C eisenIntToComplex eisenZeta6
    change (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
      ((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
    push_cast; linear_combination (1 / 4 : ℂ) * hsq3 + (1 / 4 : ℂ) * Complex.I_sq
  have h3 : zeta12C ^ 3 = Complex.I := by
    rw [pow_succ, h2]; unfold zeta12C eisenIntToComplex eisenZeta6
    change (((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
      (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I
    push_cast; linear_combination ((Real.sqrt 3 : ℂ) / 4) * Complex.I_sq + (Complex.I / 4) * hsq3
  have h4 : zeta12C ^ 4 = eisenIntToComplex eisenOmega := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]; unfold eisenIntToComplex eisenZeta6 eisenOmega
    change (((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 =
      ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
    push_cast; ring_nf; rw [hsq3, Complex.I_sq]; norm_num; ring
  have h6 : zeta12C ^ 6 = (-1 : ℂ) := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3, Complex.I_sq]
  have h12 : zeta12C ^ 12 = (1 : ℂ) := by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6]; norm_num
  have hns : Complex.normSq zeta12C = 1 := by
    unfold zeta12C; rw [Complex.normSq_apply]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
    rw [← sq, ← sq, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨by norm_num, h2, h3, h4, h6, h12, hns, ?_, ?_, ?_, fun α β k => ⟨by rw [show 12 * k = 4 * (3 * k) by ring], by rw [show 12 * k = 6 * (2 * k) by ring]⟩, fun n k => ?_⟩
  · intro m k; rw [← pow_mul, show m * (12 * k) = 12 * (m * k) by ring, pow_mul, h12, one_pow]
  · intro u k hu
    have hu4 : (gaussIntToComplex u) ^ 4 = 1 := by
      rcases gaussUnit_cases hu with rfl | rfl | rfl | rfl
      · simp [gaussIntToComplex]
      · rw [show gaussIntToComplex ⟨-1, 0⟩ = (-1 : ℂ) by simp [gaussIntToComplex]]; norm_num
      · rw [show gaussIntToComplex ⟨0, 1⟩ = Complex.I by simp [gaussIntToComplex], Complex.I_pow_four]
      · rw [show gaussIntToComplex ⟨0, -1⟩ = -Complex.I by simp [gaussIntToComplex], neg_pow, Complex.I_pow_four]; norm_num
    rw [show 12 * k = 4 * (3 * k) by ring, pow_mul, hu4, one_pow]
  · intro u k hu
    have hu6 : u ^ 6 = 1 := by
      rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_three, pow_two]; ext <;> simp [eisenZeta6])
    rw [show 12 * k = 6 * (2 * k) by ring, pow_mul, ← map_pow, hu6, map_one, one_pow]
  · have hq := Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.q1_s6_gauge_crosswalk n
    refine ⟨by rw [pow_mul, ← map_pow, hq.2.2.1, map_one, one_pow],
      by rw [pow_mul, ← map_pow, ← toRHEisen_pow, hq.2.2.2.2.2.2.1]; simp [toRHEisen]; rw [show (⟨1, 0⟩ : EisenInt) = 1 from rfl, map_one, one_pow]⟩

/-- Exact `ColumnLatticeClock` equivalence (`UnifiedColumnLatticeFPSKClockBridge` ↔ `M2`) & Mod-12 `M2` bridge. -/
theorem columnLatticeClock_m2_equiv_and_mod12 :
    (∀ clk : ColumnLatticeClock, ofM2Clock (toM2Clock clk) = clk) ∧
    (∀ clk : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.ColumnLatticeClock, toM2Clock (ofM2Clock clk) = clk) ∧
    (∀ (clk : ColumnLatticeClock) (x y : ℤ),
      (inColumnLattice clk x y ↔ Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.inColumnLattice (toM2Clock clk) x y) ∧
      (columnLatticeRowScan clk x y ↔ Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.columnLatticeRowScan (toM2Clock clk) x y) ∧
      columnLatticePulse clk x y = Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.columnLatticePulse (toM2Clock clk) x y) ∧
    (∀ n : ℕ, (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.omegaGauss n : ℤ) +
      Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.omegaEisen n +
      Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.omegaZSqrt3 n -
      Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.omegaCyclo12 n =
        2 * ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n +
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n 2 +
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n 3) ∧
    (∀ {p : ℕ}, 5 ≤ p → Nat.Prime p →
      (∀ z : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.ZSqrt3,
        (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.zSqrt3Norm z).natAbs = p →
        (p % 12 = 1 ∨ p % 12 = 11) ∧
        (ofM2Clock (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.mkZSqrt3ColumnLatticeClock z)).row_step = 1 ∧
        (ofM2Clock (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.mkZSqrt3ColumnLatticeClock z)).period = p) ∧
      (p % 12 = 5 ∨ p % 12 = 7 → ∀ unit : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.ZSqrt3,
        (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.zSqrt3Norm unit).natAbs = 1 →
        ofM2Clock (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.mkZSqrt3ColumnLatticeClock (⟨(p : ℤ), 0⟩ * unit)) =
          ⟨p, p, 0⟩)) ∧
    (∀ {R : Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.QuadBiquadRing} {n : ℕ},
      1 ≤ n → Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.IsUnramifiedFor R n →
      Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.liftedSpeciesOf R n = exactSpeciesOf n ∨
      Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.IsExactSixIntraChannelTransition (exactSpeciesOf n)
        (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.liftedSpeciesOf R n)) := by
  refine ⟨fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl, fun clk x y => ⟨Iff.rfl, Iff.rfl, rfl⟩,
    fun n => (Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.full_mod12_omega_conservation n).2.2,
    fun hp5 hp => ?_, fun hn hunr => Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.channel_invariance_exact_six_transitions hn hunr⟩
  have ht := Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.zSqrt3_columnLatticeClock_trichotomy hp5 hp
  refine ⟨fun z hz => let h := ht.1 z hz; ⟨h.1, h.2.1, h.2.2.1⟩, fun h57 unit hu => ?_⟩
  rw [(ht.2 h57).2 unit hu]; rfl

/-- **2D Gaussian & Column-Lattice Scan-Line `tR_g → tS_g + tC_g` Energy Transfer:** -/
theorem gauss_scanline_tR_to_tS_add_tC_transfer
    (R_A S_A C_A R_B S_B C_B : GaussInt) :
    let tR_g := (R_B - R_A) * S_A ^ 2 * C_A ^ 3
    let tS_g := (sHat S_A S_B - (S_A + S_B)) * R_B * C_A ^ 3
    let tC_g := (C_B - C_A) * (2 * tHat C_B - sHat C_A C_B + C_A - C_B + C_A * C_B) * R_B * S_B ^ 2
    (R_B * S_B ^ 2 * C_B ^ 3 - R_A * S_A ^ 2 * C_A ^ 3 = tR_g + tS_g + tC_g) ∧
    (gaussIntToComplex (R_B * S_B ^ 2 * C_B ^ 3) - gaussIntToComplex (R_A * S_A ^ 2 * C_A ^ 3) =
      gaussIntToComplex tR_g + gaussIntToComplex tS_g + gaussIntToComplex tC_g) ∧
    (R_B = R_A → tR_g = 0 ∧ R_B * S_B ^ 2 * C_B ^ 3 - R_A * S_A ^ 2 * C_A ^ 3 = tS_g + tC_g ∧
      gaussIntToComplex (R_B * S_B ^ 2 * C_B ^ 3) - gaussIntToComplex (R_A * S_A ^ 2 * C_A ^ 3) =
        gaussIntToComplex tS_g + gaussIntToComplex tC_g) ∧
    (∀ (clk : ColumnLatticeClock), 0 < clk.row_step → 0 < clk.period →
      let zA := R_A * S_A ^ 2 * C_A ^ 3; let zB := R_B * S_B ^ 2 * C_B ^ 3
      columnLatticePulse clk zA.re zA.im = 1 → columnLatticePulse clk zB.re zB.im = 1 →
      R_B = R_A →
      inColumnLattice clk zA.re zA.im ∧ inColumnLattice clk zB.re zB.im ∧
      Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.inColumnLattice (toM2Clock clk) zB.re zB.im ∧
      zB - zA = tS_g + tC_g) := by
  dsimp only
  have hring := rsc_three_channel_telescope_ring R_A S_A C_A R_B S_B C_B
  dsimp only at hring
  have hC : gaussIntToComplex (R_B * S_B ^ 2 * C_B ^ 3) - gaussIntToComplex (R_A * S_A ^ 2 * C_A ^ 3) =
      gaussIntToComplex ((R_B - R_A) * S_A ^ 2 * C_A ^ 3) +
        gaussIntToComplex ((sHat S_A S_B - (S_A + S_B)) * R_B * C_A ^ 3) +
        gaussIntToComplex ((C_B - C_A) * (2 * tHat C_B - sHat C_A C_B + C_A - C_B + C_A * C_B) * R_B * S_B ^ 2) := by
    rw [← map_sub, hring, map_add, map_add]
  refine ⟨hring, hC, fun hR => ?_, fun clk hr hp hzA hzB hR => ?_⟩
  · have htR : (R_B - R_A) * S_A ^ 2 * C_A ^ 3 = 0 := by rw [hR, sub_self, zero_mul, zero_mul]
    have hZ : R_B * S_B ^ 2 * C_B ^ 3 - R_A * S_A ^ 2 * C_A ^ 3 = (sHat S_A S_B - (S_A + S_B)) * R_B * C_A ^ 3 +
        (C_B - C_A) * (2 * tHat C_B - sHat C_A C_B + C_A - C_B + C_A * C_B) * R_B * S_B ^ 2 := by rw [hring, htR, zero_add]
    exact ⟨htR, hZ, by rw [← map_sub, hZ, map_add]⟩
  · have hA_in := (inColumnLattice_iff_rowScan hr _ _).mpr ((columnLatticePulse_eq_one_iff hr hp _ _).mp hzA)
    have hB_in := (inColumnLattice_iff_rowScan hr _ _).mpr ((columnLatticePulse_eq_one_iff hr hp _ _).mp hzB)
    exact ⟨hA_in, hB_in, hB_in, by rw [hring, hR, sub_self, zero_mul, zero_mul, zero_add]⟩

-- SECTION 4: 2D `#028` `Model-B r = -1` SMOOTH ISOLATION ACROSS `Q₁` (`4k`) & `S₆` (`6k`)
private lemma summable_s6_rpow_local {σ : ℝ} (hσ : 1 < σ) :
    Summable fun α : {α : EisenInt // eisenInPrimaryS6 α} => (eisenNormSq α.1 : ℝ) ^ (-σ) := by
  have hs6_re1 : ∀ x : {x : EisenInt // eisenInPrimaryS6 x}, 1 ≤ x.1.re.toNat := fun x => by
    rw [← Int.ofNat_le, Int.toNat_of_nonneg (by linarith [x.2.1, x.2.2])]; exact (by linarith [x.2.1, x.2.2] : (1 : ℤ) ≤ x.1.re)
  have hm_sum : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ - 1)).comp_injective Nat.succ_injective).congr fun m => by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity); dsimp only [Function.comp_def]
      rw [Nat.succ_eq_add_one, ← Real.rpow_neg hm1.le]; nth_rw 2 [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]; rw [← Real.rpow_add hm1]; congr 1; ring
  refine summable_of_sum_le (c := (4 : ℝ) ^ σ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ))
    (fun α => Real.rpow_nonneg (by exact_mod_cast eisenNormSq_nonneg α.1) _) fun u => ?_
  let M := u.sup fun α => α.1.re.toNat
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := Finset.range M) (g := fun α => α.1.re.toNat - 1)
    (fun α hα => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt (hs6_re1 α) Nat.one_pos) (Finset.le_sup (f := fun x : {x : EisenInt // eisenInPrimaryS6 x} => x.1.re.toNat) hα))) _]
  refine (Finset.sum_le_sum fun m _ => ?_).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hm_sum.sum_le_tsum (Finset.range M) fun _ _ => by positivity) (by positivity))
  have hm_bd : ∀ α ∈ u.filter (fun x => x.1.re.toNat - 1 = m), (eisenNormSq α.1 : ℝ) ^ (-σ) ≤ (4 : ℝ) ^ σ * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) := fun α hα => by
    have hre : ((m + 1 : ℕ) : ℤ) = α.1.re := by rw [← Nat.eq_add_of_sub_eq (hs6_re1 α) (Finset.mem_filter.mp hα).2, Int.toNat_of_nonneg (by linarith [α.2.1, α.2.2])]
    have h4 : ((m + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ (eisenNormSq α.1 : ℝ) := by
      have : (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (eisenNormSq α.1 : ℝ) := by exact_mod_cast (by rw [hre]; unfold eisenNormSq; nlinarith [α.2.1, α.2.2] : ((m + 1 : ℕ) : ℤ) ^ 2 ≤ 4 * eisenNormSq α.1)
      linarith
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans_eq
      (by rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4) σ, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]; congr 2; ring)
  have hcard : ((u.filter (fun x => x.1.re.toNat - 1 = m)).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card_of_injOn (t := Finset.range (m + 1)) (fun x : {x : EisenInt // eisenInPrimaryS6 x} => x.1.om.toNat)
      (fun x hx => Finset.mem_range.mpr (by rw [← Nat.eq_add_of_sub_eq (hs6_re1 x) (Finset.mem_filter.mp hx).2, ← Int.ofNat_lt, Int.toNat_of_nonneg x.2.2, Int.toNat_of_nonneg (by linarith [x.2.1, x.2.2])]; exact x.2.1))
      (fun x hx y hy heq => Subtype.ext (EisenInt.ext
        ((Int.toNat_of_nonneg (by linarith [x.2.1, x.2.2])).symm.trans ((congrArg Nat.cast ((Nat.eq_add_of_sub_eq (hs6_re1 x) (Finset.mem_filter.mp hx).2).trans (Nat.eq_add_of_sub_eq (hs6_re1 y) (Finset.mem_filter.mp hy).2).symm)).trans (Int.toNat_of_nonneg (by linarith [y.2.1, y.2.2]))))
        ((Int.toNat_of_nonneg x.2.2).symm.trans ((congrArg Nat.cast (heq : x.1.om.toNat = y.1.om.toNat)).trans (Int.toNat_of_nonneg y.2.2)))))).trans (by simp [Finset.card_range])
  exact ((Finset.sum_le_sum hm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))

/-- **2D `#028` `Model-B r = -1` Smooth Isolation (`Q₁` `4k`, `S₆` `6k`, 1D & 2D Window Sums):** -/
theorem smooth_modelB_neg_one_2d_isolation :
    (∀ (m : ℕ) (s : ℂ) (X : ℝ) (φ : ℝ → ℂ),
      Summable (fun α : {α : GaussInt // gaussInPrimaryQ1 α} => ‖(heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((gaussNormSq α.1 : ℝ) / X)‖) →
      Summable (fun α : {α : EisenInt // eisenInPrimaryS6 α} => ‖(eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((eisenNormSq α.1 : ℝ) / X)‖) →
      let wQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s)
      let wS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
      ((∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then
          (if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X)) else 0) +
        (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) =
          2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) ∧
      ((∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then
          (if ∀ π, isEisenPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X)) else 0) +
        (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) =
          2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0)) ∧
    (∀ (m : ℕ) {s : ℂ}, 1 < s.re → ∀ (X : ℝ) (φ : ℝ → ℂ), (∀ u : ℝ, 0 ≤ u → ‖φ u‖ ≤ 1) → 0 < X →
      let wQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s)
      let wS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
      ((∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then
          (if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X)) else 0) +
        (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) =
          2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) ∧
      ((∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then
          (if ∀ π, isEisenPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X)) else 0) +
        (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) =
          2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0)) ∧
    (∀ (U : ℕ) (S : ℕ → Prop) [DecidablePred S] (w : ℕ → ℚ),
      smoothWindowSum U S (modelBRankWeight (-1) w) + smoothWindowSum U S w =
        2 * smoothWindowSum U (fun n => S n ∧ (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0) w) ∧
    (∀ {α : Type} (S : Finset α) (I_of : α → IndexedRSC5Tuple) (w : α → ℚ),
      (∀ a ∈ S, ((I_of a).j = 0 ↔ (I_of a).B = 0) ∧ ¬ ((I_of a).k = 0 ∧ (I_of a).j = 0 ∧ (I_of a).ell = 0)) →
      smoothWindowSum2D S (fun a => isGroup2AllEvenOmega_2D (I_of a)) (modelBRankWeight2D I_of (-1) w) +
      smoothWindowSum2D S (fun a => isGroup2AllEvenOmega_2D (I_of a)) w =
        2 * smoothWindowSum2D S (fun a => isGroup2EvenPB_2D (I_of a)) w) := by
  refine ⟨fun m s X φ hQ hS => let h := complexSmoothFlicker_squareDilated_conv_and_modelB m s X φ hQ hS; ⟨h.1.2.1, h.2.2.1⟩,
    fun m {s} hs X φ hbd hX => ?_, smoothWindowSum_modelB_neg_one_add_eq_two_sqf, fun S I_of w hv => smoothWindowSum2D_modelB_neg_one_isolates_two_evenPB S I_of w hv⟩
  have hq1_sum := (q1_tsum_heckePsi_eq_heckeLFunction m hs).1
  have hs6_sum := summable_s6_rpow_local hs
  have hQ : Summable fun α : {α : GaussInt // gaussInPrimaryQ1 α} =>
      ‖(heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((gaussNormSq α.1 : ℝ) / X)‖ :=
    hq1_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun α => by
      have hnn : 0 ≤ (gaussNormSq α.1 : ℝ) / X := div_nonneg (by exact_mod_cast gaussNormSq_nonneg α.1) hX.le
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbd _ hnn)
  have hS : Summable fun α : {α : EisenInt // eisenInPrimaryS6 α} =>
      ‖(eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((eisenNormSq α.1 : ℝ) / X)‖ :=
    hs6_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun α => by
      have hne : α.1 ≠ 0 := fun h0 => by have h := α.2.1; rw [h0] at h; norm_num at h
      have hpos : (0 : ℝ) < (eisenNormSq α.1 : ℝ) := by exact_mod_cast (eisenNormSq_pos_iff α.1).mpr hne
      have hnn : 0 ≤ (eisenNormSq α.1 : ℝ) / X := div_nonneg hpos.le hX.le
      rw [norm_mul, norm_mul, eisenHeckePsi_norm hne, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (hbd _ hnn)
  have h := complexSmoothFlicker_squareDilated_conv_and_modelB m s X φ hQ hS
  exact ⟨h.1.2.1, h.2.2.1⟩

-- ============================================================================
-- SECTION 5: `ℂ` BRIDGE FOR `sHat`/`tHat` SQUIER UNITARY CONE (`M2`) & GUARDS
-- ============================================================================

/-- Complex lift `z(a, b) = (b : ℂ) + (a : ℂ) * i = gaussIntToComplex ⟨b, a⟩`. -/
noncomputable def squierComplexPoint (a b : ℤ) : ℂ := (b : ℂ) + (a : ℂ) * Complex.I

private lemma g2c_re_im (z : GaussInt) :
    (gaussIntToComplex z).re = (z.re : ℝ) ∧ (gaussIntToComplex z).im = (z.im : ℝ) := by
  have h : gaussIntToComplex z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    change (z.re : ℂ) + Complex.I * (z.im : ℂ) = _; push_cast; ring
  rw [h]; simp

private lemma complex_sq_polar (z : ℂ) :
    (z ^ 2).re = ‖z‖ ^ 2 * Real.cos (2 * Complex.arg z) ∧ (z ^ 2).im = ‖z‖ ^ 2 * Real.sin (2 * Complex.arg z) := by
  have hpol : z ^ 2 = ((‖z‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow]; congr 2; push_cast; ring
  rw [hpol, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact ⟨rfl, rfl⟩

/-- **`ℂ` Bridge for `M2`'s `sHat`/`tHat` Squier Unitary Cone (`R8.2-GUARD-SC1` & `R8.2-GUARD-MOD12`):** -/
theorem squier_cone_sHat_complex_bridge :
    (∀ a b : ℤ,
      let z : ℂ := squierComplexPoint a b
      z = gaussIntToComplex ⟨b, a⟩ ∧
      Complex.normSq z = ((2 * tHat b - sHat a b + a - b : ℤ) : ℝ) ∧
      (z ^ 2).re = ((sHat a b - (a + b) : ℤ) : ℝ) ∧
      2 * (z ^ 2).im = ((sHat (b - a) (b + a) - 2 * b : ℤ) : ℝ) ∧
      (Complex.normSq z - (z ^ 2).im = ((b - a : ℝ) ^ 2) ∧
       Complex.normSq z + (z ^ 2).im = ((b + a : ℝ) ^ 2) ∧
       ((z ^ 2).re) ^ 2 + ((z ^ 2).im) ^ 2 = (Complex.normSq z) ^ 2 ∧
       ((z ^ 2).re) ^ 2 - ((z ^ 2).im) ^ 2 = ((b : ℝ) ^ 4 + (a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ∧
      (4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2 ↔ b ^ 4 + a ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
      (((z ^ 2).re) ^ 2 > ((z ^ 2).im) ^ 2 ↔ b ^ 4 + a ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
      (z ≠ 0 →
        (z ^ 2).re = ‖z‖ ^ 2 * Real.cos (2 * Complex.arg z) ∧
        (z ^ 2).im = ‖z‖ ^ 2 * Real.sin (2 * Complex.arg z) ∧
        (((z ^ 2).re) ^ 2 > ((z ^ 2).im) ^ 2 ↔ |Real.cos (2 * Complex.arg z)| > |Real.sin (2 * Complex.arg z)|))) ∧
    (∀ {p : ℕ} {a b : ℤ}, Nat.Prime p → 5 ≤ p → Complex.normSq (squierComplexPoint a b) = (p : ℝ) →
      p % 4 = 1 ∧ (p % 12 = 1 ↔ ((3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b)) ∧ (p % 12 = 5 ↔ (¬ ((3 : ℤ) ∣ a) ∧ ¬ ((3 : ℤ) ∣ b)))) ∧
    (∀ {n : ℕ}, 1 ≤ n → Nat.Coprime n 6 →
      (-1 : ℤ) ^ Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.omegaZSqrt3 n = chi4Int (n : ℤ) * chi3Int (n : ℤ)) := by
  refine ⟨fun a b => ?_, fun {p a b} hp hp5 hns => ?_, fun hn hcop => ?_⟩
  · have hbr := Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.squier_cone_sHat_gauss_bridge a b; dsimp only at hbr
    have hz_eq : squierComplexPoint a b = gaussIntToComplex ⟨b, a⟩ := by
      unfold squierComplexPoint; change (b : ℂ) + (a : ℂ) * Complex.I = (b : ℂ) + Complex.I * (a : ℂ); ring
    have hns_eq : Complex.normSq (squierComplexPoint a b) = ((2 * tHat b - sHat a b + a - b : ℤ) : ℝ) := by
      rw [hz_eq, gaussIntToComplex_normSq, hbr.1]
    have hsq_g : gaussIntToComplex (⟨b, a⟩ ^ 2) = squierComplexPoint a b ^ 2 := by rw [hz_eq, map_pow]
    have hre_z : (squierComplexPoint a b ^ 2).re = (((⟨b, a⟩ : GaussInt) ^ 2).re : ℝ) := by rw [← hsq_g, (g2c_re_im _).1]
    have him_z : (squierComplexPoint a b ^ 2).im = (((⟨b, a⟩ : GaussInt) ^ 2).im : ℝ) := by rw [← hsq_g, (g2c_re_im _).2]
    have hre_eq : (squierComplexPoint a b ^ 2).re = ((sHat a b - (a + b) : ℤ) : ℝ) := by rw [hre_z, hbr.2.1]
    have him_eq : 2 * (squierComplexPoint a b ^ 2).im = ((sHat (b - a) (b + a) - 2 * b : ℤ) : ℝ) := by
      rw [him_z]; exact_mod_cast hbr.2.2.1
    have hns_raw : Complex.normSq (squierComplexPoint a b) = (b : ℝ) ^ 2 + (a : ℝ) ^ 2 := by
      rw [hz_eq, gaussIntToComplex_normSq]; unfold gaussNormSq; push_cast; ring
    have hre_raw : (squierComplexPoint a b ^ 2).re = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by rw [hre_eq, sHat_sub_add]; push_cast; ring
    have him_raw : (squierComplexPoint a b ^ 2).im = 2 * (b : ℝ) * (a : ℝ) := by
      have h2 : 2 * (squierComplexPoint a b ^ 2).im = 4 * (b : ℝ) * (a : ℝ) := by rw [him_eq, ← four_mul_eq_sHat_sub]; push_cast; ring
      linarith
    have hiff_C : ((squierComplexPoint a b ^ 2).re) ^ 2 > ((squierComplexPoint a b ^ 2).im) ^ 2 ↔ b ^ 4 + a ^ 4 > 6 * a ^ 2 * b ^ 2 := by
      rw [hre_z, him_z]
      exact ⟨fun h => hbr.2.2.2.2.2.mp (by exact_mod_cast h), fun h => by exact_mod_cast hbr.2.2.2.2.2.mpr h⟩
    refine ⟨hz_eq, hns_eq, hre_eq, him_eq, ⟨by rw [hns_raw, him_raw]; ring, by rw [hns_raw, him_raw]; ring,
      by rw [hre_raw, him_raw, hns_raw]; ring, by rw [hre_raw, him_raw]; ring⟩, hbr.2.2.2.2.1, hiff_C, fun hz => ?_⟩
    obtain ⟨hpr, hpi⟩ := complex_sq_polar (squierComplexPoint a b)
    have hr2 : 0 < (‖squierComplexPoint a b‖ ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
    refine ⟨hpr, hpi, ?_⟩; rw [hpr, hpi, mul_pow, mul_pow, gt_iff_lt]
    have h_iff : (‖squierComplexPoint a b‖ ^ 2) ^ 2 * Real.sin (2 * Complex.arg (squierComplexPoint a b)) ^ 2 <
        (‖squierComplexPoint a b‖ ^ 2) ^ 2 * Real.cos (2 * Complex.arg (squierComplexPoint a b)) ^ 2 ↔
        Real.sin (2 * Complex.arg (squierComplexPoint a b)) ^ 2 < Real.cos (2 * Complex.arg (squierComplexPoint a b)) ^ 2 :=
      ⟨fun h => lt_of_mul_lt_mul_left h hr2.le, fun h => mul_lt_mul_of_pos_left h hr2⟩
    rw [h_iff, ← sq_abs (Real.cos (2 * Complex.arg (squierComplexPoint a b))), ← sq_abs (Real.sin (2 * Complex.arg (squierComplexPoint a b)))]
    exact ⟨fun h => by nlinarith [abs_nonneg (Real.cos (2 * Complex.arg (squierComplexPoint a b))), abs_nonneg (Real.sin (2 * Complex.arg (squierComplexPoint a b)))],
      fun h => by nlinarith [abs_nonneg (Real.cos (2 * Complex.arg (squierComplexPoint a b))), abs_nonneg (Real.sin (2 * Complex.arg (squierComplexPoint a b)))]⟩
  · have hsum : (p : ℤ) = a ^ 2 + b ^ 2 := by
      have hz_eq : squierComplexPoint a b = gaussIntToComplex ⟨b, a⟩ := by
        unfold squierComplexPoint; change (b : ℂ) + (a : ℂ) * Complex.I = (b : ℂ) + Complex.I * (a : ℂ); ring
      rw [hz_eq, gaussIntToComplex_normSq] at hns; unfold gaussNormSq at hns; dsimp only at hns
      push_cast at hns; exact Int.cast_injective (by push_cast; linarith : ((p : ℤ) : ℝ) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ))
    exact Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.squier_mod12_r1_vs_r5_split hp hp5 hsum
  · exact Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.r8_2_guard_mod12_chi12_parity_lock hn hcop

-- SECTION 6: MASTER SUMMARY THEOREM (`M9`)
/-- **Master Summary Theorem (`Matched2DThetaWaxmanBeyondOneBridge`, `M9`):**
    Unifies scale-matched 2D Hecke-theta vs `H_{π,e}` bandpass & `R6-GUARD-KS2`, `Var(S_split) = Diag + OffDiag`
    & `BeyondWaxmanFPSKRestorationContract`, weight-`12k` unit invariance & `ColumnLatticeClock` / Mod-12 /
    2D scan-line `tR_g → tS_g + tC_g` transfer, 2D `#028` `Model-B r = -1` smooth isolation, and the `ℂ`
    Squier unitary cone bridge (`R8.2-GUARD-SC1` & `R8.2-GUARD-MOD12`). -/
theorem matched_2d_theta_waxman_beyond_one_summary :
    (∀ (k : ℕ) (α L_avg : ℝ),
      let X_α := matchedThetaScale α L_avg; let X_can := canonicalScale α L_avg; let sX := Real.sqrt X_α
      (∀ (π : GaussInt), π ≠ 0 → ∀ {e : ℕ}, 1 ≤ e →
        let clk_e := gaussPowClock π e; let clk_prev := gaussPowClock π (e - 1)
        (∑' p : ℤ × ℤ, (bandpass2D (gaussNormSq π) clk_e clk_prev p.1 p.2 : ℂ) *
            Complex.exp (-((gaussNormSq ⟨p.1, p.2⟩ : ℝ) : ℂ) / (X_can : ℂ))) =
          ((X_α / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0
              else gaussUnitDecay (clockDualFreqX clk_e sX mn.1) * gaussUnitDecay (clockDualFreqY clk_e sX mn.1 mn.2)) ∧
      (1 ≤ k → (4 : ℂ) * ∑' z : {z : GaussInt // gaussInPrimaryQ1 z},
          (gaussIntToComplex z.1) ^ (4 * k) * Complex.exp (-((gaussNormSq z.1 : ℝ) : ℂ) / (X_can : ℂ)) =
          ((X_α ^ (4 * k + 1) * heckeTheta4k k X_α : ℝ) : ℂ)) ∧
      (0 < L_avg → 1 < alphaThresh L_avg ∧ inertTwoOffset L_avg < 0)) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (P : Finset ℕ) (c φ : ℕ → ℝ),
      ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (splitPrimeCosSum P c φ k) ^ 2 =
        splitVarianceDiag K P c φ + splitVarianceOffDiag K P c φ) ∧
    (∀ (C : SymplecticOneLevelDensityChannels), BeyondWaxmanFPSKRestorationContract C →
      ∀ {L_avg : ℝ}, 0 < L_avg →
        Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K (alphaThresh L_avg) + C.splitOffDiagHann K (alphaThresh L_avg)) atTop
          (𝓝 (1 / (2 * alphaThresh L_avg)))) ∧
    ((∀ m k : ℕ, (zeta12C ^ m) ^ (12 * k) = 1) ∧
      (∀ (R_A S_A C_A R_B S_B C_B : GaussInt), R_B = R_A →
        R_B * S_B ^ 2 * C_B ^ 3 - R_A * S_A ^ 2 * C_A ^ 3 =
          (sHat S_A S_B - (S_A + S_B)) * R_B * C_A ^ 3 +
            (C_B - C_A) * (2 * tHat C_B - sHat C_A C_B + C_A - C_B + C_A * C_B) * R_B * S_B ^ 2) ∧
      (∀ (clk : ColumnLatticeClock) (x y : ℤ),
        columnLatticePulse clk x y = Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.columnLatticePulse (toM2Clock clk) x y)) ∧
    (∀ (m : ℕ) {s : ℂ}, 1 < s.re → ∀ (X : ℝ) (φ : ℝ → ℂ), (∀ u : ℝ, 0 ≤ u → ‖φ u‖ ≤ 1) → 0 < X →
      let wQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s)
      let wS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
      ((∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then
          (if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X)) else 0) +
        (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) =
          2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) ∧
      ((∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then
          (if ∀ π, isEisenPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X)) else 0) +
        (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) =
          2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0)) ∧
    (∀ (a b : ℤ), squierComplexPoint a b ≠ 0 →
      (((squierComplexPoint a b ^ 2).re) ^ 2 > ((squierComplexPoint a b ^ 2).im) ^ 2 ↔
        |Real.cos (2 * Complex.arg (squierComplexPoint a b))| > |Real.sin (2 * Complex.arg (squierComplexPoint a b))|) ∧
      (4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2 ↔ b ^ 4 + a ^ 4 > 6 * a ^ 2 * b ^ 2)) := by
  refine ⟨fun k α L_avg => let h := matched_2d_theta_bandpass_and_r6_guard_ks2 k α L_avg; ⟨fun π hπ {e} he => h.1 π hπ he, h.2.2.1.1, fun hL => ⟨(h.2.2.2 hL).1, (h.2.2.2 hL).2.1⟩⟩,
    fun {K} hK P c φ => (waxman_beyond_one_band_variance_bridge.1 hK P c φ).1,
    fun C hC {L_avg} hL => (waxman_beyond_one_band_variance_bridge.2.2 C hC hL).2,
    ⟨zeta12C_powers_and_unit_invariance.2.2.2.2.2.2.2.1, fun R_A S_A C_A R_B S_B C_B hR => (gauss_scanline_tR_to_tS_add_tC_transfer R_A S_A C_A R_B S_B C_B).2.2.1 hR |>.2.1,
      fun clk x y => (columnLatticeClock_m2_equiv_and_mod12.2.2.1 clk x y).2.2⟩,
    fun m {s} hs X φ hbd hX => smooth_modelB_neg_one_2d_isolation.2.1 m hs X φ hbd hX,
    fun a b hz => let h := squier_cone_sHat_complex_bridge.1 a b; ⟨(h.2.2.2.2.2.2.2 hz).2.2, h.2.2.2.2.2.1⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.Matched2DThetaWaxmanBeyondOneBridge
