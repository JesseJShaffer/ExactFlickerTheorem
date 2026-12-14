module

public import RiemannHypothesis.Research.ComplexSmoothFlickerPrimaryPrelims
public import Mathlib.Analysis.Fourier.PoissonSummation

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerAndPseudoAbsorberBridge

@[expose] public section
open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators FourierTransform
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims ExactFlickerTheorem.RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
open FlickerWaveform.PrimeFlicker_Definitions (clockPhaseNat)
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerPrimaryPrelims
export ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerPrimaryPrelims
  (gaussPrimaryPart_sq_inj_on_Q1 eisenPrimaryPart_sq_inj_on_S6
   ringPSSQ ringEvenPB ringMixedEven ringEvenOmega ringSQA ringPureP2
   q1_kPowerAbsorber_exists_unique s6_kPowerAbsorber_exists_unique)

/-! # ComplexSmoothFlicker & 2D Pseudo-Absorber Analytic Bridge
1. 2D `ColumnLatticeClock` pulse-level Poisson summation & `H_{π,e}` bandpass annihilation.
2. 2D `PS_SQ` Hecke-theta closed forms (`ℤ[i]` weight `4k` & `ℤ[ω]` weight `6k` zero phase drift).
3. 2D exact smooth square-dilated convolution on `Q₁`/`S₆` & `Model-B r = -1` cancellation.
4. 2D smooth Newton–Girard `P-2` & all-`k` absorber Euler decoupling (`(s, m) ↦ (k s, k m)`). -/

-- SECTION 1: 2D `ColumnLatticeClock` POISSON SUMMATION & `H_{π,e}` BANDPASS ANNIHILATION
noncomputable def clockDualFreqX (clk : ColumnLatticeClock) (X : ℝ) (m : ℤ) : ℝ := (m : ℝ) * X / (clk.period : ℝ)
noncomputable def clockDualFreqY (clk : ColumnLatticeClock) (Y : ℝ) (m n : ℤ) : ℝ := ((n : ℝ) - (m : ℝ) * (clk.advance : ℝ) / (clk.period : ℝ)) * Y / (clk.row_step : ℝ)
def isDualSublatticeMode (clk_e clk_prev : ColumnLatticeClock) (m n : ℤ) : Prop :=
  let dP : ℤ := ((clk_e.period / clk_prev.period : ℕ) : ℤ); let dR : ℤ := ((clk_e.row_step / clk_prev.row_step : ℕ) : ℤ); dP ∣ m ∧ dR ∣ (n - (m / dP) * (((clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * dR) / (clk_prev.period : ℤ)))
def dualGaussMode (q₁ q₂ : GaussInt) (m n : ℤ) : GaussInt := ⟨m * q₂.im - n * q₁.im, n * q₁.re - m * q₂.re⟩
private lemma fourier_affine_comp {φ : ℝ → ℂ} {c d : ℝ} (hc : 0 < c) (ξ : ℝ) : 𝓕 (fun u : ℝ => φ (c * u + d)) ξ = ((1 / c : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ * (d / c) : ℝ) : ℂ)) * 𝓕 φ (ξ / c) := by
  rw [Real.fourier_real_eq_integral_exp_smul]; simp_rw [smul_eq_mul]; let G : ℝ → ℂ := fun y => Complex.exp (((-2 * Real.pi * y * (ξ / c) : ℝ) : ℂ) * Complex.I) * φ y
  rw [show (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * φ (c * u + d)) = fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ξ * (d / c) : ℝ) : ℂ)) * G (c * u + d) from funext fun u => by
    dsimp only [G]; rw [← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; field_simp [hc.ne']; ring, MeasureTheory.integral_const_mul,
    show (∫ u : ℝ, G (c * u + d)) = ∫ u : ℝ, G (c * (u + d / c)) from integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [show c * u + d = c * (u + d / c) by field_simp [hc.ne']]),
    integral_add_right_eq_self (fun u : ℝ => G (c * u)) (d / c), Measure.integral_comp_mul_left G c, abs_of_pos (inv_pos.mpr hc), Complex.real_smul, one_div,
    show (∫ y : ℝ, G y) = 𝓕 φ (ξ / c) from (by rw [Real.fourier_real_eq_integral_exp_smul]; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [G]; rw [smul_eq_mul]))]; ring
private lemma fourier_mod_affine_comp {φ : ℝ → ℂ} {c d ω : ℝ} (hc : 0 < c) (ξ : ℝ) : 𝓕 (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ω * u : ℝ) : ℂ)) * φ (c * u + d)) ξ = ((1 / c : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((ξ - ω) * (d / c) : ℝ) : ℂ)) * 𝓕 φ ((ξ - ω) / c) := by
  rw [← fourier_affine_comp hc (ξ - ω), Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]; exact integral_congr_ae (Eventually.of_forall fun u => by simp only [smul_eq_mul]; rw [← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring)
private lemma tendsto_affine_cocompact {c d : ℝ} (hc : 0 < c) : Tendsto (fun u : ℝ => c * u + d) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]; exact ⟨((tendsto_id.const_mul_atBot hc).atBot_add tendsto_const_nhds).mono_right le_sup_left, ((tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds).mono_right le_sup_right⟩
private lemma isBigO_abs_affine_rpow {c d b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) : (fun u : ℝ => |c * u + d| ^ (-b)) =O[cocompact ℝ] fun u : ℝ => |u| ^ (-b) := by
  have hbound : ∀ u : ℝ, 2 * |d| / c + 1 ≤ |u| → ‖|c * u + d| ^ (-b)‖ ≤ ((c / 2) ^ (-b) + 1) * ‖|u| ^ (-b)‖ := fun u hu' => by
    have h0 : 0 ≤ 2 * |d| / c := by positivity
    have hu1 : 1 ≤ |u| := by linarith
    have htri := abs_sub_abs_le_abs_sub (c * u) (-d)
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hc] at htri
    have hd_le : |d| ≤ (c / 2) * |u| := by
      have h2 : 2 * |d| / c ≤ |u| := by linarith
      rw [div_le_iff₀ hc] at h2
      linarith
    have hcm : (c / 2) * |u| ≤ |c * u + d| := by
      calc (c / 2) * |u| = c * |u| - (c / 2) * |u| := by ring
        _ ≤ c * |u| - |d| := by linarith [hd_le]
        _ ≤ |c * u + d| := htri
    have hrp := Real.rpow_le_rpow_of_nonpos (show 0 < (c / 2) * |u| by positivity) hcm (neg_nonpos.mpr hb)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hrp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [Asymptotics.isBigO_iff]
  refine ⟨((c / 2) ^ (-b)) + 1, ?_⟩
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-(2 * |d| / c + 1))] with u hu
    exact hbound u ((by linarith : 2 * |d| / c + 1 ≤ -u).trans (neg_le_abs u))
  · filter_upwards [eventually_ge_atTop (2 * |d| / c + 1)] with u hu
    exact hbound u (hu.trans (le_abs_self u))
private lemma bounded_isBigO_rpow_global {f : ℝ → ℂ} {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M) {b : ℝ} (hb : 0 ≤ b) (hdec : f =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖f y‖ ≤ C * (max 1 |y|) ^ (-b) := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hdec; rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, eventually_atBot, eventually_atTop] at hC₁; obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hC₁; set R : ℝ := max 1 (max (-R₁) R₂); have hR1 : 1 ≤ R := le_max_left _ _; refine ⟨max |C₁| (max 0 M * R ^ b), le_max_of_le_left (abs_nonneg _), fun y => ?_⟩; by_cases hy : R ≤ |y|
  · have hy_ev : ‖f y‖ ≤ C₁ * ‖|y| ^ (-b)‖ := (le_or_gt 0 y).elim (fun h0 => by rw [abs_of_nonneg h0] at hy; exact hR₂ y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy)) (fun h0 => by rw [abs_of_neg h0] at hy; exact hR₁ y (by linarith [le_max_left (-R₁) R₂, le_max_right (1 : ℝ) (max (-R₁) R₂)]))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at hy_ev; rw [max_eq_right (hR1.trans hy)]; exact hy_ev.trans (mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans (le_max_left _ _)) (by positivity))
  · have hm_eq : max 0 M = (max 0 M * R ^ b) * R ^ (-b) := by rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
    exact ((hM y).trans (le_max_right _ _)).trans (hm_eq.trans_le (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) (max_le hR1 (not_le.mp hy).le) (by linarith)) (by positivity) (by positivity)))
private lemma continuous_rpow_bounds {φ : ℝ → ℂ} (hcont : Continuous φ) {b : ℝ} (hb : 1 < b) (hφ : φ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF : 𝓕 φ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) : (∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖φ y‖ ≤ C * (max 1 |y|) ^ (-b)) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ‖𝓕 φ ξ‖ ≤ C * (max 1 |ξ|) ^ (-b)) := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hφ; rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, eventually_atBot, eventually_atTop] at hC₁; obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hC₁; set R : ℝ := max 1 (max (-R₁) R₂); have hInt : Integrable φ := by
    have hIoi : IntegrableOn φ (Set.Ioi R) := ((integrableOn_Ioi_rpow_of_lt (by linarith : -b < -1) (by positivity : 0 < R)).const_mul C₁).mono' hcont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; have hy' := hR₂ y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Set.mem_Ioi.mp hy).le); rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _), abs_of_pos (lt_of_lt_of_le (by positivity) (Set.mem_Ioi.mp hy).le)] at hy')
    have hIio' : IntegrableOn (φ ∘ fun y : ℝ => -y) (Set.Ioi R) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -b < -1) (by positivity : 0 < R)).const_mul C₁).mono' (hcont.comp continuous_neg).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; have hy' := hR₁ (-y) (by linarith [le_max_left (-R₁) R₂, le_max_right (1 : ℝ) (max (-R₁) R₂), Set.mem_Ioi.mp hy]); rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (-y)) _), abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) (Set.mem_Ioi.mp hy).le)] at hy'; exact hy')
    have hIio : IntegrableOn φ (Set.Iio (-R)) :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iio (-R)) (f := φ)).mp (by
        have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (-R)) = Set.Ioi R := by ext y; simp
        rw [hpre]; exact hIio')
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Ioi R ∪ Set.Icc (-R) R ∪ Set.Iio (-R) from (by ext y; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Icc, Set.mem_Iio, Set.mem_univ, true_iff]; by_cases h1 : R < y <;> [exact Or.inl (Or.inl h1); (by_cases h2 : y < -R <;> [exact Or.inr h2; exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)])])]; exact (hIoi.union hcont.continuousOn.integrableOn_Icc).union hIio
  have hF_bd : ∀ ξ : ℝ, ‖𝓕 φ ξ‖ ≤ ∫ u : ℝ, ‖φ u‖ := fun ξ => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun u => by
      dsimp only; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Set.Icc (-R) R)
  have hφ_bd : ∀ y : ℝ, ‖φ y‖ ≤ max M₀ (|C₁| * 1) := fun y => by
    by_cases hy : |y| ≤ R
    · exact (hM₀ y (abs_le.mp hy)).trans (le_max_left _ _)
    · have hyR := (not_le.mp hy).le
      have hy_ev : ‖φ y‖ ≤ C₁ * ‖|y| ^ (-b)‖ := (le_or_gt 0 y).elim
        (fun h0 => by rw [abs_of_nonneg h0] at hyR; exact hR₂ y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hyR))
        (fun h0 => by rw [abs_of_neg h0] at hyR; exact hR₁ y (by linarith [le_max_left (-R₁) R₂, le_max_right (1 : ℝ) (max (-R₁) R₂)]))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at hy_ev
      exact (hy_ev.trans (mul_le_mul (le_abs_self C₁) (by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one ((le_max_left _ _).trans hyR) (by linarith)) (by positivity) (abs_nonneg _))).trans (le_max_right _ _)
  exact ⟨bounded_isBigO_rpow_global hφ_bd (zero_lt_one.trans hb).le hφ, bounded_isBigO_rpow_global hF_bd (zero_lt_one.trans hb).le hF⟩
private lemma shifted_rpow_finset_sum_le {f : ℝ → ℂ} {C b c : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (hc : 0 < c) (hbd : ∀ y : ℝ, ‖f y‖ ≤ C * (max 1 |y|) ^ (-b)) (θ : ℝ) (S : Finset ℤ) : ∑ n ∈ S, ‖f (c * (n : ℝ) + θ)‖ ≤ C * (3 + (c / 2) ^ (-b) * ∑' m : ℤ, (|m| : ℝ) ^ (-b)) := by
  set k₀ : ℤ := Int.floor (θ / c); set δ : ℝ := θ / c - (k₀ : ℝ); have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Int.floor_le _); have hδ1 : δ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _); have hsum_int : Summable fun m : ℤ => (|m| : ℝ) ^ (-b) := (Real.summable_abs_int_rpow hb).congr fun m => by simp
  have hterm : ∀ n : ℤ, ‖f (c * (n : ℝ) + θ)‖ ≤ C * ((if |n + k₀| ≤ 1 then (1 : ℝ) else 0) + (c / 2) ^ (-b) * (|n + k₀| : ℝ) ^ (-b)) := fun n => by
    set m : ℤ := n + k₀; refine (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hC); rw [show c * (n : ℝ) + θ = c * ((m : ℝ) + δ) by dsimp only [m, δ]; push_cast; field_simp [hc.ne']; ring]; by_cases hm : |m| ≤ 1
    · rw [ite_true_of hm]
      have h1 : (max 1 |c * ((m : ℝ) + δ)|) ^ (-b) ≤ 1 := by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_max_left 1 |c * ((m : ℝ) + δ)|) (by linarith)
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_false_of hm, zero_add]; have hm2 : (2 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.add_one_le_of_lt (not_le.mp hm)
      have hm_abs : |(m : ℝ)| / 2 ≤ |(m : ℝ) + δ| := by have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-δ); rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hδ0] at htri; linarith
      have hle_max : (c / 2) * |(m : ℝ)| ≤ max 1 |c * ((m : ℝ) + δ)| := by
        have h1 : (c / 2) * |(m : ℝ)| ≤ |c * ((m : ℝ) + δ)| := by
          calc (c / 2) * |(m : ℝ)| = c * (|(m : ℝ)| / 2) := by ring
            _ ≤ c * |(m : ℝ) + δ| := mul_le_mul_of_nonneg_left hm_abs hc.le
            _ = |c * ((m : ℝ) + δ)| := by rw [abs_mul, abs_of_pos hc]
        exact h1.trans (le_max_right _ _)
      have hrp := Real.rpow_le_rpow_of_nonpos (show 0 < (c / 2) * |(m : ℝ)| by positivity) hle_max (neg_nonpos.mpr (zero_lt_one.trans hb).le)
      rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hrp
      exact hrp.trans_eq (congrArg _ (congrArg (fun x => x ^ (-b)) (by dsimp only [m]; push_cast; rfl)))
  refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_; rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hC; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; have hS1 : (∑ n ∈ S, if |n + k₀| ≤ 1 then (1 : ℝ) else 0) ≤ 3 := by
    rw [← Finset.sum_image (f := fun m : ℤ => if |m| ≤ 1 then (1 : ℝ) else 0) (fun a _ b _ h => add_right_cancel h), ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => zero_le_one).trans (by norm_num : ∑ _ ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ≤ 3); have habs := (Finset.mem_filter.mp hm).2; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (le_or_gt m 0).elim (fun h0 => if hm0 : m = 0 then Or.inr (Or.inl hm0) else Or.inl (by have hmneg : m + 1 ≤ 0 := Int.lt_iff_add_one_le.mp (lt_of_le_of_ne h0 hm0); rw [abs_of_neg (lt_of_le_of_ne h0 hm0)] at habs; linarith)) (fun h0 => Or.inr (Or.inr (by rw [abs_of_pos h0] at habs; linarith)))
  have hS2 : ∑ n ∈ S, (|n + k₀| : ℝ) ^ (-b) ≤ ∑' m : ℤ, (|m| : ℝ) ^ (-b) := by
    have heq_s2 : (∑ n ∈ S, (|(n : ℝ) + (k₀ : ℝ)|) ^ (-b)) = ∑ m ∈ S.image (· + k₀), (|(m : ℝ)|) ^ (-b) := by
      rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]; exact Finset.sum_congr rfl fun n _ => by push_cast; rfl
    rw [heq_s2]; exact hsum_int.sum_le_tsum _ fun _ _ => by positivity
  gcongr
private lemma summable_of_rpow_global_bound {f : ℝ → ℂ} {C b c : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (hc : 0 < c) (hbd : ∀ y : ℝ, ‖f y‖ ≤ C * (max 1 |y|) ^ (-b)) (θ : ℝ) : Summable fun n : ℤ => ‖f (c * (n : ℝ) + θ)‖ :=
  summable_of_sum_le (c := C * (3 + (c / 2) ^ (-b) * ∑' m : ℤ, (|m| : ℝ) ^ (-b))) (fun _ => norm_nonneg _) fun S => shifted_rpow_finset_sum_le hC hb hc hbd θ S
private lemma summable_prod_of_uniform_col (A : ℤ → ℝ) (B : ℤ → ℤ → ℝ) (hA0 : ∀ m, 0 ≤ A m) (hB0 : ∀ m n, 0 ≤ B m n) (hAsum : Summable A) {K : ℝ} (hK0 : 0 ≤ K) (hBbd : ∀ m (S : Finset ℤ), ∑ n ∈ S, B m n ≤ K) : Summable (fun p : ℤ × ℤ => A p.1 * B p.1 p.2) :=
  summable_of_sum_le (c := K * ∑' m : ℤ, A m) (fun p => mul_nonneg (hA0 p.1) (hB0 p.1 p.2)) fun u =>
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := (u.image Prod.fst) ×ˢ (u.image Prod.snd)) (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩) fun _ _ _ => mul_nonneg (hA0 _) (hB0 _ _)).trans_eq (by rw [Finset.sum_product]; exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum (u.image Prod.snd) (B m) (A m)).symm)).trans
      ((Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hBbd m _) (hA0 m)).trans (by rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hAsum.sum_le_tsum _ fun _ _ => hA0 _) hK0))
/-- **2D `ColumnLatticeClock` Pulse-Level Poisson Summation:** transforms `depthPulse2D` over `ℤ (period, 0) + ℤ (advance, row_step)` into dual lattice modes. -/
theorem columnLatticeClock_poisson_2D (clk : ColumnLatticeClock) (hr : 0 < clk.row_step) (hp : 0 < clk.period) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {φ₁ φ₂ : ℝ → ℂ} (hc1 : Continuous φ₁) (hc2 : Continuous φ₂) {b : ℝ} (hb : 1 < b) (hφ1 : φ₁ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF1 : 𝓕 φ₁ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) (hφ2 : φ₂ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF2 : 𝓕 φ₂ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) : (∑' p : ℤ × ℤ, (depthPulse2D clk p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) = ((X * Y / ((clk.period * clk.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, 𝓕 φ₁ (clockDualFreqX clk X mn.1) * 𝓕 φ₂ (clockDualFreqY clk Y mn.1 mn.2) ∧ Summable (fun p : ℤ × ℤ => (depthPulse2D clk p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) ∧ Summable (fun mn : ℤ × ℤ => 𝓕 φ₁ (clockDualFreqX clk X mn.1) * 𝓕 φ₂ (clockDualFreqY clk Y mn.1 mn.2)) := by
  obtain ⟨⟨C₁, hC1, hbd1⟩, ⟨C₁', hC1', hbdF1⟩⟩ := continuous_rpow_bounds hc1 hb hφ1 hF1; obtain ⟨⟨C₂, hC2, hbd2⟩, ⟨C₂', hC2', hbdF2⟩⟩ := continuous_rpow_bounds hc2 hb hφ2 hF2; have hb0 : 0 ≤ b := (zero_lt_one.trans hb).le; have hP_pos : (0 : ℝ) < (clk.period : ℝ) := (by exact_mod_cast hp); have hR_pos : (0 : ℝ) < (clk.row_step : ℝ) := by exact_mod_cast hr
  let L : ℤ × ℤ → ℤ × ℤ := fun qk => ((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2, (clk.row_step : ℤ) * qk.2); have hL_inj : Function.Injective L := fun x₁ x₂ h => by have hy := Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hr.ne') (congrArg Prod.snd h); have hx := congrArg Prod.fst h; dsimp only [L] at hx; rw [hy] at hx; exact Prod.ext (Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hp.ne') (by linarith)) hy
  have hlat_eq : ∀ qk : ℤ × ℤ, (depthPulse2D clk (L qk).1 (L qk).2 : ℂ) = 1 := fun qk => by unfold depthPulse2D; rw [(columnLatticePulse_eq_one_iff hr hp _ _).mpr ((inColumnLattice_iff_rowScan hr _ _).mp ⟨qk.1, qk.2, rfl, rfl⟩), Int.cast_one]
  let G : ℤ × ℤ → ℂ := fun p => (depthPulse2D clk p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)
  have hG_primal : (∑' p : ℤ × ℤ, G p) = ∑' qk : ℤ × ℤ, φ₁ (((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * qk.2 : ℝ) / Y) := by
    have h1 : (∑' qk : ℤ × ℤ, G (L qk)) = ∑' qk : ℤ × ℤ, φ₁ (((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * qk.2 : ℝ) / Y) :=
      tsum_congr fun qk => by dsimp only [G, L]; rw [hlat_eq qk, one_mul]; push_cast; rfl
    rw [← h1]
    exact (hL_inj.tsum_eq (f := G) fun ⟨x, y⟩ hx => by
      rw [Function.mem_support] at hx
      by_cases hp1 : depthPulse2D clk x y = 1
      · obtain ⟨q, k, hxq, hyk⟩ := (inColumnLattice_iff_rowScan hr x y).mpr ((columnLatticePulse_eq_one_iff hr hp x y).mp hp1); exact ⟨(q, k), Prod.ext hxq.symm hyk.symm⟩
      · exfalso; apply hx; dsimp only [G]; rw [(depthPulse2D_eq_zero_or_one hr hp x y).resolve_right hp1, Int.cast_zero, zero_mul, zero_mul]).symm
  have hsum_φ2 : Summable fun k : ℤ => ‖φ₂ ((clk.row_step : ℝ) / Y * (k : ℝ) + 0)‖ := summable_of_rpow_global_bound hC2 hb (div_pos hR_pos hY) hbd2 0
  have hsum_qk : Summable fun qk : ℤ × ℤ => φ₁ (((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * qk.2 : ℝ) / Y) := by
    have hcol : Summable fun kq : ℤ × ℤ => ‖φ₂ (((clk.row_step : ℤ) * kq.1 : ℝ) / Y)‖ * ‖φ₁ (((clk.period : ℤ) * kq.2 + (clk.advance : ℤ) * kq.1 : ℝ) / X)‖ :=
      summable_prod_of_uniform_col (fun k => ‖φ₂ (((clk.row_step : ℤ) * k : ℝ) / Y)‖) (fun k q => ‖φ₁ (((clk.period : ℤ) * q + (clk.advance : ℤ) * k : ℝ) / X)‖) (fun _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (hsum_φ2.congr fun k => by simp only [add_zero]; congr 2; push_cast; ring) (by positivity)
        (fun k S => le_of_eq_of_le (Finset.sum_congr rfl fun q _ => by congr 2; push_cast; ring) (shifted_rpow_finset_sum_le hC1 hb (div_pos hP_pos hX) hbd1 (((clk.advance : ℝ) * (k : ℝ)) / X) S))
    have hnorm_swap : Summable fun kq : ℤ × ℤ => ‖φ₁ (((clk.period : ℤ) * (Equiv.prodComm ℤ ℤ kq).1 + (clk.advance : ℤ) * (Equiv.prodComm ℤ ℤ kq).2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * (Equiv.prodComm ℤ ℤ kq).2 : ℝ) / Y)‖ :=
      hcol.congr fun ⟨k, q⟩ => by dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; rw [mul_comm, ← norm_mul]
    exact (((Equiv.prodComm ℤ ℤ).summable_iff (f := fun qk : ℤ × ℤ => ‖φ₁ (((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * qk.2 : ℝ) / Y)‖)).mp hnorm_swap).of_norm
  have hsum_G : Summable G := (hL_inj.summable_iff (f := G) fun p hp' => by
    dsimp only [G]
    have hnp1 : depthPulse2D clk p.1 p.2 ≠ 1 := fun h1 => by obtain ⟨q, k, hq, hk⟩ := (inColumnLattice_iff_rowScan hr p.1 p.2).mpr ((columnLatticePulse_eq_one_iff hr hp p.1 p.2).mp h1); exact hp' ⟨(q, k), Prod.ext hq.symm hk.symm⟩
    rw [(depthPulse2D_eq_zero_or_one hr hp p.1 p.2).resolve_right hnp1, Int.cast_zero, zero_mul, zero_mul]).mp (hsum_qk.congr fun qk => by dsimp only [G, Function.comp_apply, L]; rw [hlat_eq qk, one_mul]; push_cast; rfl)
  have hsum_F1 : Summable fun m : ℤ => ‖𝓕 φ₁ (clockDualFreqX clk X m)‖ := (summable_of_rpow_global_bound hC1' hb (div_pos hX hP_pos) hbdF1 0).congr fun m => by simp only [add_zero, clockDualFreqX]; congr 2; ring
  have hsum_dual : Summable fun mn : ℤ × ℤ => 𝓕 φ₁ (clockDualFreqX clk X mn.1) * 𝓕 φ₂ (clockDualFreqY clk Y mn.1 mn.2) :=
    ((summable_prod_of_uniform_col (fun m => ‖𝓕 φ₁ (clockDualFreqX clk X m)‖) (fun m n => ‖𝓕 φ₂ (clockDualFreqY clk Y m n)‖) (fun _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hsum_F1 (by positivity)
      (fun m S => le_of_eq_of_le (Finset.sum_congr rfl fun n _ => by simp only [clockDualFreqY]; congr 2; ring) (shifted_rpow_finset_sum_le hC2' hb (div_pos hY hR_pos) hbdF2 (-((m : ℝ) * (clk.advance : ℝ) / (clk.period : ℝ)) * Y / (clk.row_step : ℝ)) S))).congr fun mn => (norm_mul _ _).symm).of_norm
  have hpoi_q : ∀ k : ℤ, (∑' q : ℤ, φ₁ (((clk.period : ℤ) * q + (clk.advance : ℤ) * k : ℝ) / X)) = ((X / (clk.period : ℝ) : ℝ) : ℂ) * ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ)) * 𝓕 φ₁ (clockDualFreqX clk X m) := fun k => by
    set c : ℝ := (clk.period : ℝ) / X; set d : ℝ := (clk.advance : ℝ) * (k : ℝ) / X; have hc_pos : 0 < c := div_pos hP_pos hX; let f : ℝ → ℂ := fun u => φ₁ (c * u + d)
    have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = ((X / (clk.period : ℝ) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ)) * 𝓕 φ₁ (ξ * X / (clk.period : ℝ)) := fun ξ => by
      have h := fourier_affine_comp (φ := φ₁) (d := d) hc_pos ξ; rwa [show (1 / c : ℝ) = X / (clk.period : ℝ) by dsimp only [c]; field_simp [hX.ne', hP_pos.ne'], show d / c = (clk.advance : ℝ) * (k : ℝ) / (clk.period : ℝ) by dsimp only [c, d]; field_simp [hX.ne', hP_pos.ne'], show ξ / c = ξ * X / (clk.period : ℝ) by dsimp only [c]; field_simp [hX.ne', hP_pos.ne']] at h
    have hF_bd1 : 𝓕 f =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b) := by
      have hbo : 𝓕 f =O[cocompact ℝ] fun ξ : ℝ => 𝓕 φ₁ (ξ * X / (clk.period : ℝ)) := Asymptotics.IsBigO.of_bound ‖((X / (clk.period : ℝ) : ℝ) : ℂ)‖ (Eventually.of_forall fun ξ => by
        rw [hFf_eq ξ, norm_mul, norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * ((ξ * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ) = ((2 * Real.pi * (ξ * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
      have hrew : (fun ξ : ℝ => 𝓕 φ₁ (ξ * X / (clk.period : ℝ))) = (fun y => 𝓕 φ₁ y) ∘ (fun ξ => (X / (clk.period : ℝ)) * ξ + 0) := funext fun ξ => by dsimp; ring
      exact hbo.trans (by rw [hrew]; exact (hF1.comp_tendsto (tendsto_affine_cocompact (div_pos hX hP_pos))).trans (isBigO_abs_affine_rpow (div_pos hX hP_pos) hb0))
    have hf_cont : Continuous f := hc1.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hp1 := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont hb ((hφ1.comp_tendsto (tendsto_affine_cocompact hc_pos)).trans (isBigO_abs_affine_rpow hc_pos hb0)) hF_bd1 0; simp only [zero_add] at hp1
    have hf_primal : (∑' q : ℤ, φ₁ (((clk.period : ℤ) * q + (clk.advance : ℤ) * k : ℝ) / X)) = ∑' q : ℤ, f q := tsum_congr fun q => by dsimp only [f, c, d]; congr 1; push_cast; ring
    rw [hf_primal, hp1, ← tsum_mul_left]; exact tsum_congr fun m => by rw [fourier_coe_apply]; simp [hFf_eq m, mul_assoc, clockDualFreqX]
  have hpoi_k : ∀ m : ℤ, (∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ)) * φ₂ (((clk.row_step : ℤ) * k : ℝ) / Y)) = ((Y / (clk.row_step : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, 𝓕 φ₂ (clockDualFreqY clk Y m n) := fun m => by
    set c : ℝ := (clk.row_step : ℝ) / Y; set ω : ℝ := (m : ℝ) * (clk.advance : ℝ) / (clk.period : ℝ); have hc_pos : 0 < c := div_pos hR_pos hY; let g : ℝ → ℂ := fun v => Complex.exp (2 * Real.pi * Complex.I * ((ω * v : ℝ) : ℂ)) * φ₂ (c * v + 0)
    have hFg_eq : ∀ ξ : ℝ, 𝓕 g ξ = ((Y / (clk.row_step : ℝ) : ℝ) : ℂ) * 𝓕 φ₂ ((ξ - ω) * Y / (clk.row_step : ℝ)) := fun ξ => by
      have h := fourier_mod_affine_comp (φ := φ₂) (d := 0) (ω := ω) hc_pos ξ; rwa [zero_div, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, show (1 / c : ℝ) = Y / (clk.row_step : ℝ) by dsimp only [c]; field_simp [hY.ne', hR_pos.ne'], show (ξ - ω) / c = (ξ - ω) * Y / (clk.row_step : ℝ) by dsimp only [c]; field_simp [hY.ne', hR_pos.ne']] at h
    have hg_cont : Continuous g := Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))) (hc2.comp ((continuous_const.mul continuous_id).add continuous_const))
    have hg_bd : g =O[cocompact ℝ] fun v : ℝ => |v| ^ (-b) := (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v => by dsimp only [g]; rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * ((ω * v : ℝ) : ℂ) = ((2 * Real.pi * (ω * v) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]; simp only [one_mul]; exact le_rfl)).trans ((hφ2.comp_tendsto (tendsto_affine_cocompact hc_pos)).trans (isBigO_abs_affine_rpow hc_pos hb0))
    have hFg_rew : (fun ξ : ℝ => 𝓕 φ₂ ((ξ - ω) * Y / (clk.row_step : ℝ))) = (fun y => 𝓕 φ₂ y) ∘ (fun ξ => (Y / (clk.row_step : ℝ)) * ξ + (-(ω * Y / (clk.row_step : ℝ)))) := funext fun ξ => by dsimp; ring
    have hFg_bo : 𝓕 g =O[cocompact ℝ] fun ξ : ℝ => 𝓕 φ₂ ((ξ - ω) * Y / (clk.row_step : ℝ)) := Asymptotics.IsBigO.of_bound ‖((Y / (clk.row_step : ℝ) : ℝ) : ℂ)‖ (Eventually.of_forall fun ξ => by rw [hFg_eq ξ, norm_mul])
    have hFg_bd : 𝓕 g =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b) := hFg_bo.trans (by rw [hFg_rew]; exact (hF2.comp_tendsto (tendsto_affine_cocompact (div_pos hY hR_pos))).trans (isBigO_abs_affine_rpow (div_pos hY hR_pos) hb0))
    have hp2 := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont hb hg_bd hFg_bd 0; simp only [zero_add] at hp2
    have hg_primal : (∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ)) * φ₂ (((clk.row_step : ℤ) * k : ℝ) / Y)) = ∑' k : ℤ, g k := tsum_congr fun k => by dsimp only [g, c, ω]; rw [add_zero]; congr 2 <;> [(congr 2; ring); (push_cast; ring)]
    rw [hg_primal, hp2, ← tsum_mul_left]; exact tsum_congr fun n => by rw [fourier_coe_apply, hFg_eq n]; simp [clockDualFreqY, ω]
  let H : ℤ × ℤ → ℂ := fun km => (Complex.exp (2 * Real.pi * Complex.I * (((km.2 : ℝ) * (((clk.advance : ℝ) * (km.1 : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ)) * 𝓕 φ₁ (clockDualFreqX clk X km.2)) * φ₂ (((clk.row_step : ℤ) * km.1 : ℝ) / Y)
  have hsum_φ2' : Summable fun k : ℤ => ‖φ₂ (((clk.row_step : ℤ) * k : ℝ) / Y)‖ := hsum_φ2.congr fun k => by rw [add_zero]; congr 2; push_cast; ring
  have hsum_H : Summable H := (summable_mul_of_summable_norm hsum_φ2' hsum_F1).norm.of_norm_bounded fun km => by dsimp only [H]; rw [norm_mul, norm_mul, norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (((km.2 : ℝ) * (((clk.advance : ℝ) * (km.1 : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ) = ((2 * Real.pi * ((km.2 : ℝ) * (((clk.advance : ℝ) * (km.1 : ℝ)) / (clk.period : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm ‖𝓕 φ₁ _‖]
  refine ⟨?_, hsum_G, hsum_dual⟩
  have hswap_qk : (∑' qk : ℤ × ℤ, φ₁ (((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * qk.2 : ℝ) / Y)) = ∑' kq : ℤ × ℤ, φ₁ (((clk.period : ℤ) * kq.2 + (clk.advance : ℤ) * kq.1 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * kq.1 : ℝ) / Y) :=
    ((Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => φ₁ (((clk.period : ℤ) * p.1 + (clk.advance : ℤ) * p.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * p.2 : ℝ) / Y))).symm
  have hswap_H : (∑' km : ℤ × ℤ, H km) = ∑' mk : ℤ × ℤ, H (mk.2, mk.1) := ((Equiv.prodComm ℤ ℤ).tsum_eq H).symm
  have hsum_H' : Summable fun mk : ℤ × ℤ => H (mk.2, mk.1) := (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsum_H
  calc (∑' p : ℤ × ℤ, (depthPulse2D clk p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y))
      = ∑' qk : ℤ × ℤ, φ₁ (((clk.period : ℤ) * qk.1 + (clk.advance : ℤ) * qk.2 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * qk.2 : ℝ) / Y) := hG_primal
    _ = ∑' kq : ℤ × ℤ, φ₁ (((clk.period : ℤ) * kq.2 + (clk.advance : ℤ) * kq.1 : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * kq.1 : ℝ) / Y) := hswap_qk
    _ = ∑' k : ℤ, ∑' q : ℤ, φ₁ (((clk.period : ℤ) * q + (clk.advance : ℤ) * k : ℝ) / X) * φ₂ (((clk.row_step : ℤ) * k : ℝ) / Y) := ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hsum_qk).tsum_prod
    _ = ((X / (clk.period : ℝ) : ℝ) : ℂ) * ∑' k : ℤ, ∑' m : ℤ, H (k, m) := by rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [tsum_mul_right, hpoi_q k, mul_assoc, ← tsum_mul_right]
    _ = ((X / (clk.period : ℝ) : ℝ) : ℂ) * ∑' km : ℤ × ℤ, H km := by rw [hsum_H.tsum_prod]
    _ = ((X / (clk.period : ℝ) : ℝ) : ℂ) * ∑' mk : ℤ × ℤ, H (mk.2, mk.1) := by rw [hswap_H]
    _ = ((X / (clk.period : ℝ) : ℝ) : ℂ) * ∑' m : ℤ, ∑' k : ℤ, H (k, m) := by rw [hsum_H'.tsum_prod]
    _ = ((X / (clk.period : ℝ) : ℝ) : ℂ) * (((Y / (clk.row_step : ℝ) : ℝ) : ℂ) * ∑' m : ℤ, 𝓕 φ₁ (clockDualFreqX clk X m) * ∑' n : ℤ, 𝓕 φ₂ (clockDualFreqY clk Y m n)) := by congr 1; rw [← tsum_mul_left]; exact tsum_congr fun m => by rw [show (∑' k : ℤ, H (k, m)) = 𝓕 φ₁ (clockDualFreqX clk X m) * ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * (((clk.advance : ℝ) * (k : ℝ)) / (clk.period : ℝ)) : ℝ) : ℂ)) * φ₂ (((clk.row_step : ℤ) * k : ℝ) / Y) from by rw [← tsum_mul_left]; exact tsum_congr fun k => by dsimp only [H]; ring, hpoi_k m]; ring
    _ = ((X * Y / ((clk.period * clk.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, 𝓕 φ₁ (clockDualFreqX clk X mn.1) * 𝓕 φ₂ (clockDualFreqY clk Y mn.1 mn.2) := by rw [hsum_dual.tsum_prod, ← mul_assoc, ← Complex.ofReal_mul, show X / (clk.period : ℝ) * (Y / (clk.row_step : ℝ)) = X * Y / ((clk.period * clk.row_step : ℕ) : ℝ) by push_cast; field_simp [hP_pos.ne', hR_pos.ne']]; congr 1; exact tsum_congr fun m => by rw [← tsum_mul_left]
/-- **`H_{π,e}` 2D Bandpass Annihilation (`ColumnLatticeClock`):** cancels DC `(0, 0)` and every dual sublattice mode. -/
theorem columnLatticeClock_bandpass2D_poisson_annihilation (clk_e clk_prev : ColumnLatticeClock) (N_π : ℕ) (hre : 0 < clk_e.row_step) (hpe : 0 < clk_e.period) (hrp : 0 < clk_prev.row_step) (hpp : 0 < clk_prev.period) (hR_dvd : clk_prev.row_step ∣ clk_e.row_step) (hP_dvd : clk_prev.period ∣ clk_e.period) (hA_dvd : (clk_prev.period : ℤ) ∣ (clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * ((clk_e.row_step : ℤ) / (clk_prev.row_step : ℤ))) (hN_eq : N_π * (clk_prev.period * clk_prev.row_step) = clk_e.period * clk_e.row_step) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {φ₁ φ₂ : ℝ → ℂ} (hc1 : Continuous φ₁) (hc2 : Continuous φ₂) {b : ℝ} (hb : 1 < b) (hφ1 : φ₁ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF1 : 𝓕 φ₁ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) (hφ2 : φ₂ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF2 : 𝓕 φ₂ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) : isDualSublatticeMode clk_e clk_prev 0 0 ∧ (∑' p : ℤ × ℤ, (bandpass2D (N_π : ℤ) clk_e clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) = ((X * Y / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0 else 𝓕 φ₁ (clockDualFreqX clk_e X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_e Y mn.1 mn.2) := by
  refine ⟨⟨dvd_zero _, by simp⟩, ?_⟩; have he := columnLatticeClock_poisson_2D clk_e hre hpe hX hY hc1 hc2 hb hφ1 hF1 hφ2 hF2; have hp := columnLatticeClock_poisson_2D clk_prev hrp hpp hX hY hc1 hc2 hb hφ1 hF1 hφ2 hF2
  rw [show (∑' p : ℤ × ℤ, (bandpass2D (N_π : ℤ) clk_e clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) = (N_π : ℂ) * (∑' p : ℤ × ℤ, (depthPulse2D clk_e p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) - (∑' p : ℤ × ℤ, (depthPulse2D clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) from by rw [← tsum_mul_left, ← (he.2.1.mul_left (N_π : ℂ)).tsum_sub hp.2.1]; exact tsum_congr fun p => by unfold bandpass2D; push_cast; ring, he.1, hp.1]
  have hPp_pos : (0 : ℝ) < (clk_prev.period : ℝ) := (by exact_mod_cast hpp); have hRp_pos : (0 : ℝ) < (clk_prev.row_step : ℝ) := (by exact_mod_cast hrp); have hN_pos : 1 ≤ N_π := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hN_eq; nlinarith [Nat.mul_pos hpe hre]
  have hpref : (N_π : ℂ) * ((X * Y / ((clk_e.period * clk_e.row_step : ℕ) : ℝ) : ℝ) : ℂ) = ((X * Y / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) := by rw [show ((clk_e.period * clk_e.row_step : ℕ) : ℝ) = (N_π : ℝ) * ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) from by exact_mod_cast hN_eq.symm]; push_cast; field_simp [(Nat.cast_ne_zero.mpr (by linarith : N_π ≠ 0)), hPp_pos.ne', hRp_pos.ne']
  set dP := clk_e.period / clk_prev.period; set dR := clk_e.row_step / clk_prev.row_step; have hdP_pos := Nat.div_pos (Nat.le_of_dvd hpe hP_dvd) hpp; have hdR_pos := Nat.div_pos (Nat.le_of_dvd hre hR_dvd) hrp; have hdP_mul := Nat.mul_div_cancel' hP_dvd; have hdR_mul := Nat.mul_div_cancel' hR_dvd
  have hdRZ : ((dR : ℕ) : ℤ) = (clk_e.row_step : ℤ) / (clk_prev.row_step : ℤ) := by have := congrArg (Nat.cast (R := ℤ)) hdR_mul; push_cast at this ⊢; exact ((Int.ediv_eq_of_eq_mul_right (by exact_mod_cast hrp.ne') this.symm)).symm
  obtain ⟨q₀, hq₀⟩ := hA_dvd; have hq₀_eq : q₀ = ((clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * (dR : ℤ)) / (clk_prev.period : ℤ) := by rw [hdRZ, hq₀, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hpp.ne')]
  let g : ℤ × ℤ → ℤ × ℤ := fun p => ((dP : ℤ) * p.1, (dR : ℤ) * p.2 + p.1 * q₀); let F_e : ℤ × ℤ → ℂ := fun mn => 𝓕 φ₁ (clockDualFreqX clk_e X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_e Y mn.1 mn.2); let F_sub : ℤ × ℤ → ℂ := fun mn => if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then F_e mn else 0
  have hdP_R : (dP : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdP_pos.ne'; have hdR_R : (dR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdR_pos.ne'
  have hg_inj : Function.Injective g := fun a b h => by have hm := Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hdP_pos.ne') (congrArg Prod.fst h); have hn := congrArg Prod.snd h; dsimp only [g] at hn; rw [hm] at hn; exact Prod.ext hm (Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hdR_pos.ne') (by linarith : (dR : ℤ) * a.2 = (dR : ℤ) * b.2))
  have hfold : (∑' mn : ℤ × ℤ, 𝓕 φ₁ (clockDualFreqX clk_prev X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_prev Y mn.1 mn.2)) = ∑' mn : ℤ × ℤ, F_sub mn := by
    have hgf : (∑' p : ℤ × ℤ, 𝓕 φ₁ (clockDualFreqX clk_prev X p.1) * 𝓕 φ₂ (clockDualFreqY clk_prev Y p.1 p.2)) = ∑' p : ℤ × ℤ, F_sub (g p) := tsum_congr fun p => by
      dsimp only [F_sub, F_e]
      rw [ite_true_of ⟨dvd_mul_right _ _, by dsimp only [g]; rw [mul_comm (dP : ℤ) p.1, Int.mul_ediv_cancel _ (by exact_mod_cast hdP_pos.ne'), ← hq₀_eq]; ring_nf; exact dvd_mul_right _ _⟩]
      have hx_eq : clockDualFreqX clk_e X (g p).1 = clockDualFreqX clk_prev X p.1 := by dsimp only [clockDualFreqX, g]; rw [show (clk_e.period : ℝ) = (clk_prev.period : ℝ) * (dP : ℝ) from by exact_mod_cast hdP_mul.symm]; push_cast; field_simp [hPp_pos.ne', hdP_R]
      have hy_eq : clockDualFreqY clk_e Y (g p).1 (g p).2 = clockDualFreqY clk_prev Y p.1 p.2 := by
        dsimp only [clockDualFreqY, g]
        have hAeZ : (clk_e.advance : ℤ) = (clk_prev.advance : ℤ) * (dR : ℤ) + (clk_prev.period : ℤ) * q₀ := by rw [← hdRZ] at hq₀; linarith
        have hAe : (clk_e.advance : ℝ) = (clk_prev.advance : ℝ) * (dR : ℝ) + (clk_prev.period : ℝ) * (q₀ : ℝ) := by exact_mod_cast hAeZ
        rw [show (clk_e.period : ℝ) = (clk_prev.period : ℝ) * (dP : ℝ) from by exact_mod_cast hdP_mul.symm, show (clk_e.row_step : ℝ) = (clk_prev.row_step : ℝ) * (dR : ℝ) from by exact_mod_cast hdR_mul.symm, hAe]
        push_cast; field_simp [hPp_pos.ne', hRp_pos.ne', hdP_R, hdR_R]; ring
      rw [hx_eq, hy_eq]
    rw [hgf]
    exact hg_inj.tsum_eq (f := F_sub) fun mn hmn => by
      rw [Function.mem_support] at hmn; by_cases hs : isDualSublatticeMode clk_e clk_prev mn.1 mn.2
      · obtain ⟨m', hm'⟩ := hs.1; obtain ⟨n', hn'⟩ := hs.2; rw [hm', mul_comm (dP : ℤ) m', Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr hdP_pos.ne'), ← hq₀_eq] at hn'; exact ⟨(m', n'), Prod.ext hm'.symm (by dsimp only [g]; rw [show (dR : ℤ) = ↑(clk_e.row_step / clk_prev.row_step) from rfl]; linarith)⟩
      · exact absurd (ite_false_of hs) hmn
  have hsum_Fsub : Summable F_sub := he.2.2.norm.of_norm_bounded (fun mn => by dsimp only [F_sub, F_e]; by_cases hs : isDualSublatticeMode clk_e clk_prev mn.1 mn.2 <;> simp [hs]; positivity)
  rw [← mul_assoc, hpref, hfold, ← mul_sub, ← he.2.2.tsum_sub hsum_Fsub]
  congr 1; exact tsum_congr fun mn => by dsimp only [F_sub, F_e]; by_cases h : isDualSublatticeMode clk_e clk_prev mn.1 mn.2 <;> simp [h]
private lemma gauss_clock_basis_det {α q₁ q₂ : GaussInt} (hα : α ≠ 0) {P A R : ℕ} (h1 : ⟨(P : ℤ), 0⟩ = α * q₁) (h2 : ⟨(A : ℤ), (R : ℤ)⟩ = α * q₂) (hPR : (P : ℤ) * (R : ℤ) = gaussNormSq α) : q₁.re * q₂.im - q₁.im * q₂.re = 1 := by
  have h1r := congrArg GaussInt.re h1; have h1i := congrArg GaussInt.im h1; have h2r := congrArg GaussInt.re h2; have h2i := congrArg GaussInt.im h2; simp only [gauss_mul_re, gauss_mul_im] at h1r h1i h2r h2i; have hmul : (P : ℤ) * (R : ℤ) = gaussNormSq α * (q₁.re * q₂.im - q₁.im * q₂.re) := by unfold gaussNormSq; rw [show (P : ℤ) * (R : ℤ) = (P : ℤ) * (R : ℤ) - 0 * (A : ℤ) by ring, h1r, h1i, h2r, h2i]; ring
  rw [hPR] at hmul; exact mul_left_cancel₀ ((gaussNormSq_pos_iff α).mpr hα).ne' (by linarith)
/-- **`ℤ[i]` & `ℤ[ω]` `H_{π,e}` Bandpass Annihilation + `π ∣ k*` Dual-Lattice Characterization:** -/
theorem gauss_eisen_bandpass2D_poisson_annihilation {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {φ₁ φ₂ : ℝ → ℂ} (hc1 : Continuous φ₁) (hc2 : Continuous φ₂) {b : ℝ} (hb : 1 < b) (hφ1 : φ₁ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF1 : 𝓕 φ₁ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) (hφ2 : φ₂ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) (hF2 : 𝓕 φ₂ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) : (∀ (π : GaussInt) (_hπ : π ≠ 0) {e : ℕ} (_he : 1 ≤ e), let clk_e := gaussPowClock π e; let clk_prev := gaussPowClock π (e - 1)
      (∃ q₁ q₂ : GaussInt, ⟨(clk_e.period : ℤ), 0⟩ = π ^ e * q₁ ∧ ⟨(clk_e.advance : ℤ), (clk_e.row_step : ℤ)⟩ = π ^ e * q₂ ∧ ∀ m n : ℤ, isDualSublatticeMode clk_e clk_prev m n ↔ π ∣ gaussConj (dualGaussMode q₁ q₂ m n)) ∧
      (∑' p : ℤ × ℤ, (bandpass2D (gaussNormSq π) clk_e clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) = ((X * Y / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0 else 𝓕 φ₁ (clockDualFreqX clk_e X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_e Y mn.1 mn.2)) ∧
    (∀ (π : EisenInt) (_hπ : π ≠ 0) {e : ℕ} (_he : 1 ≤ e), let clk_e := eisenPowClock π e; let clk_prev := eisenPowClock π (e - 1)
      (∑' p : ℤ × ℤ, (bandpass2D (eisenNormSq π) clk_e clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) = ((X * Y / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0 else 𝓕 φ₁ (clockDualFreqX clk_e X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_e Y mn.1 mn.2)) := by
  refine ⟨fun π hπ e he => ?_, fun π hπ e he => ?_⟩
  · have hs_e := gaussPowClock_timing_offset hπ e; have hs_p := gaussPowClock_timing_offset hπ (e - 1); have hal := hs_e.2.2.2.2 he
    set clk_e := gaussPowClock π e; set clk_prev := gaussPowClock π (e - 1); have hN_cast : ((gaussNormSq π).toNat : ℤ) = gaussNormSq π := Int.toNat_of_nonneg (gaussNormSq_nonneg π); have hband := (columnLatticeClock_bandpass2D_poisson_annihilation clk_e clk_prev (gaussNormSq π).toNat hs_e.1 hs_e.2.1 hs_p.1 hs_p.2.1 hal.2.2.1 hal.2.2.2.1 hal.2.2.2.2 (by rw [hs_e.2.2.2.1, hs_p.2.2.2.1, mul_comm, ← pow_succ, Nat.sub_add_cancel he]) hX hY hc1 hc2 hb hφ1 hF1 hφ2 hF2).2; rw [hN_cast] at hband
    have hbasis : ∀ (clk : ColumnLatticeClock) (k : ℕ), 0 < clk.row_step → 0 < clk.period → (∀ x y : ℤ, columnLatticePulse clk x y = 1 ↔ bPulseGauss (π ^ k) ⟨x, y⟩ = 1) → ∃ q₁ q₂ : GaussInt, ⟨(clk.period : ℤ), 0⟩ = π ^ k * q₁ ∧ ⟨(clk.advance : ℤ), (clk.row_step : ℤ)⟩ = π ^ k * q₂ := fun clk k hr hp hiff =>
      ⟨((bPulseGauss_eq_one_iff_dvd (pow_ne_zero k hπ)).mp ((hiff _ _).mp ((columnLatticePulse_eq_one_iff hr hp _ _).mpr ((inColumnLattice_iff_rowScan hr _ _).mp ⟨1, 0, by ring, by ring⟩)))).choose, ((bPulseGauss_eq_one_iff_dvd (pow_ne_zero k hπ)).mp ((hiff _ _).mp ((columnLatticePulse_eq_one_iff hr hp _ _).mpr ((inColumnLattice_iff_rowScan hr _ _).mp ⟨0, 1, by ring, by ring⟩)))).choose, ((bPulseGauss_eq_one_iff_dvd (pow_ne_zero k hπ)).mp ((hiff _ _).mp ((columnLatticePulse_eq_one_iff hr hp _ _).mpr ((inColumnLattice_iff_rowScan hr _ _).mp ⟨1, 0, by ring, by ring⟩)))).choose_spec, ((bPulseGauss_eq_one_iff_dvd (pow_ne_zero k hπ)).mp ((hiff _ _).mp ((columnLatticePulse_eq_one_iff hr hp _ _).mpr ((inColumnLattice_iff_rowScan hr _ _).mp ⟨0, 1, by ring, by ring⟩)))).choose_spec⟩
    obtain ⟨q₁, q₂, hq₁, hq₂⟩ := hbasis clk_e e hs_e.1 hs_e.2.1 (fun x y => (ofGaussFPSKClock_spec (pow_ne_zero e hπ) x y).2.2.2.2.2); obtain ⟨p₁, p₂, hp₁, hp₂⟩ := hbasis clk_prev (e - 1) hs_p.1 hs_p.2.1 (fun x y => (ofGaussFPSKClock_spec (pow_ne_zero (e - 1) hπ) x y).2.2.2.2.2); have hpow_ns : ∀ k : ℕ, ((gaussNormSq π).toNat : ℤ) ^ k = gaussNormSq (π ^ k) := fun k => by rw [hN_cast]; exact (gaussNormSq_pow_eq π k).symm
    have hdet_q := gauss_clock_basis_det (pow_ne_zero e hπ) hq₁ hq₂ (by have := congrArg (Nat.cast (R := ℤ)) hs_e.2.2.2.1; push_cast at this; linarith [hpow_ns e]); have hdet_p := gauss_clock_basis_det (pow_ne_zero (e - 1) hπ) hp₁ hp₂ (by have := congrArg (Nat.cast (R := ℤ)) hs_p.2.2.2.1; push_cast at this; linarith [hpow_ns (e - 1)])
    set dP := clk_e.period / clk_prev.period; set dR := clk_e.row_step / clk_prev.row_step; have hdP_mul := Nat.mul_div_cancel' hal.2.2.2.1; have hdR_mul := Nat.mul_div_cancel' hal.2.2.1; have hdP_pos := Nat.div_pos (Nat.le_of_dvd hs_e.2.1 hal.2.2.2.1) hs_p.2.1; have hdRZ : ((dR : ℕ) : ℤ) = (clk_e.row_step : ℤ) / (clk_prev.row_step : ℤ) := by have := congrArg (Nat.cast (R := ℤ)) hdR_mul; push_cast at this ⊢; exact ((Int.ediv_eq_of_eq_mul_right (by exact_mod_cast hs_p.1.ne') this.symm)).symm
    obtain ⟨q₀, hq₀⟩ := hal.2.2.2.2; have hq₀_eq : q₀ = ((clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * (dR : ℤ)) / (clk_prev.period : ℤ) := by rw [hdRZ, hq₀, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hs_p.2.1.ne')]
    have hc1' : gaussConj π * gaussConj q₁ = ⟨(dP : ℤ), 0⟩ * gaussConj p₁ := by
      have h1_step : π * q₁ = ⟨(dP : ℤ), 0⟩ * p₁ := mul_left_cancel₀ (pow_ne_zero (e - 1) hπ) (by
        calc π ^ (e - 1) * (π * q₁) = (π ^ (e - 1) * π) * q₁ := (mul_assoc _ _ _).symm
          _ = π ^ (e - 1 + 1) * q₁ := by rw [← pow_succ]
          _ = π ^ e * q₁ := by rw [Nat.sub_add_cancel he]
          _ = ⟨(clk_e.period : ℤ), 0⟩ := hq₁.symm
          _ = ⟨(dP : ℤ), 0⟩ * ⟨(clk_prev.period : ℤ), 0⟩ := by ext <;> [ (simp [gauss_mul_re]; rw [mul_comm (dP : ℤ)]; exact_mod_cast hdP_mul.symm); simp [gauss_mul_im] ]
          _ = ⟨(dP : ℤ), 0⟩ * (π ^ (e - 1) * p₁) := by rw [← hp₁]
          _ = π ^ (e - 1) * (⟨(dP : ℤ), 0⟩ * p₁) := by ring)
      have hc := congrArg gaussConj h1_step
      ext <;> [ (have h := congrArg GaussInt.re hc; simp [gaussConj, gauss_mul_re] at h ⊢; linarith); (have h := congrArg GaussInt.im hc; simp [gaussConj, gauss_mul_im] at h ⊢; linarith) ]
    have hc2' : gaussConj π * gaussConj q₂ = ⟨q₀, 0⟩ * gaussConj p₁ + ⟨(dR : ℤ), 0⟩ * gaussConj p₂ := by
      have hAe : (clk_e.advance : ℤ) = (clk_prev.advance : ℤ) * (dR : ℤ) + (clk_prev.period : ℤ) * q₀ := by rw [← hdRZ] at hq₀; linarith
      have h2_step : π * q₂ = ⟨q₀, 0⟩ * p₁ + ⟨(dR : ℤ), 0⟩ * p₂ := mul_left_cancel₀ (pow_ne_zero (e - 1) hπ) (by
        calc π ^ (e - 1) * (π * q₂) = (π ^ (e - 1) * π) * q₂ := (mul_assoc _ _ _).symm
          _ = π ^ (e - 1 + 1) * q₂ := by rw [← pow_succ]
          _ = π ^ e * q₂ := by rw [Nat.sub_add_cancel he]
          _ = ⟨(clk_e.advance : ℤ), (clk_e.row_step : ℤ)⟩ := hq₂.symm
          _ = ⟨q₀, 0⟩ * ⟨(clk_prev.period : ℤ), 0⟩ + ⟨(dR : ℤ), 0⟩ * ⟨(clk_prev.advance : ℤ), (clk_prev.row_step : ℤ)⟩ := by
            ext <;> [ (simp [gauss_mul_re]; linarith); (simp [gauss_mul_im]; rw [mul_comm (dR : ℤ)]; exact_mod_cast hdR_mul.symm) ]
          _ = ⟨q₀, 0⟩ * (π ^ (e - 1) * p₁) + ⟨(dR : ℤ), 0⟩ * (π ^ (e - 1) * p₂) := by rw [← hp₁, ← hp₂]
          _ = π ^ (e - 1) * (⟨q₀, 0⟩ * p₁ + ⟨(dR : ℤ), 0⟩ * p₂) := by ring)
      have hc := congrArg gaussConj h2_step
      ext <;> [ (have h := congrArg GaussInt.re hc; simp [gaussConj, gauss_mul_re] at h ⊢; linarith); (have h := congrArg GaussInt.im hc; simp [gaussConj, gauss_mul_im] at h ⊢; linarith) ]
    refine ⟨⟨q₁, q₂, hq₁, hq₂, fun m n => ?_⟩, hband⟩
    rw [← (⟨fun ⟨c, hc⟩ => ⟨gaussConj c, by rw [hc, show gaussConj (gaussConj π * c) = gaussConj (gaussConj π) * gaussConj c by ext <;> [simp [gaussConj]; (simp [gaussConj]; ring)], gaussConj_involutive]⟩, fun ⟨c, hc⟩ => ⟨gaussConj c, by have := congrArg gaussConj hc; rw [gaussConj_involutive, show gaussConj (π * c) = gaussConj π * gaussConj c by ext <;> [simp [gaussConj]; (simp [gaussConj]; ring)]] at this; exact this⟩⟩ : gaussConj π ∣ dualGaussMode q₁ q₂ m n ↔ π ∣ gaussConj (dualGaussMode q₁ q₂ m n))]; constructor
    · rintro ⟨⟨m', hm'⟩, ⟨n', hn'⟩⟩; rw [hm', mul_comm (dP : ℤ) m', Int.mul_ediv_cancel _ (by exact_mod_cast hdP_pos.ne'), ← hq₀_eq] at hn'
      refine ⟨dualGaussMode p₁ p₂ m' n', ?_⟩; set k := dualGaussMode q₁ q₂ m n; set k' := gaussConj π * dualGaussMode p₁ p₂ m' n'
      have hre1 : (k * gaussConj q₁).re = (k' * gaussConj q₁).re := by rw [show (k * gaussConj q₁).re = m from (by dsimp only [k, dualGaussMode]; simp [gaussConj, gauss_mul_re]; linear_combination m * hdet_q), show k' * gaussConj q₁ = dualGaussMode p₁ p₂ m' n' * (gaussConj π * gaussConj q₁) by dsimp only [k']; ring, hc1']; dsimp only [dualGaussMode]; simp [gaussConj, gauss_mul_re]; linear_combination -(dP : ℤ) * m' * hdet_p + hm'
      have hre2 : (k * gaussConj q₂).re = (k' * gaussConj q₂).re := by rw [show (k * gaussConj q₂).re = n from (by dsimp only [k, dualGaussMode]; simp [gaussConj, gauss_mul_re]; linear_combination n * hdet_q), show k' * gaussConj q₂ = dualGaussMode p₁ p₂ m' n' * (gaussConj π * gaussConj q₂) by dsimp only [k']; ring, hc2']; dsimp only [dualGaussMode]; simp [gaussConj, gauss_mul_re]; linear_combination -(q₀ * m' + (dR : ℤ) * n') * hdet_p + (by linarith : n = (dR : ℤ) * n' + m' * q₀)
      have h1 : k.re * q₁.re + k.im * q₁.im = k'.re * q₁.re + k'.im * q₁.im := by simpa [gaussConj, gauss_mul_re] using hre1
      have h2 : k.re * q₂.re + k.im * q₂.im = k'.re * q₂.re + k'.im * q₂.im := by simpa [gaussConj, gauss_mul_re] using hre2
      exact GaussInt.ext (by linear_combination q₂.im * h1 - q₁.im * h2 - (k.re - k'.re) * hdet_q) (by linear_combination q₁.re * h2 - q₂.re * h1 - (k.im - k'.im) * hdet_q)
    · rintro ⟨w, hw⟩
      have hm_eq : m = (dP : ℤ) * (w * gaussConj p₁).re := by
        have h1 : (dualGaussMode q₁ q₂ m n * gaussConj q₁).re = m := by dsimp only [dualGaussMode]; simp [gaussConj, gauss_mul_re]; linear_combination m * hdet_q
        rw [hw, show gaussConj π * w * gaussConj q₁ = w * (gaussConj π * gaussConj q₁) by ring, hc1'] at h1
        have hs : ({ re := (dP : ℤ), im := 0 } : GaussInt) * gaussConj p₁ = ⟨(dP : ℤ) * (gaussConj p₁).re, (dP : ℤ) * (gaussConj p₁).im⟩ := by ext <;> simp [gauss_mul_re, gauss_mul_im]
        rw [show w * ({ re := (dP : ℤ), im := 0 } * gaussConj p₁) = ⟨(dP : ℤ), 0⟩ * (w * gaussConj p₁) by ring] at h1
        simpa [gauss_mul_re] using h1.symm
      have hn_eq : n = q₀ * (w * gaussConj p₁).re + (dR : ℤ) * (w * gaussConj p₂).re := by
        have h2 : (dualGaussMode q₁ q₂ m n * gaussConj q₂).re = n := by dsimp only [dualGaussMode]; simp [gaussConj, gauss_mul_re]; linear_combination n * hdet_q
        rw [hw, show gaussConj π * w * gaussConj q₂ = w * (gaussConj π * gaussConj q₂) by ring, hc2', mul_add] at h2
        rw [show w * ({ re := q₀, im := 0 } * gaussConj p₁) = ⟨q₀, 0⟩ * (w * gaussConj p₁) by ring, show w * ({ re := (dR : ℤ), im := 0 } * gaussConj p₂) = ⟨(dR : ℤ), 0⟩ * (w * gaussConj p₂) by ring] at h2
        simpa [gauss_mul_re] using h2.symm
      refine ⟨⟨(w * gaussConj p₁).re, hm_eq⟩, ⟨(w * gaussConj p₂).re, ?_⟩⟩; rw [hm_eq, mul_comm (dP : ℤ), Int.mul_ediv_cancel _ (by exact_mod_cast hdP_pos.ne'), ← hq₀_eq]; linear_combination hn_eq
  · have hs_e := eisenPowClock_timing_offset hπ e; have hs_p := eisenPowClock_timing_offset hπ (e - 1); have hal := hs_e.2.2.2.2 he
    have hband := (columnLatticeClock_bandpass2D_poisson_annihilation (eisenPowClock π e) (eisenPowClock π (e - 1)) (eisenNormSq π).toNat hs_e.1 hs_e.2.1 hs_p.1 hs_p.2.1 hal.2.2.1 hal.2.2.2.1 hal.2.2.2.2 (by rw [hs_e.2.2.2.1, hs_p.2.2.2.1, mul_comm, ← pow_succ, Nat.sub_add_cancel he]) hX hY hc1 hc2 hb hφ1 hF1 hφ2 hF2).2; rwa [Int.toNat_of_nonneg (eisenNormSq_nonneg π)] at hband

-- SECTION 2: 2D `ComplexSmoothFlicker` `PS_SQ` HECKE-THETA CLOSED FORMS (`ℤ[i]` `4k` & `ℤ[ω]` `6k`)
private lemma summable_exp_of_shell_card {α β : Type*} (coeFn : α → β) (hinj : Function.Injective coeFn) (ns : α → ℤ) (hns_pos : ∀ a : α, 1 ≤ ns a) (shell : ℕ → Finset β) (hshell : ∀ n (a : α), coeFn a ∈ shell n ↔ ns a = (n : ℤ)) (hcard : ∀ n, (shell (n + 1)).card ≤ (n + 2) ^ 2) {X : ℝ} (hX : 0 < X) (p : ℕ) : Summable fun a : α => ((ns a : ℝ) ^ p) * Real.exp (-Real.pi * (ns a : ℝ) / X) := by
  have hmaj : Summable fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) / X) :=
    (((summable_nat_pow_exp_neg_lin_engine (p + 2) (div_pos Real.pi_pos hX)).comp_injective (add_left_injective 1)).mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun n => by
      have hp : ((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ p ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ (p + 2) := by rw [show (4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (p + 2) = (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ p by rw [pow_add]; ring]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2) (by positivity)
      rw [show -Real.pi * ((n + 1 : ℕ) : ℝ) / X = -(Real.pi / X) * ((n + 1 : ℕ) : ℝ) by ring]
      exact (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq (by dsimp only [Function.comp_apply]; push_cast; ring)
  refine summable_of_sum_le (c := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) / X)) (fun a => mul_nonneg (pow_nonneg (by linarith [show (1 : ℝ) ≤ (ns a : ℝ) by exact_mod_cast hns_pos a]) _) (Real.exp_pos _).le) fun u => ?_; let N := u.sup fun a => (ns a).toNat
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := Finset.range N) (g := fun a => (ns a).toNat - 1) (fun a ha => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt (Int.lt_toNat.mpr (by linarith [hns_pos a] : (0 : ℤ) < ns a)) Nat.one_pos) (Finset.le_sup (f := fun x => (ns x).toNat) ha))) _]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (hmaj.sum_le_tsum (Finset.range N) fun _ _ => by positivity)
  rw [Finset.sum_congr rfl (fun a ha => show ((ns a : ℝ) ^ p) * Real.exp (-Real.pi * (ns a : ℝ) / X) = ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) / X) from by have hpos := Int.lt_toNat.mpr (by linarith [hns_pos a] : (0 : ℤ) < ns a); have hto := Nat.eq_add_of_sub_eq hpos (Finset.mem_filter.mp ha).2; rw [show (ns a : ℝ) = ((n + 1 : ℕ) : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (by linarith [hns_pos a])).symm.trans (congrArg Nat.cast hto)]), Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (u.filter fun a => (ns a).toNat - 1 = n).card ≤ (n + 2) ^ 2 := by
    rw [← Finset.card_image_of_injective (u.filter fun a => (ns a).toNat - 1 = n) hinj]
    exact (Finset.card_le_card fun b hb => by rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩; have hpos := Int.lt_toNat.mpr (by linarith [hns_pos a] : (0 : ℤ) < ns a); exact (hshell (n + 1) a).mpr ((Int.toNat_of_nonneg (by linarith [hns_pos a])).symm.trans (by exact_mod_cast Nat.eq_add_of_sub_eq hpos (Finset.mem_filter.mp ha).2))).trans (hcard n)
  have hcard_R : ((u.filter fun a => (ns a).toNat - 1 = n).card : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard_le
  exact (mul_le_mul_of_nonneg_right hcard_R (by positivity)).trans_eq (mul_assoc _ _ _).symm
private lemma pssq_theta_fiber_aux {R : Type*} (IsPrim : R → Prop) (toC : R → ℂ) (ns : R → ℤ) (shell : ℕ → Finset R) (hshell : ∀ n (a : R), a ∈ shell n ↔ IsPrim a ∧ ns a = (n : ℤ)) (hns_pos : ∀ {a : R}, IsPrim a → 1 ≤ ns a) (cMult : ℝ) (coef : ℕ → ℝ) (hcoef : ∀ n : ℕ, (∑ α ∈ shell (n + 1), toC α) = ((coef (n + 1) : ℝ) : ℂ)) {X : ℝ} (_hX : 0 < X) (hsum_toC : Summable fun α : {α : R // IsPrim α} => toC α.1 * Complex.exp (-Real.pi * ((ns α.1 : ℝ) : ℂ) / (X : ℂ))) : ((cMult : ℝ) : ℂ) * ∑' α : {α : R // IsPrim α}, toC α.1 * Complex.exp (-Real.pi * ((ns α.1 : ℝ) : ℂ) / (X : ℂ)) = ((cMult * ∑' n : ℕ, coef (n + 1) * Real.exp (-Real.pi * (1 / X) * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [(hsum_toC.hasSum.tsum_fiberwise (fun α => (ns α.1).toNat - 1)).tsum_eq.symm]; have hfib : ∀ n : ℕ, (∑' α : ((fun α : {α : R // IsPrim α} => (ns α.1).toNat - 1) ⁻¹' {n}), toC α.1.1 * Complex.exp (-Real.pi * ((ns α.1.1 : ℝ) : ℂ) / (X : ℂ))) = ((coef (n + 1) * Real.exp (-Real.pi * (1 / X) * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := fun n => by
    let e : ((fun α : {α : R // IsPrim α} => (ns α.1).toNat - 1) ⁻¹' {n}) ≃ ↥(shell (n + 1)) :=
      { toFun := fun ⟨α, hα⟩ => ⟨α.1, (hshell (n + 1) α.1).mpr ⟨α.2, by have hp := hns_pos α.2; have h1 := Int.lt_toNat.mpr (by linarith : (0 : ℤ) < ns α.1); exact (Int.toNat_of_nonneg (by linarith)).symm.trans (congrArg Nat.cast (Nat.eq_add_of_sub_eq h1 (Set.mem_singleton_iff.mp hα)))⟩⟩,
        invFun := fun ⟨α, hα⟩ => ⟨⟨α, ((hshell (n + 1) α).mp hα).1⟩, by simp only [Set.mem_preimage, Set.mem_singleton_iff, ((hshell (n + 1) α).mp hα).2]; simp⟩,
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    have hts : (∑' α : ((fun α : {α : R // IsPrim α} => (ns α.1).toNat - 1) ⁻¹' {n}), toC α.1.1 * Complex.exp (-Real.pi * ((ns α.1.1 : ℝ) : ℂ) / (X : ℂ))) = ∑' b : ↥(shell (n + 1)), toC b.1 * Complex.exp (-Real.pi * ((ns b.1 : ℝ) : ℂ) / (X : ℂ)) :=
      e.tsum_eq (fun b : ↥(shell (n + 1)) => toC b.1 * Complex.exp (-Real.pi * ((ns b.1 : ℝ) : ℂ) / (X : ℂ)))
    rw [hts, tsum_fintype, Finset.sum_coe_sort (shell (n + 1)) (fun α => toC α * Complex.exp (-Real.pi * ((ns α : ℝ) : ℂ) / (X : ℂ))), show ∑ α ∈ shell (n + 1), toC α * Complex.exp (-Real.pi * ((ns α : ℝ) : ℂ) / (X : ℂ)) = (∑ α ∈ shell (n + 1), toC α) * Complex.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) : ℂ) / (X : ℂ)) by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α hα => by rw [((hshell (n + 1) α).mp hα).2]; push_cast; rfl, hcoef n]
    push_cast; congr 2; ring
  simp_rw [hfib, ← Complex.ofReal_tsum, Complex.ofReal_mul]

theorem heckeTheta4k_and_PSSQ_closed_form (k : ℕ) {X : ℝ} (hX : 0 < X) : (4 : ℂ) * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, (gaussIntToComplex α.1) ^ (4 * k) * Complex.exp (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) = ((heckeTheta4k k (1 / X) : ℝ) : ℂ) ∧ (1 ≤ k → (4 : ℂ) * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, (gaussIntToComplex α.1) ^ (4 * k) * Complex.exp (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) = ((X ^ (4 * k + 1) * heckeTheta4k k X : ℝ) : ℂ)) ∧ (4 : ℂ) * ∑' β : {β : GaussInt // gaussInPrimaryQ1 β}, (if 2 ≤ gaussNormSq β.1 then (gaussIntToComplex (gaussPrimaryPart (β.1 ^ 2))) ^ (4 * k) * Complex.exp (-Real.pi * ((Real.sqrt (gaussNormSq (gaussPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = ((heckeTheta4k (2 * k) (1 / X) : ℝ) : ℂ) - 4 * Complex.exp (-Real.pi / (X : ℂ)) ∧ (1 ≤ k → (4 : ℂ) * ∑' β : {β : GaussInt // gaussInPrimaryQ1 β}, (if 2 ≤ gaussNormSq β.1 then (gaussIntToComplex (gaussPrimaryPart (β.1 ^ 2))) ^ (4 * k) * Complex.exp (-Real.pi * ((Real.sqrt (gaussNormSq (gaussPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = ((X ^ (8 * k + 1) * heckeTheta4k (2 * k) X : ℝ) : ℂ) - 4 * Complex.exp (-Real.pi / (X : ℂ))) := by
  have hsum_f : ∀ m : ℕ, Summable fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (gaussIntToComplex α.1) ^ (4 * m) * Complex.exp (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) := fun m =>
    Summable.of_norm_bounded (summable_exp_of_shell_card Subtype.val Subtype.val_injective (fun α => gaussNormSq α.1) (fun α => by unfold gaussNormSq; nlinarith [α.2.1, α.2.2]) q1NormFinset (fun n α => (mem_q1NormFinset_iff n α.1).trans ⟨And.right, fun h => ⟨α.2, h⟩⟩) (fun n => by unfold q1NormFinset; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_image_le.trans (by rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp; nlinarith))) hX (2 * m)) fun α => by
      rw [norm_mul, norm_pow, show 4 * m = 2 * (2 * m) by ring, pow_mul, g2c_norm_sq, Complex.norm_exp, show (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)).re = -Real.pi * (gaussNormSq α.1 : ℝ) / X by rw [show -Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ) = (((-Real.pi * (gaussNormSq α.1 : ℝ) / X : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]]
  have hQ1_eq : ∀ m : ℕ, (4 : ℂ) * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, (gaussIntToComplex α.1) ^ (4 * m) * Complex.exp (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) = ((heckeTheta4k m (1 / X) : ℝ) : ℂ) := fun m =>
    pssq_theta_fiber_aux gaussInPrimaryQ1 (fun α => (gaussIntToComplex α) ^ (4 * m)) gaussNormSq q1NormFinset mem_q1NormFinset_iff (fun hα => (gaussNormSq_pos_iff _).mpr (q1_ne_zero hα)) 4 (heckeHarmonicCoeff m) (fun n => (hecke_harmonic_lattice_reality m (n + 1)).2) hX (hsum_f m)
  have hps : (4 : ℂ) * ∑' β : {β : GaussInt // gaussInPrimaryQ1 β}, (if 2 ≤ gaussNormSq β.1 then (gaussIntToComplex (gaussPrimaryPart (β.1 ^ 2))) ^ (4 * k) * Complex.exp (-Real.pi * ((Real.sqrt (gaussNormSq (gaussPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = ((heckeTheta4k (2 * k) (1 / X) : ℝ) : ℂ) - 4 * Complex.exp (-Real.pi / (X : ℂ)) := by
    have hrew : ∀ β : {β : GaussInt // gaussInPrimaryQ1 β}, (if 2 ≤ gaussNormSq β.1 then (gaussIntToComplex (gaussPrimaryPart (β.1 ^ 2))) ^ (4 * k) * Complex.exp (-Real.pi * ((Real.sqrt (gaussNormSq (gaussPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = (gaussIntToComplex β.1) ^ (4 * (2 * k)) * Complex.exp (-Real.pi * ((gaussNormSq β.1 : ℝ) : ℂ) / (X : ℂ)) - (if β = ⟨1, ⟨by norm_num, by norm_num⟩⟩ then Complex.exp (-Real.pi / (X : ℂ)) else 0) := fun β => by
      have hd := gaussPrimaryDecompose (pow_ne_zero 2 (q1_ne_zero β.2))
      have h4u : (gaussIntToComplex (gaussPrimaryUnit (β.1 ^ 2))) ^ 4 = 1 := by rcases gaussUnit_cases hd.1 with hu | hu | hu | hu <;> [ (rw [hu, g2c_eq]; norm_num); (rw [hu, g2c_eq]; norm_num); (rw [hu, g2c_eq]; norm_num [Complex.I_pow_four]); (rw [hu, g2c_eq]; norm_num [neg_pow, Complex.I_pow_four]) ]
      have hpow : (gaussIntToComplex (gaussPrimaryPart (β.1 ^ 2))) ^ (4 * k) = (gaussIntToComplex β.1) ^ (4 * (2 * k)) := by have h1 := congrArg (fun z => (gaussIntToComplex z) ^ (4 * k)) hd.2.2; rw [map_mul, mul_pow, pow_mul, h4u, one_pow, one_mul, map_pow, ← pow_mul] at h1; rw [h1]; congr 1; ring
      have hsqrt : Real.sqrt (gaussNormSq (gaussPrimaryPart (β.1 ^ 2)) : ℝ) = (gaussNormSq β.1 : ℝ) := by rw [gaussPrimaryPart_normSq (pow_ne_zero 2 (q1_ne_zero β.2)), gaussNormSq_pow_eq]; push_cast; exact Real.sqrt_sq (by exact_mod_cast gaussNormSq_nonneg β.1)
      by_cases h2 : 2 ≤ gaussNormSq β.1
      · rw [ite_true_of h2, ite_false_of (fun h1 => by have hb1 : β.1 = 1 := congrArg Subtype.val h1; rw [hb1] at h2; norm_num [gaussNormSq] at h2), sub_zero, hpow, hsqrt, show 4 * (2 * k) = 8 * k by ring]
      · have h1 : β = ⟨1, ⟨by norm_num, by norm_num⟩⟩ := Subtype.ext (q1_eq_one_of_normSq_eq_one β.2 (le_antisymm (by linarith) ((gaussNormSq_pos_iff _).mpr (q1_ne_zero β.2))))
        rw [ite_false_of h2, ite_true_of h1, h1]; simp only [map_one, one_pow, one_mul, show gaussNormSq (1 : GaussInt) = 1 by rfl, Int.cast_one, Complex.ofReal_one, mul_one, sub_self]
    rw [tsum_congr hrew, (hsum_f (2 * k)).tsum_sub (summable_of_ne_finset_zero (s := {⟨1, ⟨by norm_num, by norm_num⟩⟩}) fun β hβ => by simp only [Finset.mem_singleton] at hβ; simp [hβ]), tsum_ite_eq, mul_sub, hQ1_eq (2 * k)]
  exact ⟨hQ1_eq k, fun hk => by rw [hQ1_eq k, heckeTheta4k_one_div hk hX], hps, fun hk => by rw [hps, heckeTheta4k_one_div (by linarith : 1 ≤ 2 * k) hX]; push_cast; ring⟩
def s6NormFinset (n : ℕ) : Finset EisenInt := (((Finset.Icc 1 n) ×ˢ (Finset.Icc 0 n)).image (fun p : ℕ × ℕ => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : EisenInt))).filter (fun α => α.om < α.re ∧ eisenNormSq α = (n : ℤ))
noncomputable def eisenHarmonicCoeff6k (k n : ℕ) : ℝ := ∑ α ∈ s6NormFinset n, ((eisenIntToComplex α) ^ (6 * k)).re
noncomputable def eisenTheta6k (k : ℕ) (t : ℝ) : ℝ := 6 * ∑' n : ℕ, eisenHarmonicCoeff6k k (n + 1) * Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ))

lemma mem_s6NormFinset_iff (n : ℕ) (α : EisenInt) : α ∈ s6NormFinset n ↔ eisenInPrimaryS6 α ∧ eisenNormSq α = (n : ℤ) := by
  unfold s6NormFinset; rw [Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨⟨a, b⟩, _, rfl⟩, hlt, hns⟩; exact ⟨⟨hlt, Int.natCast_nonneg b⟩, hns⟩
  · rintro ⟨⟨hlt, hom⟩, hns⟩; have hre_pos : (1 : ℤ) ≤ α.re := by linarith
    have hre_le : α.re ≤ (n : ℤ) := by unfold eisenNormSq at hns; nlinarith
    refine ⟨⟨(α.re.toNat, α.om.toNat), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by rw [← Int.ofNat_le, Int.toNat_of_nonneg (by linarith)]; exact hre_pos, by rw [← Int.ofNat_le, Int.toNat_of_nonneg (by linarith)]; exact hre_le⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [← Int.ofNat_le, Int.toNat_of_nonneg hom]; linarith⟩⟩, EisenInt.ext (Int.toNat_of_nonneg (by linarith)) (Int.toNat_of_nonneg hom)⟩, ⟨hlt, hns⟩⟩
/-- **Weight-`6k` Eisenstein Harmonic Reality & Zero Phase Drift (`S₆`):** -/
theorem eisen_harmonic_lattice_reality_6k (k n : ℕ) : (∑ α ∈ s6NormFinset n, ((eisenIntToComplex α) ^ (6 * k)).im) = 0 ∧ (∑ α ∈ s6NormFinset n, (eisenIntToComplex α) ^ (6 * k)) = ((eisenHarmonicCoeff6k k n : ℝ) : ℂ) ∧ (∀ u α : EisenInt, eisenNormSq u = 1 → (eisenIntToComplex (u * α)) ^ (6 * k) = (eisenIntToComplex α) ^ (6 * k)) := by
  have hu6 : ∀ u : EisenInt, eisenNormSq u = 1 → (eisenIntToComplex u) ^ (6 * k) = 1 := fun u hu => by
    have h6 : u ^ 6 = 1 := by rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_three, pow_two]; ext <;> simp [eisenZeta6])
    rw [pow_mul, ← map_pow, h6, map_one, one_pow]
  let swapS6 : EisenInt → EisenInt := fun α => ⟨α.re, α.re - α.om⟩; let S_pos := (s6NormFinset n).filter (fun α => 0 < α.om); let S_zero := (s6NormFinset n).filter (fun α => ¬ (0 < α.om)); have hswap_im : ∀ α : EisenInt, ((eisenIntToComplex (swapS6 α)) ^ (6 * k)).im = -((eisenIntToComplex α) ^ (6 * k)).im := fun α => by
    have hsw : swapS6 α = eisenZeta6 * eisenConj α := by ext <;> simp [swapS6, eisenZeta6, eisenConj]
    have hec : eisenIntToComplex (eisenConj α) = starRingEnd ℂ (eisenIntToComplex α) := by change (((α.re - α.om : ℤ) : ℂ) + ((-α.om : ℤ) : ℂ) * _) = starRingEnd ℂ (((α.re : ℤ) : ℂ) + ((α.om : ℤ) : ℂ) * _); simp only [Int.cast_sub, Int.cast_neg, map_add, map_mul, Complex.conj_ofReal, map_intCast, Complex.conj_I]; push_cast; ring
    rw [hsw, map_mul, mul_pow, hu6 eisenZeta6 (by simp [eisenNormSq, eisenZeta6]), one_mul, hec, ← map_pow, Complex.conj_im]
  have hS_pos : (∑ α ∈ S_pos, ((eisenIntToComplex α) ^ (6 * k)).im) = 0 := by
    have hbij : ∑ α ∈ S_pos, ((eisenIntToComplex (swapS6 α)) ^ (6 * k)).im = ∑ α ∈ S_pos, ((eisenIntToComplex α) ^ (6 * k)).im := Finset.sum_bij (fun α _ => swapS6 α)
      (fun α hα => by obtain ⟨hm, hom⟩ := Finset.mem_filter.mp hα; obtain ⟨⟨hlt, _⟩, hns⟩ := (mem_s6NormFinset_iff n α).mp hm; exact Finset.mem_filter.mpr ⟨(mem_s6NormFinset_iff n _).mpr ⟨⟨by dsimp [swapS6]; linarith, by dsimp [swapS6]; linarith⟩, by unfold swapS6; unfold eisenNormSq at hns ⊢; linear_combination hns⟩, by dsimp [swapS6]; linarith⟩)
      (fun _ _ _ _ h => by have h1 := congrArg EisenInt.re h; have h2 := congrArg EisenInt.om h; dsimp [swapS6] at h1 h2; exact EisenInt.ext h1 (by linarith))
      (fun β hβ => by obtain ⟨hm, hom⟩ := Finset.mem_filter.mp hβ; obtain ⟨⟨hlt, _⟩, hns⟩ := (mem_s6NormFinset_iff n β).mp hm; exact ⟨swapS6 β, Finset.mem_filter.mpr ⟨(mem_s6NormFinset_iff n _).mpr ⟨⟨by dsimp [swapS6]; linarith, by dsimp [swapS6]; linarith⟩, by unfold swapS6; unfold eisenNormSq at hns ⊢; linear_combination hns⟩, by dsimp [swapS6]; linarith⟩, by ext <;> simp [swapS6]⟩)
      (fun _ _ => rfl)
    linarith [show ∑ α ∈ S_pos, ((eisenIntToComplex (swapS6 α)) ^ (6 * k)).im = -∑ α ∈ S_pos, ((eisenIntToComplex α) ^ (6 * k)).im by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ => hswap_im α]
  have hS_zero : (∑ α ∈ S_zero, ((eisenIntToComplex α) ^ (6 * k)).im) = 0 := Finset.sum_eq_zero fun α hα => by
    obtain ⟨hm, hnot⟩ := Finset.mem_filter.mp hα; have hom0 := le_antisymm (not_lt.mp hnot) ((mem_s6NormFinset_iff n α).mp hm).1.2; rw [show eisenIntToComplex α = ((α.re : ℝ) : ℂ) by simp [eisenIntToComplex, hom0], ← Complex.ofReal_pow, Complex.ofReal_im]
  have him : (∑ α ∈ s6NormFinset n, ((eisenIntToComplex α) ^ (6 * k)).im) = 0 := by rw [← Finset.sum_filter_add_sum_filter_not (s6NormFinset n) (fun α => 0 < α.om) (fun α => ((eisenIntToComplex α) ^ (6 * k)).im)]; change (∑ α ∈ S_pos, _) + (∑ α ∈ S_zero, _) = 0; rw [hS_pos, hS_zero, add_zero]
  exact ⟨him, Complex.ext (by rw [Complex.re_sum, Complex.ofReal_re]; rfl) (by rw [Complex.im_sum, Complex.ofReal_im, him]), fun u α hu => by rw [map_mul, mul_pow, hu6 u hu, one_mul]⟩

/-- **2D `ℤ[ω]` Weight-`6k` `PS_SQ` Theta Closed Form & Zero Phase Drift:** -/
theorem smoothEisensteinPSSQTheta_exact (k : ℕ) {X : ℝ} (hX : 0 < X) : (∀ u α : EisenInt, eisenNormSq u = 1 → eisenHeckePsi k (u * α) = eisenHeckePsi k α) ∧ (∀ β : EisenInt, (eisenIntToComplex (eisenPrimaryPart (β ^ 2))) ^ (6 * k) = (eisenIntToComplex β) ^ (12 * k)) ∧ (6 : ℂ) * ∑' β : {β : EisenInt // eisenInPrimaryS6 β}, (if 2 ≤ eisenNormSq β.1 then (eisenIntToComplex (eisenPrimaryPart (β.1 ^ 2))) ^ (6 * k) * Complex.exp (-Real.pi * ((Real.sqrt (eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = ((eisenTheta6k (2 * k) (1 / X) : ℝ) : ℂ) - 6 * Complex.exp (-Real.pi / (X : ℂ)) := by
  have hsq_pow : ∀ β : EisenInt, (eisenIntToComplex (eisenPrimaryPart (β ^ 2))) ^ (6 * k) = (eisenIntToComplex β) ^ (12 * k) := fun β => by
    rcases eq_or_ne β 0 with rfl | hβ
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [eisenPrimaryPart]
      · simp [eisenPrimaryPart, zero_pow (by positivity : 6 * k ≠ 0), zero_pow (by positivity : 12 * k ≠ 0)]
    · have hd := eisenPrimaryDecompose (pow_ne_zero 2 hβ)
      have h1 : (eisenIntToComplex (eisenPrimaryUnit (β ^ 2) * eisenPrimaryPart (β ^ 2))) ^ (6 * k) = (eisenIntToComplex (eisenPrimaryPart (β ^ 2))) ^ (6 * k) := (eisen_harmonic_lattice_reality_6k k 0).2.2 _ _ hd.1
      rw [hd.2.2] at h1; rw [← h1, map_pow, ← pow_mul]; congr 1; ring
  have hsum_s6 : Summable fun α : {α : EisenInt // eisenInPrimaryS6 α} => (eisenIntToComplex α.1) ^ (6 * (2 * k)) * Complex.exp (-Real.pi * ((eisenNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) := by
    refine Summable.of_norm_bounded (summable_exp_of_shell_card Subtype.val Subtype.val_injective (fun α => eisenNormSq α.1) (fun α => (eisenNormSq_pos_iff α.1).mpr (fun h0 => by have h := α.2.1; rw [h0] at h; norm_num at h)) s6NormFinset (fun n α => (mem_s6NormFinset_iff n α.1).trans ⟨And.right, fun h => ⟨α.2, h⟩⟩) (fun n => by unfold s6NormFinset; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_image_le.trans (by rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp; nlinarith))) hX (3 * (2 * k))) fun α => ?_
    have hsq : ‖eisenIntToComplex α.1‖ ^ 2 = (eisenNormSq α.1 : ℝ) := by rw [← Complex.normSq_eq_norm_sq, eisenIntToComplex_normSq]
    rw [norm_mul, norm_pow, show 6 * (2 * k) = 2 * (3 * (2 * k)) by ring, pow_mul, hsq, Complex.norm_exp, show (-Real.pi * ((eisenNormSq α.1 : ℝ) : ℂ) / (X : ℂ)).re = -Real.pi * (eisenNormSq α.1 : ℝ) / X by rw [show -Real.pi * ((eisenNormSq α.1 : ℝ) : ℂ) / (X : ℂ) = (((-Real.pi * (eisenNormSq α.1 : ℝ) / X : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]]
  have hS6_eq := pssq_theta_fiber_aux eisenInPrimaryS6 (fun α => (eisenIntToComplex α) ^ (6 * (2 * k))) eisenNormSq s6NormFinset mem_s6NormFinset_iff (fun {α} hα => (eisenNormSq_pos_iff α).mpr fun h0 => by have h := hα.1; rw [h0] at h; norm_num at h) 6 (eisenHarmonicCoeff6k (2 * k)) (fun n => (eisen_harmonic_lattice_reality_6k (2 * k) (n + 1)).2.1) hX hsum_s6; refine ⟨fun u α hu => by rw [eisenHeckePsi_mul, eisenHeckePsi_unit hu, one_mul], hsq_pow, ?_⟩
  have hrew : ∀ β : {β : EisenInt // eisenInPrimaryS6 β}, (if 2 ≤ eisenNormSq β.1 then (eisenIntToComplex (eisenPrimaryPart (β.1 ^ 2))) ^ (6 * k) * Complex.exp (-Real.pi * ((Real.sqrt (eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = (eisenIntToComplex β.1) ^ (6 * (2 * k)) * Complex.exp (-Real.pi * ((eisenNormSq β.1 : ℝ) : ℂ) / (X : ℂ)) - (if β = ⟨1, ⟨by norm_num, by norm_num⟩⟩ then Complex.exp (-Real.pi / (X : ℂ)) else 0) := fun β => by
    have hne : β.1 ≠ 0 := fun h0 => by have h := β.2.1; rw [h0] at h; norm_num at h
    have hsqrt : Real.sqrt (eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) : ℝ) = (eisenNormSq β.1 : ℝ) := by
      have hd := eisenPrimaryDecompose (pow_ne_zero 2 hne)
      have hns : eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) = eisenNormSq (β.1 ^ 2) := by have := congrArg eisenNormSq hd.2.2; rw [eisenNormSq_mul, hd.1, one_mul] at this; exact this
      rw [hns, pow_two, eisenNormSq_mul, ← sq]; push_cast; exact Real.sqrt_sq (by exact_mod_cast eisenNormSq_nonneg β.1)
    by_cases h2 : 2 ≤ eisenNormSq β.1
    · rw [ite_true_of h2, ite_false_of (fun h1 => by rw [congrArg Subtype.val h1] at h2; norm_num [eisenNormSq] at h2), sub_zero, hsq_pow, hsqrt, show 6 * (2 * k) = 12 * k by ring]
    · have h1 : β = ⟨1, ⟨by norm_num, by norm_num⟩⟩ := Subtype.ext (s6_eq_one_of_normSq_eq_one β.2 (le_antisymm (by linarith) ((eisenNormSq_pos_iff β.1).mpr hne)))
      rw [ite_false_of h2, ite_true_of h1, h1]; simp only [map_one, one_pow, one_mul, show eisenNormSq (1 : EisenInt) = 1 by simp [eisenNormSq], Int.cast_one, Complex.ofReal_one, mul_one, sub_self]
  rw [tsum_congr hrew, hsum_s6.tsum_sub (summable_of_ne_finset_zero (s := {⟨1, ⟨by norm_num, by norm_num⟩⟩}) fun β hβ => by simp only [Finset.mem_singleton] at hβ; simp [hβ]), tsum_ite_eq, mul_sub]; exact congrArg (· - _) hS6_eq

/-- **2D Exact Smooth Square-Dilated Convolution on `Q₁`/`S₆` & `Model-B r = -1` Cancellation:** -/
theorem complexSmoothFlicker_squareDilated_conv_and_modelB (m : ℕ) (s : ℂ) (X : ℝ) (φ : ℝ → ℂ) (hsumQ : Summable fun α : {α : GaussInt // gaussInPrimaryQ1 α} => ‖(heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((gaussNormSq α.1 : ℝ) / X)‖) (hsumS : Summable fun α : {α : EisenInt // eisenInPrimaryS6 α} => ‖(eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((eisenNormSq α.1 : ℝ) / X)‖) : let wQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s); let wS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
    ((∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) =
      (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringPSSQ gaussInPrimaryQ1 gaussNormSq gaussPrimaryPart α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) +
      (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) +
      (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringMixedEven gaussInPrimaryQ1 gaussNormSq isGaussPrimaryPrime gaussPrimaryPart gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) ∧
     (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then (if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X)) else 0) + (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) =
      (2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) ∧
     (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringMixedEven gaussInPrimaryQ1 gaussNormSq isGaussPrimaryPrime gaussPrimaryPart gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) =
      ∑' β : {β : GaussInt // gaussInPrimaryQ1 β}, (if 2 ≤ gaussNormSq β.1 then wQ (β.1 ^ 2) * ∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, (if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega a.1 then wQ a.1 * φ ((gaussNormSq a.1 : ℝ) / (X / (gaussNormSq β.1 : ℝ) ^ 2)) else 0) else 0)) ∧
    ((∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) =
      (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringPSSQ eisenInPrimaryS6 eisenNormSq eisenPrimaryPart α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) +
      (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) +
      (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringMixedEven eisenInPrimaryS6 eisenNormSq isEisenPrimaryPrime eisenPrimaryPart eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) ∧
     (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then (if ∀ π, isEisenPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X)) else 0) + (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenOmega eisenNormSq eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) =
      (2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) ∧
     (∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringMixedEven eisenInPrimaryS6 eisenNormSq isEisenPrimaryPrime eisenPrimaryPart eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) =
      ∑' β : {β : EisenInt // eisenInPrimaryS6 β}, (if 2 ≤ eisenNormSq β.1 then wS (β.1 ^ 2) * ∑' a : {a : EisenInt // eisenInPrimaryS6 a}, (if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega a.1 then wS a.1 * φ ((eisenNormSq a.1 : ℝ) / (X / (eisenNormSq β.1 : ℝ) ^ 2)) else 0) else 0)) := by
  have hQ := spec_evenOmega_conv_and_modelB q1Spec (fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s)) (fun {z} hz => by dsimp only [q1Spec]; rw [heckePsi_primaryPart m hz, gaussPrimaryPart_normSq hz]) (fun {x y} hx hy => by rw [heckePsi_mul m hx hy, gaussNormSq_mul, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by exact_mod_cast gaussNormSq_nonneg x)]; ring) φ X hsumQ
  have hS := spec_evenOmega_conv_and_modelB s6Spec (fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)) (fun {z} hz => by dsimp only [s6Spec]; have hns := spec_part_norm s6Spec hz; change eisenNormSq (eisenPrimaryPart z) = eisenNormSq z at hns; rw [eisenHeckePsi_primaryPart m hz, hns]) (fun {x y} _ _ => by rw [eisenHeckePsi_mul m x y, eisenNormSq_mul, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by exact_mod_cast eisenNormSq_nonneg x)]; ring) φ X hsumS; exact ⟨⟨hQ.1, hQ.2.1, hQ.2.2.1⟩, ⟨hS.1, hS.2.1, hS.2.2.1⟩⟩

-- SECTION 4: 2D SMOOTH NEWTON–GIRARD `P-2` & DIRICHLET NORM SUMMABILITY ON `Re(s) > 1`
private lemma summable_q1_rpow {σ : ℝ} (hσ : 1 < σ) : Summable fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (gaussNormSq α.1 : ℝ) ^ (-σ) := by
  have hm_sum : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ - 1)).comp_injective Nat.succ_injective).congr fun m => by have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity); dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one, ← Real.rpow_neg hm1.le]; nth_rw 2 [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]; rw [← Real.rpow_add hm1]; congr 1; ring
  refine summable_of_sum_le (c := 4 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ)) (fun α => Real.rpow_nonneg (by exact_mod_cast gaussNormSq_nonneg α.1) _) fun u => ?_; let M := u.sup fun α => max α.1.re.toNat α.1.im.toNat
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := Finset.range M) (g := fun α => max α.1.re.toNat α.1.im.toNat - 1) (fun α hα => Finset.mem_range.mpr (by have hm1 : 1 ≤ max α.1.re.toNat α.1.im.toNat := le_max_of_le_left (by rw [← Int.ofNat_le, Int.toNat_of_nonneg α.2.1.le]; exact Int.add_one_le_of_lt α.2.1); exact Nat.lt_of_lt_of_le (Nat.sub_lt hm1 Nat.one_pos) (Finset.le_sup (f := fun x : {x : GaussInt // gaussInPrimaryQ1 x} => max x.1.re.toNat x.1.im.toNat) hα))) _]
  refine (Finset.sum_le_sum fun m _ => ?_).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hm_sum.sum_le_tsum (Finset.range M) fun _ _ => by positivity) (by positivity)); have hm_bd : ∀ α ∈ u.filter (fun x => max x.1.re.toNat x.1.im.toNat - 1 = m), (gaussNormSq α.1 : ℝ) ^ (-σ) ≤ ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) := fun α hα => by
    have hm1 : 1 ≤ max α.1.re.toNat α.1.im.toNat := le_max_of_le_left (by rw [← Int.ofNat_le, Int.toNat_of_nonneg α.2.1.le]; exact Int.add_one_le_of_lt α.2.1)
    have hmx : max α.1.re.toNat α.1.im.toNat = m + 1 := Nat.eq_add_of_sub_eq hm1 (Finset.mem_filter.mp hα).2
    have hle : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (gaussNormSq α.1 : ℝ) := by set a := α.1.re.toNat; set b := α.1.im.toNat; have hN : max a b ^ 2 ≤ a * a + b * b := (by rcases le_total a b with h | h <;> [ (rw [max_eq_right h, sq]; exact Nat.le_add_left _ _); (rw [max_eq_left h, sq]; exact Nat.le_add_right _ _) ]); have hZ : ((max a b : ℕ) : ℤ) ^ 2 ≤ gaussNormSq α.1 := (by unfold gaussNormSq; rw [← Int.toNat_of_nonneg α.2.1.le, ← Int.toNat_of_nonneg α.2.2]; exact_mod_cast hN); rw [← hmx]; exact_mod_cast hZ
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring)
  have hcard : ((u.filter (fun x => max x.1.re.toNat x.1.im.toNat - 1 = m)).card : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
    let F := ((Finset.Icc 0 (m + 1)).image fun b => (m + 1, b)) ∪ ((Finset.Icc 0 (m + 1)).image fun a => (a, m + 1)); have h1 := Finset.card_le_card_of_injOn (s := u.filter (fun x => max x.1.re.toNat x.1.im.toNat - 1 = m)) (t := F) (fun x => (x.1.re.toNat, x.1.im.toNat))
      (fun x hx => by have hm1 : 1 ≤ max x.1.re.toNat x.1.im.toNat := le_max_of_le_left (by rw [← Int.ofNat_le, Int.toNat_of_nonneg x.2.1.le]; exact Int.add_one_le_of_lt x.2.1); have hmx : max x.1.re.toNat x.1.im.toNat = m + 1 := Nat.eq_add_of_sub_eq hm1 (Finset.mem_filter.mp hx).2; rcases max_choice x.1.re.toNat x.1.im.toNat with h | h <;> rw [hmx] at h <;> [exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.1.im.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [← hmx, ← h]; exact le_max_right _ _⟩, by rw [h]⟩); exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x.1.re.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [← hmx, ← h]; exact le_max_left _ _⟩, by rw [h]⟩)])
      (fun x _ y _ heq => Subtype.ext (GaussInt.ext (by rw [← Int.toNat_of_nonneg x.2.1.le, ← Int.toNat_of_nonneg y.2.1.le, (Prod.mk.inj heq).1]) (by rw [← Int.toNat_of_nonneg x.2.2, ← Int.toNat_of_nonneg y.2.2, (Prod.mk.inj heq).2])))
    have hF1 := Finset.card_image_le (f := fun b => (m + 1, b)) (s := Finset.Icc 0 (m + 1)); have hF2 := Finset.card_image_le (f := fun a => (a, m + 1)) (s := Finset.Icc 0 (m + 1)); simp only [Nat.card_Icc, Nat.sub_zero] at hF1 hF2; have h2 : F.card ≤ 2 * (m + 2) := (Finset.card_union_le _ _).trans (by linarith); exact_mod_cast h1.trans (h2.trans (by linarith))
  exact ((Finset.sum_le_sum hm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (by positivity))
private lemma summable_s6_rpow {σ : ℝ} (hσ : 1 < σ) : Summable fun α : {α : EisenInt // eisenInPrimaryS6 α} => (eisenNormSq α.1 : ℝ) ^ (-σ) := by
  have hs6_re1 : ∀ x : {x : EisenInt // eisenInPrimaryS6 x}, 1 ≤ x.1.re.toNat := fun x => by rw [← Int.ofNat_le, Int.toNat_of_nonneg (by linarith [x.2.1, x.2.2])]; exact (by linarith [x.2.1, x.2.2] : (1 : ℤ) ≤ x.1.re)
  have hm_sum : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ - 1)).comp_injective Nat.succ_injective).congr fun m => by have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity); dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one, ← Real.rpow_neg hm1.le]; nth_rw 2 [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]; rw [← Real.rpow_add hm1]; congr 1; ring
  refine summable_of_sum_le (c := (4 : ℝ) ^ σ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ)) (fun α => Real.rpow_nonneg (by exact_mod_cast eisenNormSq_nonneg α.1) _) fun u => ?_; let M := u.sup fun α => α.1.re.toNat
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := Finset.range M) (g := fun α => α.1.re.toNat - 1) (fun α hα => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt (hs6_re1 α) Nat.one_pos) (Finset.le_sup (f := fun x : {x : EisenInt // eisenInPrimaryS6 x} => x.1.re.toNat) hα))) _]
  refine (Finset.sum_le_sum fun m _ => ?_).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hm_sum.sum_le_tsum (Finset.range M) fun _ _ => by positivity) (by positivity)); have hm_bd : ∀ α ∈ u.filter (fun x => x.1.re.toNat - 1 = m), (eisenNormSq α.1 : ℝ) ^ (-σ) ≤ (4 : ℝ) ^ σ * ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) := fun α hα => by
    have hre : ((m + 1 : ℕ) : ℤ) = α.1.re := by rw [← Nat.eq_add_of_sub_eq (hs6_re1 α) (Finset.mem_filter.mp hα).2, Int.toNat_of_nonneg (by linarith [α.2.1, α.2.2])]
    have h4 : ((m + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ (eisenNormSq α.1 : ℝ) := by have hI : ((m + 1 : ℕ) : ℤ) ^ 2 ≤ 4 * eisenNormSq α.1 := (by rw [hre]; unfold eisenNormSq; nlinarith [α.2.1, α.2.2]); have : (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (eisenNormSq α.1 : ℝ) := (by exact_mod_cast hI); linarith
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans_eq (by rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4) σ, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]; congr 2; ring)
  have hcard : (u.filter (fun x => x.1.re.toNat - 1 = m)).card ≤ m + 1 := Finset.card_le_card_of_injOn (t := Finset.range (m + 1)) (fun x => x.1.om.toNat)
    (fun x hx => Finset.mem_range.mpr (by rw [← Nat.eq_add_of_sub_eq (hs6_re1 x) (Finset.mem_filter.mp hx).2, ← Int.ofNat_lt, Int.toNat_of_nonneg x.2.2, Int.toNat_of_nonneg (by linarith [x.2.1, x.2.2])]; exact x.2.1))
    (fun x hx y hy heq => by have hrx : x.1.re = ((m + 1 : ℕ) : ℤ) := (Int.toNat_of_nonneg (by linarith [x.2.1, x.2.2])).symm.trans (congrArg Nat.cast (Nat.eq_add_of_sub_eq (hs6_re1 x) (Finset.mem_filter.mp hx).2)); have hry : y.1.re = ((m + 1 : ℕ) : ℤ) := (Int.toNat_of_nonneg (by linarith [y.2.1, y.2.2])).symm.trans (congrArg Nat.cast (Nat.eq_add_of_sub_eq (hs6_re1 y) (Finset.mem_filter.mp hy).2)); exact Subtype.ext (EisenInt.ext (hrx.trans hry.symm) ((Int.toNat_of_nonneg x.2.2).symm.trans ((congrArg Nat.cast (heq : x.1.om.toNat = y.1.om.toNat)).trans (Int.toNat_of_nonneg y.2.2))))) |>.trans (by simp [Finset.card_range])
  have hcard_R : ((u.filter (fun x => x.1.re.toNat - 1 = m)).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  exact ((Finset.sum_le_sum hm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ((mul_le_mul_of_nonneg_right hcard_R (by positivity)).trans_eq (by ring))
private lemma spec_newtonGirard_P2 {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) (f : R → ℂ) (hf_part : ∀ {z : R}, z ≠ 0 → f (S.primaryPart z) = f z) (hf_mul : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → f (x * y) = f x * f y) (hsum : Summable fun π : {π : R // S.IsPr π} => ‖f π.1‖) : (((∑' π : {π : R // S.IsPr π}, f π.1) ^ 2 - ∑' α : {α : R // S.IsPrim α}, if ringSQA S.IsPr S.primaryPart α.1 then f α.1 else 0) = (2 : ℂ) * ∑' α : {α : R // S.IsPrim α}, if ringPureP2 S.IsPr S.primaryPart α.1 then f α.1 else 0) ∧ (∀ α : R, ringPureP2 S.IsPr S.primaryPart α → S.bigOmega α = 2 ∧ ¬ ringSQA S.IsPr S.primaryPart α) := by
  have hpr_ne : ∀ {π : R}, S.IsPr π → π ≠ 0 := fun hπ => S.hprim_ne (S.hpr_prim hπ); let P := {π : R // S.IsPr π}; have hprod : Summable fun p : P × P => f p.1.1 * f p.2.1 := summable_mul_of_summable_norm hsum hsum; have hF_sum : Summable fun p : P × P => if p.1 ≠ p.2 then f p.1.1 * f p.2.1 else 0 := hprod.norm.of_norm_bounded fun p => by by_cases h : p.1 = p.2 <;> simp [h]; positivity
  have hD_sum : Summable fun p : P × P => if p.1 = p.2 then f p.1.1 * f p.2.1 else 0 := hprod.norm.of_norm_bounded fun p => by by_cases h : p.1 = p.2 <;> simp [h]; positivity
  have hsq : (∑' π : P, f π.1) ^ 2 = (∑' p : P × P, if p.1 = p.2 then f p.1.1 * f p.2.1 else 0) + (∑' p : P × P, if p.1 ≠ p.2 then f p.1.1 * f p.2.1 else 0) := by
    have hpp : (∑' π : P, f π.1) ^ 2 = ∑' p : P × P, f p.1.1 * f p.2.1 := by rw [sq, hprod.tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]
    rw [hpp, ← hD_sum.tsum_add hF_sum]; exact tsum_congr fun p => by by_cases h : p.1 = p.2 <;> simp [h]
  have hdiag : (∑' p : P × P, if p.1 = p.2 then f p.1.1 * f p.2.1 else 0) = ∑' α : {α : R // S.IsPrim α}, if ringSQA S.IsPr S.primaryPart α.1 then f α.1 else 0 := by
    have hinj_diag : Function.Injective (fun π : P => (π, π)) := fun _ _ h => (Prod.mk.inj h).1
    have h1 : (∑' p : P × P, if p.1 = p.2 then f p.1.1 * f p.2.1 else 0) = ∑' π : P, f π.1 * f π.1 := (hinj_diag.tsum_eq (f := fun p : P × P => if p.1 = p.2 then f p.1.1 * f p.2.1 else 0) fun p hp => by rw [Function.mem_support] at hp; by_cases h : p.1 = p.2 <;> [exact ⟨p.1, Prod.ext rfl h⟩; exact absurd (ite_false_of h) hp]).symm.trans (tsum_congr fun π => by simp)
    let ψ : P → {α : R // S.IsPrim α} := fun π => ⟨S.primaryPart (π.1 ^ 2), (S.hdec (pow_ne_zero 2 (hpr_ne π.2))).2.1⟩
    have hψ_inj : Function.Injective ψ := fun π₁ π₂ h => Subtype.ext (S.hsq_inj (S.hpr_prim π₁.2) (S.hpr_prim π₂.2) (congrArg Subtype.val h))
    have hdiag_term : ∀ π : P, f π.1 * f π.1 = if ringSQA S.IsPr S.primaryPart (ψ π).1 then f (ψ π).1 else 0 := fun π => by rw [← hf_mul (hpr_ne π.2) (hpr_ne π.2), ← pow_two, ← hf_part (pow_ne_zero 2 (hpr_ne π.2))]; exact (ite_true_of (⟨π.1, π.2, rfl⟩ : ringSQA S.IsPr S.primaryPart (ψ π).1)).symm
    rw [h1, tsum_congr hdiag_term]; exact hψ_inj.tsum_eq (f := fun α : {α : R // S.IsPrim α} => if ringSQA S.IsPr S.primaryPart α.1 then f α.1 else 0) fun α hα => by rw [Function.mem_support] at hα; by_cases hs : ringSQA S.IsPr S.primaryPart α.1 <;> [(obtain ⟨π, hπ, hαeq⟩ := hs; exact ⟨⟨π, hπ⟩, Subtype.ext hαeq.symm⟩); exact absurd (ite_false_of hs) hα]
  have hoff : (∑' p : P × P, if p.1 ≠ p.2 then f p.1.1 * f p.2.1 else 0) = 2 * ∑' α : {α : R // S.IsPrim α}, if ringPureP2 S.IsPr S.primaryPart α.1 then f α.1 else 0 := by
    let Φ : P × P → {α : R // S.IsPrim α} := fun p => ⟨S.primaryPart (p.1.1 * p.2.1), (S.hdec (mul_ne_zero (hpr_ne p.1.2) (hpr_ne p.2.2))).2.1⟩; rw [(hF_sum.hasSum.tsum_fiberwise Φ).tsum_eq.symm, ← tsum_mul_left]; refine tsum_congr fun α => ?_; by_cases hp2 : ringPureP2 S.IsPr S.primaryPart α.1
    · rw [ite_true_of hp2]; obtain ⟨π₁, π₂, hπ1, hπ2, hne, hαeq⟩ := hp2
      have hmem1 : ⟨⟨π₁, hπ1⟩, ⟨π₂, hπ2⟩⟩ ∈ Φ ⁻¹' {α} := Subtype.ext hαeq.symm; have hmem2 : ⟨⟨π₂, hπ2⟩, ⟨π₁, hπ1⟩⟩ ∈ Φ ⁻¹' {α} := Subtype.ext (by dsimp only [Φ]; rw [mul_comm]; exact hαeq.symm); have hunique : ∀ p ∈ Φ ⁻¹' {α}, p = ⟨⟨π₁, hπ1⟩, ⟨π₂, hπ2⟩⟩ ∨ p = ⟨⟨π₂, hπ2⟩, ⟨π₁, hπ1⟩⟩ := fun p hp => by
        have hpeq : S.primaryPart (p.1.1 * p.2.1) = S.primaryPart (π₁ * π₂) := (congrArg Subtype.val hp).trans hαeq; rcases S.hpr_dvd_mul p.1.2 ((spec_part_dvd S (mul_ne_zero (hpr_ne hπ1) (hpr_ne hπ2))).mp (hpeq ▸ (spec_part_dvd S (mul_ne_zero (hpr_ne p.1.2) (hpr_ne p.2.2))).mpr ⟨p.2.1, rfl⟩)) with hd1 | hd2
        · have e1 := S.hpr_dvd_eq p.1.2 hπ1 hd1; have hpeq' : S.primaryPart (π₁ * p.2.1) = S.primaryPart (π₁ * π₂) := by simpa [e1] using hpeq
          exact Or.inl (Prod.ext (Subtype.ext e1) (Subtype.ext (spec_cancel_left S (hpr_ne hπ1) (S.hpr_prim p.2.2) (S.hpr_prim hπ2) hpeq')))
        · have e1 := S.hpr_dvd_eq p.1.2 hπ2 hd2; have hpeq' : S.primaryPart (π₂ * p.2.1) = S.primaryPart (π₂ * π₁) := by rw [mul_comm π₂ π₁]; simpa [e1] using hpeq
          exact Or.inr (Prod.ext (Subtype.ext e1) (Subtype.ext (spec_cancel_left S (hpr_ne hπ2) (S.hpr_prim p.2.2) (S.hpr_prim hπ1) hpeq')))
      let e : Bool ≃ ↥(Φ ⁻¹' {α}) := { toFun := fun b => if b then ⟨⟨⟨π₁, hπ1⟩, ⟨π₂, hπ2⟩⟩, hmem1⟩ else ⟨⟨⟨π₂, hπ2⟩, ⟨π₁, hπ1⟩⟩, hmem2⟩, invFun := fun p => if p.1.1.1 = π₁ then true else false, left_inv := fun b => by cases b <;> simp [hne.symm], right_inv := fun p => by rcases hunique p.1 p.2 with h | h <;> exact Subtype.ext (by simp [h, hne.symm]) }; have hf12 : f π₁ * f π₂ = f α.1 := by rw [hαeq, hf_part (mul_ne_zero (hpr_ne hπ1) (hpr_ne hπ2)), hf_mul (hpr_ne hπ1) (hpr_ne hπ2)]
      rw [← e.tsum_eq, tsum_fintype, Fintype.sum_bool]; change (if (⟨⟨π₁, hπ1⟩, ⟨π₂, hπ2⟩⟩ : P × P).1 ≠ (⟨⟨π₁, hπ1⟩, ⟨π₂, hπ2⟩⟩ : P × P).2 then f π₁ * f π₂ else 0) + (if (⟨⟨π₂, hπ2⟩, ⟨π₁, hπ1⟩⟩ : P × P).1 ≠ (⟨⟨π₂, hπ2⟩, ⟨π₁, hπ1⟩⟩ : P × P).2 then f π₂ * f π₁ else 0) = _; rw [ite_true_of (show (⟨π₁, hπ1⟩ : P) ≠ ⟨π₂, hπ2⟩ from fun h => hne (congrArg Subtype.val h)), ite_true_of (show (⟨π₂, hπ2⟩ : P) ≠ ⟨π₁, hπ1⟩ from fun h => hne.symm (congrArg Subtype.val h)), mul_comm (f π₂), hf12]; ring
    · rw [ite_false_of hp2, mul_zero, tsum_congr fun p => ite_false_of fun hne => hp2 ⟨p.1.1.1, p.1.2.1, p.1.1.2, p.1.2.2, fun h => hne (Subtype.ext h), (congrArg Subtype.val p.2).symm⟩, tsum_zero]
  refine ⟨by rw [hsq, hdiag, hoff, add_sub_cancel_left], fun α ⟨π₁, π₂, hπ1, hπ2, hne, hαeq⟩ => ⟨by rw [hαeq, S.hbig_mul (S.hpr_prim hπ1) (S.hpr_prim hπ2), S.hbig_pr hπ1, S.hbig_pr hπ2], fun ⟨q, hq, hsq⟩ => ?_⟩⟩; have hpeq : S.primaryPart (q * q) = S.primaryPart (π₁ * π₂) := by rw [← pow_two, ← hsq, hαeq]
  rcases S.hpr_dvd_mul hq ((spec_part_dvd S (mul_ne_zero (hpr_ne hπ1) (hpr_ne hπ2))).mp (hpeq ▸ (spec_part_dvd S (mul_ne_zero (hpr_ne hq) (hpr_ne hq))).mpr ⟨q, rfl⟩)) with hd1 | hd2
  · have e1 := S.hpr_dvd_eq hq hπ1 hd1; have hpeq' : S.primaryPart (π₁ * q) = S.primaryPart (π₁ * π₂) := by simpa [e1] using hpeq
    exact hne (e1.symm.trans (spec_cancel_left S (hpr_ne hπ1) (S.hpr_prim hq) (S.hpr_prim hπ2) hpeq'))
  · have e1 := S.hpr_dvd_eq hq hπ2 hd2; have hpeq' : S.primaryPart (π₂ * q) = S.primaryPart (π₂ * π₁) := by rw [mul_comm π₂ π₁]; simpa [e1] using hpeq
    exact hne ((spec_cancel_left S (hpr_ne hπ2) (S.hpr_prim hq) (S.hpr_prim hπ1) hpeq').symm.trans e1)
/-- **2D Smooth Newton–Girard `P-2` on `Q₁` & `S₆`:** general multiplicative identity + Dirichlet specialization on `1 < Re(s)`. -/
theorem smoothFlicker2D_newtonGirard_P2_Q1_and_S6 : (∀ (fQ : GaussInt → ℂ), (∀ {z}, z ≠ 0 → fQ (gaussPrimaryPart z) = fQ z) → (∀ {x y}, x ≠ 0 → y ≠ 0 → fQ (x * y) = fQ x * fQ y) → Summable (fun π : {π : GaussInt // isGaussPrimaryPrime π} => ‖fQ π.1‖) → (((∑' π : {π : GaussInt // isGaussPrimaryPrime π}, fQ π.1) ^ 2 - ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringSQA isGaussPrimaryPrime gaussPrimaryPart α.1 then fQ α.1 else 0) = 2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringPureP2 isGaussPrimaryPrime gaussPrimaryPart α.1 then fQ α.1 else 0) ∧ (∀ α, ringPureP2 isGaussPrimaryPrime gaussPrimaryPart α → gaussBigOmega α = 2 ∧ ¬ ringSQA isGaussPrimaryPrime gaussPrimaryPart α)) ∧ (∀ (fS : EisenInt → ℂ), (∀ {z}, z ≠ 0 → fS (eisenPrimaryPart z) = fS z) → (∀ {x y}, x ≠ 0 → y ≠ 0 → fS (x * y) = fS x * fS y) → Summable (fun π : {π : EisenInt // isEisenPrimaryPrime π} => ‖fS π.1‖) → (((∑' π : {π : EisenInt // isEisenPrimaryPrime π}, fS π.1) ^ 2 - ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringSQA isEisenPrimaryPrime eisenPrimaryPart α.1 then fS α.1 else 0) = 2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringPureP2 isEisenPrimaryPrime eisenPrimaryPart α.1 then fS α.1 else 0) ∧ (∀ α, ringPureP2 isEisenPrimaryPrime eisenPrimaryPart α → eisenBigOmega α = 2 ∧ ¬ ringSQA isEisenPrimaryPrime eisenPrimaryPart α)) ∧ (∀ (m : ℕ) {s : ℂ}, 1 < s.re → let fQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s); let fS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
      (((∑' π : {π : GaussInt // isGaussPrimaryPrime π}, fQ π.1) ^ 2 - ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringSQA isGaussPrimaryPrime gaussPrimaryPart α.1 then fQ α.1 else 0) = 2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringPureP2 isGaussPrimaryPrime gaussPrimaryPart α.1 then fQ α.1 else 0) ∧
      (((∑' π : {π : EisenInt // isEisenPrimaryPrime π}, fS π.1) ^ 2 - ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringSQA isEisenPrimaryPrime eisenPrimaryPart α.1 then fS α.1 else 0) = 2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringPureP2 isEisenPrimaryPrime eisenPrimaryPart α.1 then fS α.1 else 0)) := by
  have hQ_gen : ∀ (fQ : GaussInt → ℂ), (∀ {z}, z ≠ 0 → fQ (gaussPrimaryPart z) = fQ z) → (∀ {x y}, x ≠ 0 → y ≠ 0 → fQ (x * y) = fQ x * fQ y) → Summable (fun π : {π : GaussInt // isGaussPrimaryPrime π} => ‖fQ π.1‖) → _ := fun fQ hp hm hs => spec_newtonGirard_P2 q1Spec fQ hp hm hs
  have hS_gen : ∀ (fS : EisenInt → ℂ), (∀ {z}, z ≠ 0 → fS (eisenPrimaryPart z) = fS z) → (∀ {x y}, x ≠ 0 → y ≠ 0 → fS (x * y) = fS x * fS y) → Summable (fun π : {π : EisenInt // isEisenPrimaryPrime π} => ‖fS π.1‖) → _ := fun fS hp hm hs => spec_newtonGirard_P2 s6Spec fS hp hm hs; refine ⟨hQ_gen, hS_gen, fun m s hs => ⟨?_, ?_⟩⟩
  · let fQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s)
    exact (spec_newtonGirard_P2 q1Spec fQ (fun {z} hz => by dsimp only [q1Spec, fQ]; rw [heckePsi_primaryPart m hz, gaussPrimaryPart_normSq hz]) (fun {x y} hx hy => by dsimp only [fQ]; rw [heckePsi_mul m hx hy, gaussNormSq_mul, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by exact_mod_cast gaussNormSq_nonneg x)]; ring)
      (((summable_q1_rpow hs).comp_injective (i := fun π : {π : GaussInt // isGaussPrimaryPrime π} => (⟨π.1, π.2.1⟩ : {α : GaussInt // gaussInPrimaryQ1 α})) fun a b h => Subtype.ext (congrArg (Subtype.val : {α : GaussInt // gaussInPrimaryQ1 α} → GaussInt) h)).congr fun π => by have hq : gaussInPrimaryQ1 π.1 := π.2.1; have hp := (gaussNormSq_pos_iff π.1).mpr (q1_ne_zero hq); dsimp only [Function.comp_apply, fQ]; rw [norm_mul, heckePsi_norm (q1_ne_zero hq), one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp), Complex.neg_re])).1
  · let fS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
    exact (spec_newtonGirard_P2 s6Spec fS (fun {z} hz => by dsimp only [s6Spec, fS]; have hns := spec_part_norm s6Spec hz; change eisenNormSq (eisenPrimaryPart z) = eisenNormSq z at hns; rw [eisenHeckePsi_primaryPart m hz, hns]) (fun {x y} _ _ => by dsimp only [fS]; rw [eisenHeckePsi_mul m x y, eisenNormSq_mul, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by exact_mod_cast eisenNormSq_nonneg x)]; ring)
      (((summable_s6_rpow hs).comp_injective (i := fun π : {π : EisenInt // isEisenPrimaryPrime π} => (⟨π.1, π.2.1⟩ : {α : EisenInt // eisenInPrimaryS6 α})) fun a b h => Subtype.ext (congrArg (Subtype.val : {α : EisenInt // eisenInPrimaryS6 α} → EisenInt) h)).congr fun π => by have hs6 : eisenInPrimaryS6 π.1 := π.2.1; have hne := s6Spec.hprim_ne hs6; have hp := (eisenNormSq_pos_iff π.1).mpr hne; dsimp only [Function.comp_apply, fS]; rw [norm_mul, eisenHeckePsi_norm hne, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp), Complex.neg_re])).1
-- SECTION 5: 2D ALL-`k` ABSORBER EULER DECOUPLING `(s, m) ↦ (k s, k m)` & TIMING INVARIANCE
private lemma ofReal_pow_cpow {x : ℝ} (hx : 0 < x) (k : ℕ) (z : ℂ) : ((x ^ k : ℝ) : ℂ) ^ z = (x : ℂ) ^ ((k : ℂ) * z) := by
  induction k with | zero => simp | succ j ih => rw [pow_succ', Complex.ofReal_mul, Complex.ofReal_mul_cpow hx.le, ih, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]; congr 1; push_cast; ring
/-- **2D All-`k` Absorber Scaling & Timing Invariance (`(s, m) ↦ (k s, k m)`):** integrates `AllKPowerAbsorber2D`,
    `gaussPowClock`/`eisenPowClock` timing offsets, Hecke angular scaling, and `eft_allK_logFree_euler_reconstitution`. -/
theorem allK_absorber2D_scaling_and_timing_invariance {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (s : ℂ) : (∀ (α : GaussInt) (_hα : α ≠ 0), heckePsi m (gaussPrimaryPart (α ^ k)) = heckePsi (k * m) α ∧ ((gaussNormSq (gaussPrimaryPart (α ^ k)) : ℝ) : ℂ) ^ (-s) = ((gaussNormSq α : ℝ) : ℂ) ^ (-((k : ℂ) * s))) ∧ (∀ (α : EisenInt) (_hα : α ≠ 0), eisenHeckePsi m (eisenPrimaryPart (α ^ k)) = eisenHeckePsi (k * m) α ∧ ((eisenNormSq (eisenPrimaryPart (α ^ k)) : ℝ) : ℂ) ^ (-s) = ((eisenNormSq α : ℝ) : ℂ) ^ (-((k : ℂ) * s))) ∧ (∀ (p : Nat.Primes) (cq : ℂ × ℕ), cq ∈ heckePrimeFactors m p → (cq.1 ^ k, cq.2) ∈ heckePrimeFactors (k * m) p) ∧ (∀ (p : Nat.Primes) (cq : ℂ × ℕ), cq ∈ eisenHeckePrimeFactors m p → (cq.1 ^ k, cq.2) ∈ eisenHeckePrimeFactors (k * m) p) ∧ (0 < s.re → ∀ (c : ℂ) (q : ℕ), ‖c‖ = 1 → 2 ≤ q → let z := c * (q : ℂ) ^ (-s); let zK := c ^ k * (q : ℂ) ^ (-((k : ℂ) * s))
      zK = z ^ k ∧ (1 - z) ≠ 0 ∧ (1 - zK) ≠ 0 ∧ (∑ j ∈ Finset.range k, z ^ j) * (1 - zK)⁻¹ = (1 - z)⁻¹) := by
  refine ⟨fun α hα => ⟨by rw [heckePsi_primaryPart m (pow_ne_zero k hα), heckePsi_pow m hα k]; unfold heckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring,
    by rw [gaussPrimaryPart_normSq (pow_ne_zero k hα), gaussNormSq_pow_eq, Int.cast_pow, ofReal_pow_cpow (by exact_mod_cast (gaussNormSq_pos_iff α).mpr hα) k (-s), mul_neg]⟩,
    fun α hα => ⟨by rw [eisenHeckePsi_primaryPart m (pow_ne_zero k hα)]; have hpe : ∀ j : ℕ, eisenHeckePsi m (α ^ j) = eisenHeckePsi m α ^ j := fun j => (by induction j with | zero => simp [eisenHeckePsi_unit (u := 1) (by simp [eisenNormSq])] | succ r ih => rw [pow_succ, eisenHeckePsi_mul, ih, pow_succ]); rw [hpe k]; unfold eisenHeckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring,
      by have hns := spec_part_norm s6Spec (pow_ne_zero k hα); change eisenNormSq (eisenPrimaryPart (α ^ k)) = eisenNormSq (α ^ k) at hns; have hnp : ∀ j : ℕ, eisenNormSq (α ^ j) = eisenNormSq α ^ j := fun j => (by induction j with | zero => simp [eisenNormSq] | succ r ih => rw [pow_succ, eisenNormSq_mul, ih, pow_succ]); rw [hns, hnp k, Int.cast_pow, ofReal_pow_cpow (by exact_mod_cast (eisenNormSq_pos_iff α).mpr hα) k (-s), mul_neg]⟩,
    fun p cq hcq => by have hpow : ∀ α : GaussInt, heckePsi m α ^ k = heckePsi (k * m) α := fun α => (by unfold heckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring); unfold heckePrimeFactors at hcq ⊢; split_ifs at hcq ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcq ⊢ <;> first | (rcases hcq with rfl; exact Prod.ext (hpow _) rfl) | (rcases hcq with rfl; exact Prod.ext (one_pow k) rfl) | (rcases hcq with rfl | rfl <;> first | exact Or.inl (Prod.ext (hpow _) rfl) | exact Or.inr (Prod.ext (hpow _) rfl)),
    fun p cq hcq => by have hpow : ∀ α : EisenInt, eisenHeckePsi m α ^ k = eisenHeckePsi (k * m) α := fun α => (by unfold eisenHeckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring); unfold eisenHeckePrimeFactors at hcq ⊢; split_ifs at hcq ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcq ⊢ <;> first | (rcases hcq with rfl; exact Prod.ext (hpow _) rfl) | (rcases hcq with rfl; exact Prod.ext (one_pow k) rfl) | (rcases hcq with rfl | rfl <;> first | exact Or.inl (Prod.ext (hpow _) rfl) | exact Or.inr (Prod.ext (hpow _) rfl)),
    fun hs c q hc1 hq2 => ?_⟩
  have hzK : c ^ k * (q : ℂ) ^ (-((k : ℂ) * s)) = (c * (q : ℂ) ^ (-s)) ^ k := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hp : ∀ j : ℕ, ((q : ℂ) ^ (-s)) ^ j = (q : ℂ) ^ (-((j : ℂ) * s)) := fun j => by induction j with | zero => simp | succ r ih => rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add, Complex.cpow_add _ _ hq_ne]
    rw [mul_pow, hp k]
  have hz_lt : ‖c * (q : ℂ) ^ (-s)‖ < 1 := by rw [norm_mul, hc1, one_mul, Complex.norm_natCast_cpow_of_pos (by linarith), Complex.neg_re]; exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by linarith : 1 < q)) (by linarith)
  have hne1 : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := fun w hw h0 => by have := congrArg norm (sub_eq_zero.mp h0).symm; simp at this; linarith
  have hne_z := hne1 _ hz_lt; have hne_zK : 1 - c ^ k * (q : ℂ) ^ (-((k : ℂ) * s)) ≠ 0 := by rw [hzK]; exact hne1 _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz_lt (by linarith))
  exact ⟨hzK, hne_z, hne_zK, hzK ▸ eft_allK_logFree_euler_reconstitution k _ _ _ (mul_inv_cancel₀ hne_z) (mul_inv_cancel₀ (hzK ▸ hne_zK))⟩
/-- **`Q₁` Lattice Dirichlet Series = `heckeLFunction m s` on `1 < Re(s)` (and `zetaQi s` at `m = 0`):** -/
theorem q1_tsum_heckePsi_eq_heckeLFunction (m : ℕ) {s : ℂ} (hs : 1 < s.re) : Summable (fun α : {α : GaussInt // gaussInPrimaryQ1 α} => ‖heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)‖) ∧ (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) = heckeLFunction m s ∧ (m = 0 → (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) = zetaQi s) := by
  have hsn : Summable fun α : {α : GaussInt // gaussInPrimaryQ1 α} => ‖heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)‖ :=
    (summable_q1_rpow hs).congr fun α => by have hp := (gaussNormSq_pos_iff α.1).mpr (q1_ne_zero α.2); rw [norm_mul, heckePsi_norm (q1_ne_zero α.2), one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp), Complex.neg_re]
  have hL := heckeLFunction_eq_tsum_of_one_lt_re m hs; have heq : (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) = heckeLFunction m s := by
    rw [(hsn.of_norm.hasSum.tsum_fiberwise (fun α => (gaussNormSq α.1).toNat - 1)).tsum_eq.symm, hL.2.1, LSeries, hL.1.tsum_eq_zero_add, LSeries.term_zero, zero_add]; refine tsum_congr fun n => ?_; let e : ((fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (gaussNormSq α.1).toNat - 1) ⁻¹' {n}) ≃ ↥(q1NormFinset (n + 1)) :=
      { toFun := fun ⟨α, hα⟩ => ⟨α.1, (mem_q1NormFinset_iff (n + 1) α.1).mpr ⟨α.2, by have hp := (gaussNormSq_pos_iff α.1).mpr (q1_ne_zero α.2); have h1 := Int.lt_toNat.mpr hp; exact (Int.toNat_of_nonneg hp.le).symm.trans (congrArg Nat.cast (by have := Set.mem_singleton_iff.mp hα; dsimp only at this; linarith [Nat.sub_add_cancel h1] : (gaussNormSq α.1).toNat = n + 1))⟩⟩
        invFun := fun ⟨α, hα⟩ => ⟨⟨α, ((mem_q1NormFinset_iff (n + 1) α).mp hα).1⟩, by simp only [Set.mem_preimage, Set.mem_singleton_iff, ((mem_q1NormFinset_iff (n + 1) α).mp hα).2]; simp⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hts : (∑' b : ↥((fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (gaussNormSq α.1).toNat - 1) ⁻¹' {n}), heckePsi m b.1.1 * ((gaussNormSq b.1.1 : ℝ) : ℂ) ^ (-s)) = ∑' α : ↥(q1NormFinset (n + 1)), heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s) := e.tsum_eq (fun α : ↥(q1NormFinset (n + 1)) => heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s))
    rw [hts, tsum_fintype, Finset.sum_coe_sort (q1NormFinset (n + 1)) (fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s)), show ∑ α ∈ q1NormFinset (n + 1), heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s) = (∑ α ∈ q1NormFinset (n + 1), heckePsi m α) * ((n + 1 : ℕ) : ℂ) ^ (-s) by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α hα => by rw [((mem_q1NormFinset_iff (n + 1) α).mp hα).2]; push_cast; rfl,
      LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg, Nat.cast_add, Nat.cast_one]; unfold heckeCoeffC; simp
  refine ⟨hsn, heq, fun hm0 => ?_⟩; subst hm0; rw [← (heckeLFunction_eq_exp_tsum_of_one_lt_re 0 hs).trans (zetaQi_eq_exp_tsum_of_one_lt_re hs).symm, ← heq]; exact tsum_congr fun α => by unfold heckePsi; simp
private lemma spec_kAbsorber_dirichlet_factor {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {k : ℕ} (hk : 1 ≤ k) (w wK : R → ℂ) (hw_part : ∀ {z : R}, z ≠ 0 → w (S.primaryPart z) = w z) (hw_mul : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → w (x * y) = w x * w y) (hwK : ∀ T : R, S.IsPrim T → w (T ^ k) = wK T) (s : ℂ) (hsum : Summable fun α : {α : R // S.IsPrim α} => ‖w α.1 * ((S.normSq α.1 : ℝ) : ℂ) ^ (-s)‖) : (∑' a : {a : R // S.IsPrim a}, if ∀ π, S.IsPr π → ¬ (π ^ k ∣ a.1) then w a.1 * ((S.normSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * (∑' T : {T : R // S.IsPrim T}, wK T.1 * ((S.normSq T.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) = ∑' α : {α : R // S.IsPrim α}, w α.1 * ((S.normSq α.1 : ℝ) : ℂ) ^ (-s) := by
  have hkA := spec_kPowerAbsorber_exists_unique S hk; let A := {a : {a : R // S.IsPrim a} // ∀ π, S.IsPr π → ¬ (π ^ k ∣ a.1)}; let B := {T : R // S.IsPrim T}; let Φ : A × B → {α : R // S.IsPrim α} := fun p => ⟨S.primaryPart (p.1.1.1 * p.2.1 ^ k), (S.hdec (mul_ne_zero (S.hprim_ne p.1.1.2) (pow_ne_zero k (S.hprim_ne p.2.2)))).2.1⟩
  have hΦ_inj : Function.Injective Φ := fun p₁ p₂ h => by have hp := hkA.2 _ p₁.1.1.1 p₁.2.1 p₂.1.1.1 p₂.2.1 rfl p₁.1.1.2 p₁.1.2 p₁.2.2 p₂.1.1.2 p₂.1.2 p₂.2.2 (congrArg Subtype.val h); exact Prod.ext (Subtype.ext (Subtype.ext hp.1)) (Subtype.ext hp.2)
  have hns_pow : ∀ (x : R) (m : ℕ), S.normSq (x ^ m) = S.normSq x ^ m := fun x m => by induction m with | zero => simpa using S.hns1 | succ j ih => rw [pow_succ, S.hns_mul, ih, pow_succ]
  have hterm_Φ : ∀ p : A × B, w (Φ p).1 * ((S.normSq (Φ p).1 : ℝ) : ℂ) ^ (-s) = (w p.1.1.1 * ((S.normSq p.1.1.1 : ℝ) : ℂ) ^ (-s)) * (wK p.2.1 * ((S.normSq p.2.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) := fun p => by
    have ha_ne := S.hprim_ne p.1.1.2; have hT_ne := S.hprim_ne p.2.2; have hT_pos : (0 : ℝ) < (S.normSq p.2.1 : ℝ) := (by exact_mod_cast (S.hns_pos p.2.1).mpr hT_ne)
    rw [show (Φ p).1 = S.primaryPart (p.1.1.1 * p.2.1 ^ k) from rfl, hw_part (mul_ne_zero ha_ne (pow_ne_zero k hT_ne)), hw_mul ha_ne (pow_ne_zero k hT_ne), spec_part_norm S (mul_ne_zero ha_ne (pow_ne_zero k hT_ne)), S.hns_mul, hns_pow, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by exact_mod_cast ((S.hns_pos _).mpr ha_ne).le), Int.cast_pow, Complex.ofReal_pow, show ((S.normSq p.2.1 : ℝ) : ℂ) ^ k = (((S.normSq p.2.1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, ofReal_pow_cpow hT_pos k (-s), mul_neg, hwK p.2.1 p.2.2]; ring
  have hprod : Summable fun p : A × B => (w p.1.1.1 * ((S.normSq p.1.1.1 : ℝ) : ℂ) ^ (-s)) * (wK p.2.1 * ((S.normSq p.2.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) :=
    ((hsum.comp_injective hΦ_inj).congr fun p => by rw [Function.comp_apply, hterm_Φ p]).of_norm
  have hpr_eq : (∑' p : A × B, (w p.1.1.1 * ((S.normSq p.1.1.1 : ℝ) : ℂ) ^ (-s)) * (wK p.2.1 * ((S.normSq p.2.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s)))) = (∑' a : A, w a.1.1 * ((S.normSq a.1.1 : ℝ) : ℂ) ^ (-s)) * (∑' T : B, wK T.1 * ((S.normSq T.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) := by rw [hprod.tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]
  rw [← tsum_subtype_filter_eq (fun a : {a : R // S.IsPrim a} => ∀ π, S.IsPr π → ¬ (π ^ k ∣ a.1)) (fun a => w a.1 * ((S.normSq a.1 : ℝ) : ℂ) ^ (-s)), ← hpr_eq, ← tsum_congr hterm_Φ]
  exact hΦ_inj.tsum_eq (f := fun α : {α : R // S.IsPrim α} => w α.1 * ((S.normSq α.1 : ℝ) : ℂ) ^ (-s)) fun α _ => by obtain ⟨a, T, ha, haf, hT, hαeq⟩ := hkA.1 _ α.1 rfl α.2; exact ⟨(⟨⟨a, ha⟩, haf⟩, ⟨T, hT⟩), Subtype.ext hαeq.symm⟩
/-- **2D All-`k` Absorber Euler Decoupling on `1 < Re(s)` (`Q₁` `heckeLFunction`/`zetaQi` & `S₆`):** -/
theorem allK_absorber2D_euler_decoupling_on_re_gt_one {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {s : ℂ} (hs : 1 < s.re) : ((∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then heckePsi m a.1 * ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * heckeLFunction (k * m) ((k : ℂ) * s) = heckeLFunction m s) ∧ ((∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * zetaQi ((k : ℂ) * s) = zetaQi s) ∧ ((∑' a : {a : EisenInt // eisenInPrimaryS6 a}, if ∀ π, isEisenPrimaryPrime π → ¬ (π ^ k ∣ a.1) then eisenHeckePsi m a.1 * ((eisenNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * (∑' T : {T : EisenInt // eisenInPrimaryS6 T}, eisenHeckePsi (k * m) T.1 * ((eisenNormSq T.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) = ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s)) := by
  have hks : 1 < ((k : ℂ) * s).re := by have hkR : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); rw [show ((k : ℂ) * s).re = (k : ℝ) * s.re by simp [Complex.mul_re]]; nlinarith
  have hQ_m := q1_tsum_heckePsi_eq_heckeLFunction m hs; have hQ_km := q1_tsum_heckePsi_eq_heckeLFunction (k * m) hks; have hQ0 := q1_tsum_heckePsi_eq_heckeLFunction 0 hs; have hQ0_km := q1_tsum_heckePsi_eq_heckeLFunction (k * 0) hks; have hS_sum : Summable fun α : {α : EisenInt // eisenInPrimaryS6 α} => ‖eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s)‖ :=
    (summable_s6_rpow hs).congr fun α => by have hne := s6Spec.hprim_ne α.2; have hp := (eisenNormSq_pos_iff α.1).mpr hne; rw [norm_mul, eisenHeckePsi_norm hne, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp), Complex.neg_re]
  have hQ_dec := spec_kAbsorber_dirichlet_factor q1Spec hk (heckePsi m) (heckePsi (k * m)) (fun {z} hz => heckePsi_primaryPart m hz) (fun {x y} hx hy => heckePsi_mul m hx hy) (fun T hT => by rw [heckePsi_pow m (q1_ne_zero hT) k]; unfold heckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring) s hQ_m.1
  have hS_dec := spec_kAbsorber_dirichlet_factor s6Spec hk (eisenHeckePsi m) (eisenHeckePsi (k * m)) (fun {z} hz => eisenHeckePsi_primaryPart m hz) (fun {x y} _ _ => eisenHeckePsi_mul m x y) (fun T _ => by have hpe : ∀ j : ℕ, eisenHeckePsi m (T ^ j) = eisenHeckePsi m T ^ j := fun j => (by induction j with | zero => simp [eisenHeckePsi_unit (u := 1) (by simp [eisenNormSq])] | succ r ih => rw [pow_succ, eisenHeckePsi_mul, ih, pow_succ]); rw [hpe k]; unfold eisenHeckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring) s hS_sum
  have hQ0_dec := spec_kAbsorber_dirichlet_factor q1Spec hk (heckePsi 0) (heckePsi (k * 0)) (fun {z} hz => heckePsi_primaryPart 0 hz) (fun {x y} hx hy => heckePsi_mul 0 hx hy) (fun _ _ => by unfold heckePsi; simp) s hQ0.1
  change (∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then heckePsi m a.1 * ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * (∑' T : {T : GaussInt // gaussInPrimaryQ1 T}, heckePsi (k * m) T.1 * ((gaussNormSq T.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) = ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s) at hQ_dec
  change (∑' a : {a : EisenInt // eisenInPrimaryS6 a}, if ∀ π, isEisenPrimaryPrime π → ¬ (π ^ k ∣ a.1) then eisenHeckePsi m a.1 * ((eisenNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * (∑' T : {T : EisenInt // eisenInPrimaryS6 T}, eisenHeckePsi (k * m) T.1 * ((eisenNormSq T.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) = ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s) at hS_dec
  change (∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then heckePsi 0 a.1 * ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * (∑' T : {T : GaussInt // gaussInPrimaryQ1 T}, heckePsi (k * 0) T.1 * ((gaussNormSq T.1 : ℝ) : ℂ) ^ (-((k : ℂ) * s))) = ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, heckePsi 0 α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s) at hQ0_dec
  have hp0 : ∀ z : GaussInt, heckePsi 0 z = 1 := fun z => by unfold heckePsi; simp
  simp only [mul_zero, hp0, one_mul] at hQ0_dec; rw [hQ_m.2.1, hQ_km.2.1] at hQ_dec; rw [hQ0.2.2 rfl, hQ0_km.2.2 (mul_zero k)] at hQ0_dec; exact ⟨hQ_dec, hQ0_dec, hS_dec⟩
-- SECTION 6: MASTER SUMMARY THEOREM
/-- **ComplexSmoothFlicker & 2D Pseudo-Absorber Analytic Bridge Master Summary:** -/
theorem complex_smooth_flicker_and_pseudo_absorber_summary : (∀ {X Y : ℝ} (_ : 0 < X) (_ : 0 < Y) {φ₁ φ₂ : ℝ → ℂ} (_ : Continuous φ₁) (_ : Continuous φ₂) {b : ℝ} (_ : 1 < b), (φ₁ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) → (𝓕 φ₁ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) → (φ₂ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) → (𝓕 φ₂ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) → ∀ (π : GaussInt) (_hπ : π ≠ 0) {e : ℕ} (_he : 1 ≤ e), let clk_e := gaussPowClock π e; let clk_prev := gaussPowClock π (e - 1)
      (∑' p : ℤ × ℤ, (bandpass2D (gaussNormSq π) clk_e clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) = ((X * Y / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0 else 𝓕 φ₁ (clockDualFreqX clk_e X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_e Y mn.1 mn.2)) ∧
    (∀ (k : ℕ) {X : ℝ} (_hX : 0 < X), (1 ≤ k → (4 : ℂ) * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, (gaussIntToComplex α.1) ^ (4 * k) * Complex.exp (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) = ((X ^ (4 * k + 1) * heckeTheta4k k X : ℝ) : ℂ)) ∧
      (6 : ℂ) * ∑' β : {β : EisenInt // eisenInPrimaryS6 β}, (if 2 ≤ eisenNormSq β.1 then (eisenIntToComplex (eisenPrimaryPart (β.1 ^ 2))) ^ (6 * k) * Complex.exp (-Real.pi * ((Real.sqrt (eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = ((eisenTheta6k (2 * k) (1 / X) : ℝ) : ℂ) - 6 * Complex.exp (-Real.pi / (X : ℂ))) ∧
    (∀ (m : ℕ) (s : ℂ) (X : ℝ) (φ : ℝ → ℂ), Summable (fun α : {α : GaussInt // gaussInPrimaryQ1 α} => ‖(heckePsi m α.1 * ((gaussNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((gaussNormSq α.1 : ℝ) / X)‖) → Summable (fun α : {α : EisenInt // eisenInPrimaryS6 α} => ‖(eisenHeckePsi m α.1 * ((eisenNormSq α.1 : ℝ) : ℂ) ^ (-s)) * φ ((eisenNormSq α.1 : ℝ) / X)‖) →
      let wQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s); let wS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
      (((∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then (if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X)) else 0) + (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenOmega gaussNormSq gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) = 2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringEvenPB gaussNormSq isGaussPrimaryPrime gaussBigOmega α.1 then wQ α.1 * φ ((gaussNormSq α.1 : ℝ) / X) else 0) ∧
      ((∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringMixedEven eisenInPrimaryS6 eisenNormSq isEisenPrimaryPrime eisenPrimaryPart eisenBigOmega α.1 then wS α.1 * φ ((eisenNormSq α.1 : ℝ) / X) else 0) = ∑' β : {β : EisenInt // eisenInPrimaryS6 β}, (if 2 ≤ eisenNormSq β.1 then wS (β.1 ^ 2) * ∑' a : {a : EisenInt // eisenInPrimaryS6 a}, (if ringEvenPB eisenNormSq isEisenPrimaryPrime eisenBigOmega a.1 then wS a.1 * φ ((eisenNormSq a.1 : ℝ) / (X / (eisenNormSq β.1 : ℝ) ^ 2)) else 0) else 0)))) ∧
    (∀ (m : ℕ) {s : ℂ}, 1 < s.re → let fQ : GaussInt → ℂ := fun α => heckePsi m α * ((gaussNormSq α : ℝ) : ℂ) ^ (-s); let fS : EisenInt → ℂ := fun α => eisenHeckePsi m α * ((eisenNormSq α : ℝ) : ℂ) ^ (-s)
      (((∑' π : {π : GaussInt // isGaussPrimaryPrime π}, fQ π.1) ^ 2 - ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringSQA isGaussPrimaryPrime gaussPrimaryPart α.1 then fQ α.1 else 0) = 2 * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, if ringPureP2 isGaussPrimaryPrime gaussPrimaryPart α.1 then fQ α.1 else 0) ∧
      (((∑' π : {π : EisenInt // isEisenPrimaryPrime π}, fS π.1) ^ 2 - ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringSQA isEisenPrimaryPrime eisenPrimaryPart α.1 then fS α.1 else 0) = 2 * ∑' α : {α : EisenInt // eisenInPrimaryS6 α}, if ringPureP2 isEisenPrimaryPrime eisenPrimaryPart α.1 then fS α.1 else 0)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ (m : ℕ) {s : ℂ}, 1 < s.re →
      ((∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then heckePsi m a.1 * ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * heckeLFunction (k * m) ((k : ℂ) * s) = heckeLFunction m s) ∧
      ((∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * zetaQi ((k : ℂ) * s) = zetaQi s)) ∧
    (∀ (W : ℕ) (_hW : 1 ≤ W) {X : ℝ} (_hX : 0 < X), smoothWaveSetGroupSum W isGroup1PseudoSquare X (fun u => Complex.exp (-(Real.pi : ℂ) * (u : ℂ))) =
      ((1 / 2 : ℝ) : ℂ) * (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) * (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1)) - Complex.exp (-(Real.pi : ℂ) / (X : ℂ))) ∧
    (∀ (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}, (∀ π ∈ S, isGaussPrimaryPrime π) → (∀ π ∈ S, ‖θ π‖ = 1) → 0 < s.re →
      (gaussianLocalPseudoSpeciesBundle S θ s).totalEuler + (gaussianLocalPseudoSpeciesBundle S (fun π => -θ π) s).modelBEuler (-1) = 2 * ∏ π ∈ S, (1 + θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 < s.re → LSeries (fun n => if isKPowerFree k n then (1 : ℂ) else 0) s * riemannZeta ((k : ℂ) * s) = riemannZeta s) ∧
    (∀ {W : ℕ}, 1 ≤ W → ∀ (X : ℝ) {φ : ℝ → ℂ}, Summable (fun n : ℕ => ‖φ ((n : ℝ) / X)‖) → smoothModelBEvenOmegaSum W X φ 1 + smoothModelBEvenOmegaSum W X φ (-1) = (2 : ℂ) * smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ) ∧
    (∀ (k : ℕ) {s : ℂ}, 1 < s.re → -deriv (eisenHeckeLFunction k) s / eisenHeckeLFunction k s = -∑' p : Nat.Primes, eisenHeckeLogTermDeriv k p s) ∧
    (∀ {A p e r : ℕ}, 1 ≤ A → 2 ≤ p → 1 ≤ e → r < A → ∀ {X : ℝ}, 0 < X → ∀ {φ : ℝ → ℂ}, Continuous φ → ∀ {b : ℝ}, 1 < b → (φ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) → (𝓕 φ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) → (∀ y : ℝ, y ≤ 0 → φ y = 0) → Nat.Coprime p A → ∑' t : ℕ, (wavesetOrthogonalBand A p e t r : ℂ) * φ (((A * t + r : ℕ) : ℝ) / X) = ((X / ((A * p ^ (e - 1) : ℕ) : ℝ) : ℝ) : ℂ) * ∑' k : ℤ, if (p : ℤ) ∣ k then 0 else Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (((A * clockPhaseNat A (p ^ e) (r : ℤ) + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) * 𝓕 φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ))) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ (m : ℕ) (_s : ℂ) (α : GaussInt), α ≠ 0 → heckePsi m (gaussPrimaryPart (α ^ k)) = heckePsi (k * m) α) ∧
    (∀ (k : ℕ) (u_k : GaussInt) (fs : List (GaussInt × ℕ)), u_k * (kFree2D k fs * kRoot2D k fs ^ k) = u_k * listPrimePowProd2D fs) :=
  ⟨fun hX hY _ _ hc1 hc2 _ hb h1 hF1 h2 hF2 π hπ _ he => (gauss_eisen_bandpass2D_poisson_annihilation hX hY hc1 hc2 hb h1 hF1 h2 hF2).1 π hπ he |>.2,
   fun k _ hX => ⟨(heckeTheta4k_and_PSSQ_closed_form k hX).2.1, (smoothEisensteinPSSQTheta_exact k hX).2.2⟩,
   fun m s X φ hQ hS => ⟨(complexSmoothFlicker_squareDilated_conv_and_modelB m s X φ hQ hS).1.2.1, (complexSmoothFlicker_squareDilated_conv_and_modelB m s X φ hQ hS).2.2.2⟩,
   fun m _ hs => smoothFlicker2D_newtonGirard_P2_Q1_and_S6.2.2 m hs, fun hk m _ hs => ⟨(allK_absorber2D_euler_decoupling_on_re_gt_one hk m hs).1, (allK_absorber2D_euler_decoupling_on_re_gt_one hk m hs).2.1⟩,
   fun _ hW _ hX => (smoothFlicker_PS_SQ_jacobiTheta_exact hW hX).1, fun S θ _ hS hθ hs => (gaussianLocalPseudoSpeciesBundle_modelB_evenOmega_cancel S θ hS hθ hs).1,
   fun hk _ hs => (allK_powerAbsorber_euler_decoupling_on_re_gt_one hk hs).2.1,
   fun hW X _ hsum => (smoothFlicker_evenOmega_squareDilated_convolution_and_modelB hW X hsum).2.2.2.1,
   fun k _ hs => (eisenHecke_threeChannel_logDeriv k hs).1,
   fun hA hp he hr _ hX _ hc _ hb hφ hF hsupp hcop => (waveset_pulse_and_bandpass_poisson_smoothing hA hp he hr hX hc hb hφ hF hsupp).2 hcop,
   fun hk m s α hα => ((allK_absorber2D_scaling_and_timing_invariance hk m s).1 α hα).1,
   fun k u_k fs => (allKPowerAbsorber2D_factorization k u_k fs).1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerAndPseudoAbsorberBridge
