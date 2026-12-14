module

public import RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
public import RiemannHypothesis.Research.BohrLandauPrimeExMollifierZeroDensityEngine
public import RiemannHypothesis.Research.GRH61aTwinGate4EnvelopeAndGuardT4Bridge
public import RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothMellinHuxleyCollarG4ABridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.BohrLandauPrimeExMollifierZeroDensityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4EnvelopeAndGuardT4Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

@[expose] public section

/-!
# Smooth Gaussian-Mellin × `GRH61a` (`1/42`) × `GRH60b` (`Q^{A(1-σ)}`) Collar & `R8-GUARD-T5`

Formalizes the Run-7 `R7-A3` / `R7-GUARD-T5` and Run-8 `R8-T4` / `R8-GUARD-T5` analytic
bridge for `TwinGate4` `G4-A`:
1. **`C^∞` Gaussian-Mellin & `C^1` Hann vs. Perron `log Y`:**
   Exact vertical modulus `‖Φ_Gauss(σ + iγ)‖ = exp((1/2) σ_v² ((1 - σ)² - γ²))`, bridge to
   `shiftedGaussianConv` and `gaussianToeplitzWeilKernel`, exact `L^1` integral, and `C^1` Hann
   `O(|γ|^{-3})` decay (`∫_0^Y (1 + γ)^{-3} ≤ 1/2`) vs. Perron `∫_0^Y (1 + γ)^{-1} = log(1 + Y)`.
2. **`GRH61a` (`1/42`) + `GRH60b` (`Q^{A(1-σ)}`) Collar Interface (`A ∈ [2.0, 2.40]`):**
   Wires `unconditional_dh_distinct_tight_core`, `grh61a_distinct_chars_tight_42`,
   `dhContractDistinct`, `bohrLandau_zeta_collar_zero_density`, and
   `q2_obs_measure_zero_collar_obstruction` into `TwinGate4HeathBrownInterface`.
3. **`R7-GUARD-T5` & `R8-GUARD-T5` (`σ_v` Quadratic Deep-Strip Saddle-Wall Lower Bound):**
   Proves `k_deep ≥ 2 A + σ_v² / (2 log Q)` (`≥ 4 + σ_v² / (2 log Q)` for `A ≥ 2`) is both
   necessary at `(σ, γ) = (1/2, 0)` and sufficient on `[1/2, 1] × ℝ`, and proves
   `12 < max k_deep k_collar` for ALL `σ_v > 0` at `(Q = 10^12, ε = 10^{-4}, A ∈ [2.0, 2.40])`.
-/

-- ============================================================================
-- SECTION 1: `C^∞` GAUSSIAN-MELLIN KERNEL, `C^1` HANN DECAY & PERRON `log Y`
-- ============================================================================

/-- `C^∞` Gaussian-Mellin weight `Φ_Gauss(s) = exp((1/2) σ_v² (1 - s)²)` normalized by `Φ_Gauss(1) = 1`. -/
noncomputable def gaussMellinKernel (σ_v : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℝ) : ℂ) * ((σ_v : ℂ) ^ 2) * (1 - s) ^ 2)

/-- `C^1` Hann Mellin kernel `Φ_Hann(s) = (sinh z / z) * (π² / (π² + z²))` with `z = (s - 1) δ_v`. -/
noncomputable def hannMellinKernel (δ_v : ℝ) (s : ℂ) : ℂ :=
  let z : ℂ := (s - 1) * (δ_v : ℂ)
  if z = 0 then 1
  else (Complex.sinh z / z) * (((Real.pi : ℂ) ^ 2) / ((Real.pi : ℂ) ^ 2 + z ^ 2))

/-- Exact `C^∞` Gaussian-Mellin modulus, `shiftedGaussianConv` / `gaussianToeplitzWeilKernel` bridge,
    and unconditional vertical `L^1` integral `exp((1/2) σ_v² (1 - σ)²) * √(2π) / σ_v`. -/
theorem gaussMellinKernel_norm_and_shiftedGaussian_bridge (σ_v σ γ : ℝ) :
    gaussMellinKernel σ_v 1 = 1 ∧
    ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (γ : ℂ))‖ =
      Real.exp ((1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - γ ^ 2)) ∧
    (0 < σ_v →
      (∀ s : ℂ,
        gaussianToeplitzWeilKernel ({0} : Finset (Fin 1)) (1 / σ_v ^ 2) 0
          (fun _ => 0) (fun _ => 1) (1 - s) =
          ((Real.pi * σ_v ^ 2 : ℝ) : ℂ) * gaussMellinKernel σ_v s) ∧
      (∀ y : ℝ,
        shiftedGaussianConv ({0} : Finset (Fin 1)) (1 / σ_v ^ 2) 0
          (fun _ => 0) (fun _ => 1) y =
          ((Real.sqrt (Real.pi * σ_v ^ 2 / 2) : ℝ) : ℂ) *
            Complex.exp (-((y ^ 2 / (2 * σ_v ^ 2) : ℝ) : ℂ))) ∧
      Integrable (fun t : ℝ => ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (t : ℂ))‖) ∧
      (∫ t : ℝ, ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (t : ℂ))‖) =
        Real.exp ((1 / 2 : ℝ) * σ_v ^ 2 * (1 - σ) ^ 2) * Real.sqrt (2 * Real.pi) / σ_v) := by
  have hnorm : ∀ t : ℝ, ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (t : ℂ))‖ =
      Real.exp ((1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - t ^ 2)) := fun t => by
    unfold gaussMellinKernel
    rw [Complex.norm_exp]
    congr 1
    have h1s : (1 : ℂ) - ((σ : ℂ) + Complex.I * (t : ℂ)) = ((1 - σ : ℝ) : ℂ) - Complex.I * (t : ℂ) := by push_cast; ring
    have hsq : (((1 - σ : ℝ) : ℂ) - Complex.I * (t : ℂ)) ^ 2 =
        (((1 - σ) ^ 2 - t ^ 2 : ℝ) : ℂ) + ((-2 * (1 - σ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination ((t : ℂ) ^ 2) * Complex.I_sq
    rw [h1s, hsq, show (((1 / 2 : ℝ) : ℂ) * (σ_v : ℂ) ^ 2) = (((1 / 2 * σ_v ^ 2 : ℝ) : ℂ)) by push_cast; ring, mul_add]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  refine ⟨by unfold gaussMellinKernel; simp, hnorm γ, fun hσv => ?_⟩
  have hσv_ne : σ_v ≠ 0 := hσv.ne'
  refine ⟨fun s => ?_, fun y => ?_, ?_, ?_⟩
  · unfold gaussianToeplitzWeilKernel expToeplitzQuadForm gaussMellinKernel
    simp only [Finset.sum_singleton, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      map_one, mul_one, sub_zero]
    have hpi : ((Real.pi / (1 / σ_v ^ 2) : ℝ) : ℂ) = ((Real.pi * σ_v ^ 2 : ℝ) : ℂ) := by
      congr 1; field_simp [hσv_ne]
    have hexp : (1 - s) ^ 2 / (2 * ((1 / σ_v ^ 2 : ℝ) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) * (σ_v : ℂ) ^ 2 * (1 - s) ^ 2 := by
      have hC : (σ_v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσv_ne
      push_cast; field_simp [hC]
    rw [hpi, hexp]
  · unfold shiftedGaussianConv
    simp only [Finset.sum_singleton, sub_self, Complex.ofReal_zero, one_mul, map_one, sub_zero, mul_zero, zero_mul]
    rw [show Real.sqrt (Real.pi / (2 * (1 / σ_v ^ 2))) = Real.sqrt (Real.pi * σ_v ^ 2 / 2) by congr 1; field_simp [hσv_ne],
      show -(((1 / σ_v ^ 2 / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) = -((y ^ 2 / (2 * σ_v ^ 2) : ℝ) : ℂ) by push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσv_ne]]
  · refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (1 / 2 : ℝ) * σ_v ^ 2)).const_mul
      (Real.exp ((1 / 2 : ℝ) * σ_v ^ 2 * (1 - σ) ^ 2))).congr (Eventually.of_forall fun t => ?_)
    dsimp only; rw [hnorm t, show (1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - t ^ 2) =
      (1 / 2 : ℝ) * σ_v ^ 2 * (1 - σ) ^ 2 + -((1 / 2 : ℝ) * σ_v ^ 2 * t ^ 2) by ring, Real.exp_add]; ring_nf
  · have hrew : (fun t : ℝ => ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (t : ℂ))‖) =
        fun t : ℝ => Real.exp ((1 / 2 : ℝ) * σ_v ^ 2 * (1 - σ) ^ 2) * Real.exp (-(σ_v ^ 2 / 2) * t ^ 2) := funext fun t => by
      rw [hnorm t, show (1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - t ^ 2) =
        (1 / 2 : ℝ) * σ_v ^ 2 * (1 - σ) ^ 2 + -(σ_v ^ 2 / 2) * t ^ 2 by ring, Real.exp_add]
    rw [hrew, integral_const_mul, integral_gaussian (σ_v ^ 2 / 2), show Real.sqrt (Real.pi / (σ_v ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / σ_v by
        rw [show Real.pi / (σ_v ^ 2 / 2) = (2 * Real.pi) / σ_v ^ 2 by field_simp [hσv_ne], Real.sqrt_div (by positivity), Real.sqrt_sq hσv.le],
      mul_div_assoc']

/-- `C^1` Hann Mellin normalization, `O(|γ|^{-3})` decay tail (`2π ≤ |γ| δ_v`), and exact contrast
    between Perron `∫_0^Y (1 + γ)⁻¹ = log(1 + Y)` divergence and `C^1` cubic `≤ 1/2` convergence. -/
theorem hannMellinKernel_cubic_decay_and_perron_log_divergence :
    (∀ δ_v : ℝ, hannMellinKernel δ_v 1 = 1) ∧
    (∀ {δ_v σ γ : ℝ}, 0 < δ_v → 1 / 2 ≤ σ → σ ≤ 1 → 2 * Real.pi ≤ |γ| * δ_v →
      ‖hannMellinKernel δ_v ((σ : ℂ) + Complex.I * (γ : ℂ))‖ ≤
        (4 * Real.pi ^ 2 * Real.exp (δ_v / 2) / (3 * δ_v ^ 3)) * (|γ|⁻¹ ^ 3)) ∧
    (∀ {Y : ℝ}, 0 ≤ Y →
      (∫ γ in (0 : ℝ)..Y, (1 + γ)⁻¹) = Real.log (1 + Y) ∧
      (∫ γ in (0 : ℝ)..Y, ((1 + γ)⁻¹) ^ 3) = (1 / 2 : ℝ) * (1 - ((1 + Y)⁻¹) ^ 2) ∧
      (∫ γ in (0 : ℝ)..Y, ((1 + γ)⁻¹) ^ 3) ≤ 1 / 2) := by
  refine ⟨fun δ_v => by unfold hannMellinKernel; simp, fun {δ_v σ γ} hδ hσ0 hσ1 hγ => ?_,
    fun {Y} hY => ?_⟩
  · set z : ℂ := (((σ : ℂ) + Complex.I * (γ : ℂ)) - 1) * (δ_v : ℂ)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hγ_pos : 0 < |γ| := by
      by_contra hle; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hδ.le; linarith
    have hz_im : z.im = γ * δ_v := by
      simp only [z, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring
    have hz_re : z.re = (σ - 1) * δ_v := by
      simp only [z, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring
    have hz_norm_ge : |γ| * δ_v ≤ ‖z‖ := by
      have h1 := Complex.abs_im_le_norm z; rwa [hz_im, abs_mul, abs_of_pos hδ] at h1
    have hz_ge_2pi : 2 * Real.pi ≤ ‖z‖ := hγ.trans hz_norm_ge
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz_ge_2pi; linarith
    have hsinh_bd : ‖Complex.sinh z‖ ≤ Real.exp (δ_v / 2) := by
      rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hre_abs : |z.re| ≤ δ_v / 2 := by
        rw [hz_re, abs_mul, abs_of_pos hδ]
        have h1 : |σ - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [h1, hδ]
      have he1 : ‖Complex.exp z‖ ≤ Real.exp (δ_v / 2) := by
        rw [Complex.norm_exp, Real.exp_le_exp]; exact (le_abs_self _).trans hre_abs
      have he2 : ‖Complex.exp (-z)‖ ≤ Real.exp (δ_v / 2) := by
        rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]; exact (neg_le_abs _).trans hre_abs
      have hsum : ‖Complex.exp z - Complex.exp (-z)‖ / 2 ≤ (Real.exp (δ_v / 2) + Real.exp (δ_v / 2)) / 2 :=
        (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans (by linarith [he1, he2])
      exact hsum.trans_eq (by ring)
    have hden_ge : (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖(Real.pi : ℂ) ^ 2 + z ^ 2‖ := by
      have hpi2_le : Real.pi ^ 2 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 2 * Real.pi)]
      have htri := norm_sub_norm_le (z ^ 2) (-((Real.pi : ℂ) ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hpi_pos.le, add_comm] at htri
      linarith
    have hinv_den : ‖(Real.pi : ℂ) ^ 2 + z ^ 2‖⁻¹ ≤ ((3 / 4 : ℝ) * ‖z‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hden_ge
    have hinv_z : ‖z‖⁻¹ ≤ (|γ| * δ_v)⁻¹ := inv_anti₀ (mul_pos hγ_pos hδ) hz_norm_ge
    have hinv_z3 : ‖z‖⁻¹ * ((3 / 4 : ℝ) * ‖z‖ ^ 2)⁻¹ ≤ (4 / (3 * δ_v ^ 3)) * |γ|⁻¹ ^ 3 := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hpow3 : (‖z‖⁻¹) ^ 3 ≤ (|γ| * δ_v)⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) hinv_z 3
      calc ‖z‖⁻¹ * ((3 / 4 : ℝ) * ‖z‖ ^ 2)⁻¹ = (4 / 3 : ℝ) * (‖z‖⁻¹) ^ 3 := by
            field_simp [hz_pos.ne']
        _ ≤ (4 / 3 : ℝ) * ((|γ| * δ_v)⁻¹ ^ 3) := by gcongr
        _ = (4 / (3 * δ_v ^ 3)) * |γ|⁻¹ ^ 3 := by rw [mul_inv, mul_pow]; ring
    unfold hannMellinKernel; dsimp only
    rw [ite_eq_right hz_ne, norm_mul, norm_div, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hpi_pos.le, div_eq_mul_inv, div_eq_mul_inv]
    calc (‖Complex.sinh z‖ * ‖z‖⁻¹) * (Real.pi ^ 2 * ‖(Real.pi : ℂ) ^ 2 + z ^ 2‖⁻¹)
        ≤ (Real.exp (δ_v / 2) * ‖z‖⁻¹) * (Real.pi ^ 2 * ((3 / 4 : ℝ) * ‖z‖ ^ 2)⁻¹) := by gcongr
      _ = Real.pi ^ 2 * Real.exp (δ_v / 2) * (‖z‖⁻¹ * ((3 / 4 : ℝ) * ‖z‖ ^ 2)⁻¹) := by ring
      _ ≤ Real.pi ^ 2 * Real.exp (δ_v / 2) * ((4 / (3 * δ_v ^ 3)) * |γ|⁻¹ ^ 3) := by gcongr
      _ = (4 * Real.pi ^ 2 * Real.exp (δ_v / 2) / (3 * δ_v ^ 3)) * (|γ|⁻¹ ^ 3) := by ring
  · have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 + x) 1 t := fun t =>
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (zero_add 1)
    have hcont1 : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) (Set.uIcc 0 Y) :=
      ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht => by
        have ht0 := (Set.uIcc_of_le hY ▸ ht).1; linarith [ht0]
    have hd_log : ∀ t ∈ Set.uIcc 0 Y, HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + t)⁻¹ t := fun t ht =>
      ((hlin t).log (by linarith [(Set.uIcc_of_le hY ▸ ht).1])).congr_deriv (by rw [one_div])
    have hd_cub : ∀ t ∈ Set.uIcc 0 Y, HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * ((1 + x)⁻¹) ^ 2) (((1 + t)⁻¹) ^ 3) t := fun t ht => by
      have hne : 1 + t ≠ 0 := by linarith [(Set.uIcc_of_le hY ▸ ht).1]
      refine (((hlin t).inv hne).pow 2 |>.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]; norm_num; field_simp [hne]
    have hint_log : (∫ γ in (0 : ℝ)..Y, (1 + γ)⁻¹) = Real.log (1 + Y) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hcont1.intervalIntegrable]; simp
    have hint_cub : (∫ γ in (0 : ℝ)..Y, ((1 + γ)⁻¹) ^ 3) = (1 / 2 : ℝ) * (1 - ((1 + Y)⁻¹) ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_cub (hcont1.pow 3).intervalIntegrable]; simp; ring
    exact ⟨hint_log, hint_cub, by rw [hint_cub]; nlinarith [sq_nonneg ((1 + Y)⁻¹)]⟩

-- ============================================================================
-- SECTION 2: `GRH61a` (`1/42`) + `GRH60b` (`Q^{A(1-σ)}`) COLLAR & `TwinGate4`
-- ============================================================================

/-- Height-dependent `GRH61a` (`1/42`) distinct-character Deuring–Heilbronn strip boundary
    `δ_42(γ) = min(1/42, (1/129)/L(Q, γ) * log((1/400) / ((ε / log(4Q)) * L(Q, γ))))`. -/
noncomputable def dhBoundary42 (Q ε γ : ℝ) : ℝ :=
  let L : ℝ := 2 * Real.log Q + Real.log (|γ| + 3)
  min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((ε / Real.log (4 * Q)) * L)))

/-- Combined `C^∞` Gaussian-Mellin + `GRH60b` `(Q(|γ| + 3))^{A(1-σ)}` collar log-exponent. -/
noncomputable def mellinZDCollarExponent (Q A σ_v k σ γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - γ ^ 2) +
    (A * Real.log (Q * (|γ| + 3)) - (k / 2) * Real.log Q) * (1 - σ)

/-- Combined `C^∞` Gaussian-Mellin + `GRH60b` `(Q(|γ| + 3))^{A(1-σ)}` collar density. -/
noncomputable def mellinZDCollarDensity (Q A σ_v k σ γ : ℝ) : ℝ :=
  Real.exp (mellinZDCollarExponent Q A σ_v k σ γ)

/-- Pure conductor-`Q` `C^∞` Gaussian-Mellin + `Q^{A(1-σ)}` collar log-exponent. -/
noncomputable def mellinQCollarExponent (Q A σ_v k σ γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - γ ^ 2) +
    (A * Real.log Q - (k / 2) * Real.log Q) * (1 - σ)

/-- **`GRH61a` (`1/42`) Height-Strip Boundary, `dhContractDistinct` (`1/43`) & `GRH60b` Monotonicity:**
    Proves `dhBoundary42 ≤ 1 - ρ₂.re` from `grh61a_distinct_chars_tight_42`, embeds
    `dhWidth dhContractDistinct ε Q ≤ dhBoundary42 Q ε 0`, and establishes `GRH60b` monotonicity
    across `A ∈ [2.0, 2.40]`. -/
theorem grh61a_height_strip_42_and_dhContractDistinct_comparison :
    (∀ {Q N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂],
      2 ≤ N₁ → N₁ ≤ Q → 2 ≤ N₂ → N₂ ≤ Q →
      ∀ {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂},
      χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → (N₁ = N₂ → ¬ HEq χ₁ χ₂) →
      ∀ {β₁ : ℝ}, β₁ < 1 → DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
      ∀ {ρ₂ : ℂ}, ρ₂.re < 1 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
      (1 - β₁) * (2 * Real.log (Q : ℝ) + Real.log (|ρ₂.im| + 3)) ≤ 1 / 400 →
      dhBoundary42 (Q : ℝ) ((1 - β₁) * Real.log (4 * (Q : ℝ))) ρ₂.im ≤ 1 - ρ₂.re) ∧
    (∀ {Q : ℕ}, 2 ≤ Q → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 800 →
      dhWidth dhContractDistinct ε (Q : ℝ) ≤ dhBoundary42 (Q : ℝ) ε 0) ∧
    (∀ {Q : ℕ} {A₁ A₂ σ_v k σ γ : ℝ},
      2 ≤ Q → A₁ ≤ A₂ → σ ≤ 1 →
      mellinZDCollarDensity (Q : ℝ) A₁ σ_v k σ γ ≤
        mellinZDCollarDensity (Q : ℝ) A₂ σ_v k σ γ) ∧
    (dhContractDistinct.δ_abs = 1 / 43 ∧ dhContractDistinct.δ_abs < 1 / 42 ∧
      ((2 : ℝ) ≤ 215 / 100 ∧ (215 / 100 : ℝ) ≤ 30 / 13 ∧ (30 / 13 : ℝ) ≤ 24 / 10)) := by
  refine ⟨fun {Q N₁ N₂} _ _ hN₁ hN₁Q hN₂ hN₂Q {χ₁} {χ₂} h₁p h₂p h₁2 hdist {β₁} hβ₁_lt hβ₁_zero
      {ρ₂} hρ₂_re hρ₂_zero hcap => ?_,
    fun {Q} hQ {ε} hε_pos hε_hi => ?_,
    fun {Q A₁ A₂ σ_v k σ γ} hQ hA hσ => ?_,
    ⟨rfl, by unfold dhContractDistinct; norm_num, by norm_num⟩⟩
  · have h42 := grh61a_distinct_chars_tight_42 hN₁ hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hρ₂_re hρ₂_zero
    dsimp only at h42
    set L_act : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    set L_Q : ℝ := 2 * Real.log (Q : ℝ) + Real.log (|ρ₂.im| + 3)
    have hL_act_gt : 2 < L_act := by
      have h12 : (12 : ℝ) ≤ (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by
        have hN1R : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
        have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
        have him3 : (3 : ℝ) ≤ |ρ₂.im| + 3 := by linarith [abs_nonneg ρ₂.im]
        calc (12 : ℝ) = 2 * 2 * 3 := by norm_num
          _ ≤ (N₁ : ℝ) * (N₂ : ℝ) * (|ρ₂.im| + 3) := by gcongr
          _ = (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by ring
      have hexp2 : Real.exp 2 < 12 := by
        have h1 : Real.exp 1 < (2719 / 1000 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 1 ^ 2 < 12 := (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
        rwa [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h2
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le h12)
    have hL_act_pos : 0 < L_act := by linarith
    have hQ_ge2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_trans hN₁ hN₁Q
    have hL_Q_eq : L_Q = Real.log ((Q : ℝ) ^ 2 * (|ρ₂.im| + 3)) := by
      dsimp only [L_Q]; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hprod_le : (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) ≤ (Q : ℝ) ^ 2 * (|ρ₂.im| + 3) := by
      have h1 : (N₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₁Q
      have h2 : (N₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₂Q
      exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
    have hL_le : L_act ≤ L_Q := by rw [hL_Q_eq]; exact Real.log_le_log (by positivity) hprod_le
    have hL_Q_pos : 0 < L_Q := hL_act_pos.trans_le hL_le
    have hlog4Q_ne : Real.log (4 * (Q : ℝ)) ≠ 0 := (Real.log_pos (by linarith [hQ_ge2])).ne'
    have h1mb_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁_lt
    have hlog_Q_nn : 0 ≤ Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L_Q)) :=
      Real.log_nonneg ((one_le_div (mul_pos h1mb_pos hL_Q_pos)).mpr hcap)
    have hright_le : (1 / 129 : ℝ) / L_Q * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L_Q)) ≤
        (1 / 129 : ℝ) / L_act * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L_act)) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hL_act_pos hL_le)
        (Real.log_le_log (div_pos (by norm_num) (mul_pos h1mb_pos hL_Q_pos))
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos h1mb_pos hL_act_pos)
            (mul_le_mul_of_nonneg_left hL_le h1mb_pos.le))) hlog_Q_nn (by positivity)
    exact (show dhBoundary42 (Q : ℝ) ((1 - β₁) * Real.log (4 * (Q : ℝ))) ρ₂.im ≤
        min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L_act * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L_act))) by
      unfold dhBoundary42; rw [mul_div_cancel_right₀ _ hlog4Q_ne]
      exact min_le_min le_rfl hright_le).trans h42
  · have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
    set L0 : ℝ := 2 * Real.log (Q : ℝ) + Real.log (|(0 : ℝ)| + 3)
    have hL0_eq : L0 = Real.log (3 * (Q : ℝ) ^ 2) := by
      dsimp only [L0]; rw [abs_zero, zero_add, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hL0_pos : 0 < L0 := by rw [hL0_eq]; exact Real.log_pos (by nlinarith)
    have hL0_le : L0 ≤ 2 * Real.log (4 * (Q : ℝ)) := by
      calc L0 = Real.log (3 * (Q : ℝ) ^ 2) := hL0_eq
        _ ≤ Real.log ((4 * (Q : ℝ)) ^ (2 : ℕ)) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log (4 * (Q : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_dist_nn : 0 ≤ Real.log (dhContractDistinct.c₂ / ε) := by
      unfold dhContractDistinct; exact Real.log_nonneg ((one_le_div hε_pos).mpr hε_hi)
    have harg_le : (1 / 800 : ℝ) / ε ≤ (1 / 400 : ℝ) / ((ε / Real.log (4 * (Q : ℝ))) * L0) := by
      rw [div_le_div_iff₀ hε_pos (mul_pos (div_pos hε_pos hlog4Q_pos) hL0_pos)]
      have hdiv_le := (div_le_iff₀ hlog4Q_pos).mpr hL0_le
      calc (1 / 800 : ℝ) * ((ε / Real.log (4 * (Q : ℝ))) * L0)
          = ((1 / 800 : ℝ) * ε) * (L0 / Real.log (4 * (Q : ℝ))) := by ring
        _ ≤ ((1 / 800 : ℝ) * ε) * 2 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (1 / 400 : ℝ) * ε := by ring
    unfold dhWidth dhBoundary42
    refine min_le_min (by unfold dhContractDistinct; norm_num) ?_
    rw [mul_div_right_comm]
    exact mul_le_mul (by unfold dhContractDistinct; dsimp only; rw [div_le_div_iff₀ hlog4Q_pos hL0_pos]; linarith)
      (by unfold dhContractDistinct; exact Real.log_le_log (div_pos (by norm_num) hε_pos) harg_le)
      hlog_dist_nn (by positivity)
  · unfold mellinZDCollarDensity mellinZDCollarExponent
    apply Real.exp_le_exp.mpr
    have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hlog_nn : 0 ≤ Real.log ((Q : ℝ) * (|γ| + 3)) := Real.log_nonneg (by nlinarith [abs_nonneg γ])
    have h1mσ_nn : 0 ≤ 1 - σ := sub_nonneg.mpr hσ
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hlog_nn) h1mσ_nn]

/-- **`GRH61a` + `GRH60b` Collar Interface into `TwinGate4HeathBrownInterface`:**
    Pairs `dhContractDistinct_strip_hypothesis_distinct_chars` (`1/43`, `1/258`, `1/800`) and
    `GRH60b` exponent `A ∈ [2.0, 2.40]` with `G4-B` Mertens clearance (`C_BT < 1 / log(3/2)`),
    discharging `TwinGate4HeathBrownInterface P_Siegel` and unbounded twin primes, alongside
    `q2_obs_measure_zero_collar_obstruction`. -/
theorem grh61a_huxley_collar_twinGate4_interface {P_Siegel : Prop} {A : ℝ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 24 / 10)
    (h_g4a_g4b : P_Siegel → ∀ H : ℕ,
      ∃ (Q N₁ : ℕ) (_ : NeZero N₁), 2 ≤ Q ∧ 2 ≤ N₁ ∧ N₁ ≤ Q ∧ ∃ (χ₁ : DirichletCharacter ℂ N₁) (β₁ : ℝ),
        χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ β₁ < 1 ∧ DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 ∧
        (∃ (S_mm : Finset ℕ) (χ : ℕ → ℤ) (q hi L_mm : ℕ) (C_BT : ℝ),
          IsDiscreteQuadChar χ ∧ 11 ≤ q ∧ hi + 2 < q ^ 3 ∧ L_mm ≤ S_mm.card ∧ 0 < L_mm ∧
          S_mm.card ≤ L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card ∧
          C_BT < 1 / Real.log (3 / 2 : ℝ) ∧
          (∀ n ∈ S_mm, H < n ∧ q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
            ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) ∧
          (∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) ∧
          (let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
           let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
           let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
           (InertSmall_lo + InertSmall_hi : ℝ) ≤ C_BT * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ))))
    (h_no_siegel : ¬ P_Siegel → ∀ H : ℕ, ∃ (W lo hi q : ℕ) (L : List ℕ),
      H < lo ∧ 2 ≤ lo ∧ Nat.Prime q ∧ 5 ≤ q ∧ hi + 2 < q ^ 3 ∧ (∀ ℓ ∈ L, Nat.Prime ℓ ∧ 5 ≤ ℓ ∧ ℓ < q) ∧
      (∀ p : ℕ, Nat.Prime p → (p ∣ W ↔ p = 2 ∨ p = 3 ∨ p ∈ L)) ∧ (∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ℓ ∣ W) ∧
      foldT5AggregateDiscrepancy (korial3AnchorPrimes hi q) L (korial3RawCofactorRailAt lo hi) <
        ((foldT5Denom L : ℤ) * ((twinCandidates W lo hi).card : ℤ) -
          (foldT5Numer L : ℤ) * ((∑ p₁ ∈ korial3AnchorPrimes hi q, (korial3RawCofactorRailAt lo hi p₁).card : ℕ) : ℤ)) +
        (foldT5Denom L : ℤ) * ((korial3BilateralSemiprimes W lo hi q).card : ℤ)) :
    (A ∈ Set.Icc (2 : ℝ) (24 / 10)) ∧
    TwinGate4HeathBrownInterface P_Siegel ∧
    ((∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k)) ∧
    (∀ (C θ : ℝ), 0 ≤ C → θ ≤ 1 →
      Tendsto (fun T : ℝ => C * T ^ θ / (T * Real.log T)) atTop (𝓝 0)) := by
  have hiface := twinGate4HeathBrownInterface_of_g4b_mertens_envelope (fun hP H => ?_) h_no_siegel
  · exact ⟨⟨hA_lo, hA_hi⟩, hiface.1, hiface.2, q2_obs_measure_zero_collar_obstruction.1⟩
  · obtain ⟨Q, N₁, hNe, hQ, hN₁, hN₁Q, χ₁, β₁, h₁p, h₁2, hβ₁_lt, hβ₁_zero, hrest⟩ := h_g4a_g4b hP H
    exact ⟨Q, N₁, hNe, hQ, hN₁, hN₁Q, χ₁, β₁, h₁p, h₁2, hβ₁_lt, hβ₁_zero,
      dhContractDistinct_strip_hypothesis_distinct_chars hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero, hrest⟩

-- ============================================================================
-- SECTION 3: `R7-GUARD-T5` & `R8-GUARD-T5` QUADRATIC SADDLE-WALL LOWER BOUND
-- ============================================================================

/-- Exact deep-strip quadratic threshold `k_deep(A, Q, σ_v) = 2 A + σ_v² / (2 log Q)`. -/
noncomputable def kDeepThreshold (A Q σ_v : ℝ) : ℝ :=
  2 * A + σ_v ^ 2 / (2 * Real.log Q)

/-- Boundary-collar Mellin threshold `2 A + (2 / (δ log Q)) * log (100 C_col log Q / (σ_v ε))`. -/
noncomputable def kCollarThreshold (A Q δ C_col ε σ_v : ℝ) : ℝ :=
  2 * A + (2 / (δ * Real.log Q)) * Real.log (100 * C_col * Real.log Q / (σ_v * ε))

/-- **`R8-GUARD-T5` Deep-Strip Saddle-Wall Equivalence & Uniform `[1/2, 1]` Strip Bound:** -/
theorem r8_guard_t5_deep_strip_saddle_wall_iff
    {A Q σ_v k_deep : ℝ} (hQ : 1 < Q) :
    (mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 ↔
      2 * A + σ_v ^ 2 / (2 * Real.log Q) ≤ k_deep) ∧
    (0 < A → mellinZDCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 →
      2 * A + σ_v ^ 2 / (2 * Real.log Q) < k_deep) ∧
    (0 ≤ A → mellinZDCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 →
      2 * A + σ_v ^ 2 / (2 * Real.log Q) ≤ k_deep) ∧
    (2 ≤ A → 4 + σ_v ^ 2 / (2 * Real.log Q) ≤ kDeepThreshold A Q σ_v ∧
      (mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 →
        4 + σ_v ^ 2 / (2 * Real.log Q) ≤ k_deep)) ∧
    (kDeepThreshold A Q σ_v ≤ k_deep →
      ∀ {σ γ : ℝ}, 1 / 2 ≤ σ → σ ≤ 1 →
        mellinQCollarExponent Q A σ_v k_deep σ γ ≤ -(1 / 2 : ℝ) * σ_v ^ 2 * γ ^ 2 ∧
        Real.exp (mellinQCollarExponent Q A σ_v k_deep σ γ) ≤
          Real.exp (-(1 / 2 : ℝ) * σ_v ^ 2 * γ ^ 2) ∧
        Real.exp (mellinQCollarExponent Q A σ_v k_deep σ γ) ≤ 1) := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hQ_pos : 0 < Q := by linarith
  have hQ_eval : mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 =
      (Real.log Q / 4) * ((2 * A + σ_v ^ 2 / (2 * Real.log Q)) - k_deep) := by
    unfold mellinQCollarExponent; field_simp [hlogQ_pos.ne']; ring
  have hiff : mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 ↔
      2 * A + σ_v ^ 2 / (2 * Real.log Q) ≤ k_deep := by
    rw [hQ_eval]
    exact ⟨fun h => by linarith [nonpos_of_mul_nonpos_right h (by positivity)],
      fun hk => mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hk)⟩
  have hlt_log : Real.log Q < Real.log (Q * (|(0 : ℝ)| + 3)) :=
    Real.log_lt_log hQ_pos (by rw [abs_zero, zero_add]; nlinarith)
  refine ⟨hiff, fun hA_pos hzd => ?_, fun hA_nn hzd => ?_, fun hA2 => ?_, fun hk_ge {σ γ} hσ0 hσ1 => ?_⟩
  · have hzd_lt : mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 <
        mellinZDCollarExponent Q A σ_v k_deep (1 / 2) 0 := by
      unfold mellinQCollarExponent mellinZDCollarExponent
      have h1 : (A * Real.log Q - k_deep / 2 * Real.log Q) * (1 - 1 / 2 : ℝ) <
          (A * Real.log (Q * (|(0 : ℝ)| + 3)) - k_deep / 2 * Real.log Q) * (1 - 1 / 2 : ℝ) := by gcongr
      linarith
    have hq_neg : mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 < 0 := lt_of_lt_of_le hzd_lt hzd
    rw [hQ_eval] at hq_neg
    linarith [neg_of_mul_neg_right hq_neg (by positivity)]
  · have hzd_le : mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤
        mellinZDCollarExponent Q A σ_v k_deep (1 / 2) 0 := by
      unfold mellinQCollarExponent mellinZDCollarExponent
      have h1 : (A * Real.log Q - k_deep / 2 * Real.log Q) * (1 - 1 / 2 : ℝ) ≤
          (A * Real.log (Q * (|(0 : ℝ)| + 3)) - k_deep / 2 * Real.log Q) * (1 - 1 / 2 : ℝ) := by gcongr
      linarith
    exact hiff.mp (hzd_le.trans hzd)
  · exact ⟨by unfold kDeepThreshold; linarith, fun hle => by linarith [hiff.mp hle]⟩
  · have h1m_nn : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
    have h1m_le : 1 - σ ≤ 1 / 2 := by linarith
    unfold kDeepThreshold at hk_ge
    have hk1 : (2 * A + σ_v ^ 2 / (2 * Real.log Q)) * (Real.log Q / 2) ≤ k_deep * (Real.log Q / 2) :=
      mul_le_mul_of_nonneg_right hk_ge (by positivity)
    have hk2 : A * Real.log Q + σ_v ^ 2 / 4 ≤ (k_deep / 2) * Real.log Q := by
      calc A * Real.log Q + σ_v ^ 2 / 4
          = (2 * A + σ_v ^ 2 / (2 * Real.log Q)) * (Real.log Q / 2) := by field_simp [hlogQ_pos.ne']; ring
        _ ≤ k_deep * (Real.log Q / 2) := hk1
        _ = (k_deep / 2) * Real.log Q := by ring
    have hlin : (1 / 2 : ℝ) * σ_v ^ 2 * (1 - σ) + (A * Real.log Q - (k_deep / 2) * Real.log Q) ≤ 0 := by
      nlinarith [h1m_le, sq_nonneg σ_v]
    have hexp_le : mellinQCollarExponent Q A σ_v k_deep σ γ ≤ -(1 / 2 : ℝ) * σ_v ^ 2 * γ ^ 2 := by
      unfold mellinQCollarExponent; linarith [mul_nonpos_of_nonneg_of_nonpos h1m_nn hlin]
    exact ⟨hexp_le, Real.exp_le_exp.mpr hexp_le,
      (Real.exp_le_exp.mpr hexp_le).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ_v, sq_nonneg γ]))⟩

/-- **`R8-GUARD-T5` Boundary-Collar Equivalence (`kCollarThreshold`).** -/
theorem r8_guard_t5_boundary_collar_wall_iff
    {A Q δ C_col ε σ_v k : ℝ}
    (hQ : 1 < Q) (hδ : 0 < δ) (hC : 0 < C_col) (hε : 0 < ε) (hσv : 0 < σ_v) :
    C_col * (Real.log Q / σ_v) * Real.exp ((A - k / 2) * δ * Real.log Q) ≤ ε / 100 ↔
      kCollarThreshold A Q δ C_col ε σ_v ≤ k := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have hpre_pos : 0 < C_col * (Real.log Q / σ_v) := by positivity
  have hratio_pos : 0 < 100 * C_col * Real.log Q / (σ_v * ε) := by positivity
  have hrhs_eq : (ε / 100) / (C_col * (Real.log Q / σ_v)) = (100 * C_col * Real.log Q / (σ_v * ε))⁻¹ := by
    field_simp [hσv.ne', hε.ne', hC.ne', hlogQ_pos.ne']
  rw [mul_comm (C_col * (Real.log Q / σ_v)), ← le_div_iff₀ hpre_pos, hrhs_eq,
    ← Real.exp_log (inv_pos.mpr hratio_pos), Real.exp_le_exp, Real.log_inv,
    show (A - k / 2) * δ * Real.log Q = (2 * A - k) * ((δ * Real.log Q) / 2) by ring]
  have hden_pos : 0 < (δ * Real.log Q) / 2 := by positivity
  have heq : (-Real.log (100 * C_col * Real.log Q / (σ_v * ε))) / ((δ * Real.log Q) / 2) =
      -((2 / (δ * Real.log Q)) * Real.log (100 * C_col * Real.log Q / (σ_v * ε))) := by
    field_simp [hδ.ne', hlogQ_pos.ne']
  unfold kCollarThreshold
  exact ⟨fun hle => by linarith [((le_div_iff₀ hden_pos).mpr hle).trans_eq heq],
    fun hk => (le_div_iff₀ hden_pos).mp ((by linarith : 2 * A - k ≤ _).trans_eq heq.symm)⟩

/-- **`R7-GUARD-T5` & `R8-GUARD-T5` Quantitative Saddle-Wall Lower Bound (`Q = 10^12, ε = 10^{-4}`):** -/
theorem r8_guard_t5_all_sigma_v_gt_twelve_and_r7_guard_t5 :
    let Q : ℝ := (10 : ℝ) ^ 12
    let ε : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    (∀ {A : ℝ}, 2 ≤ A → A ≤ 24 / 10 →
      (77 < kDeepThreshold A Q 64 ∧ 299 < kDeepThreshold A Q 128) ∧
      (∀ {σ_v δ C_col : ℝ}, 0 < σ_v → 0 < δ → δ ≤ 1 / 2800 → (1 / 10 : ℝ) ≤ C_col →
        12 < max (kDeepThreshold A Q σ_v) (kCollarThreshold A Q δ C_col ε σ_v))) ∧
    (let w_42 : ℝ := min (1 / 42 : ℝ) ((1 / 129 : ℝ) / Real.log (4 * Q) * Real.log ((1 / 400 : ℝ) / ε))
     1162 < (2 / w_42) * Real.log (100 / ε) / Real.log Q ∧ 2 * Real.log (3 / 2 : ℝ) < 1 ∧ buchstabCapRatio < 1) := by
  intro Q ε
  have hlogQ_eq : Real.log Q = 12 * (Real.log 2 + Real.log 5) := by
    dsimp only [Q]; rw [Real.log_pow, show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlogQ_lo : (27624 / 1000 : ℝ) < Real.log Q := by rw [hlogQ_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlogQ_hi : Real.log Q < (27648 / 1000 : ℝ) := by rw [hlogQ_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by dsimp only [Q]; norm_num)
  have hexp11_lt : Real.exp 11 < 125000 := by
    have hpow : Real.exp 1 ^ 11 < (2719 / 1000 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_natCast_mul, mul_one] at hpow; exact hpow.trans (by norm_num)
  refine ⟨fun {A} hA_lo _ => ⟨⟨?_, ?_⟩, fun {σ_v δ C_col} hσv hδ hδ_hi hC => ?_⟩,
    ⟨r6_guard_t4_grh61a_k12_insufficiency.1.2.2.2.1,
      two_mul_log_three_halves_lt_one, log_two_pos_and_buchstabCapRatio_lt_one.2⟩⟩
  · unfold kDeepThreshold
    have hdiv : (73 : ℝ) < (64 : ℝ) ^ 2 / (2 * Real.log Q) := by
      rw [lt_div_iff₀ (by positivity)]
      exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlogQ_hi (by norm_num)) (by norm_num)).trans (by norm_num)
    linarith [hA_lo, hdiv]
  · unfold kDeepThreshold
    have hdiv : (295 : ℝ) < (128 : ℝ) ^ 2 / (2 * Real.log Q) := by
      rw [lt_div_iff₀ (by positivity)]
      exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlogQ_hi (by norm_num)) (by norm_num)).trans (by norm_num)
    linarith [hA_lo, hdiv]
  · by_cases hsv22 : 22 ≤ σ_v
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      unfold kDeepThreshold
      have hsq : (484 : ℝ) ≤ σ_v ^ 2 := by nlinarith [hsv22]
      have hdiv : (8 : ℝ) < σ_v ^ 2 / (2 * Real.log Q) := by
        rw [lt_div_iff₀ (by positivity)]
        exact ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlogQ_hi (by norm_num)) (by norm_num)).trans (by norm_num)).trans_le hsq
      linarith [hA_lo, hdiv]
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have hsv_lt : σ_v < 22 := not_le.mp hsv22
      have harg_gt : Real.exp 11 < 100 * C_col * Real.log Q / (σ_v * ε) := by
        refine hexp11_lt.trans ?_
        rw [lt_div_iff₀ (mul_pos hσv (by dsimp only [ε]; positivity))]
        have hσε : σ_v * ε < (22 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) := by dsimp only [ε]; exact mul_lt_mul_of_pos_right hsv_lt (by positivity)
        have hCL : (1 / 10 : ℝ) * (27624 / 1000 : ℝ) < C_col * Real.log Q := mul_lt_mul' hC hlogQ_lo (by norm_num) (by positivity)
        have h1 : (125000 : ℝ) * (σ_v * ε) < 100 * ((1 / 10 : ℝ) * (27624 / 1000 : ℝ)) :=
          (mul_lt_mul_of_pos_left hσε (by norm_num)).trans (by norm_num)
        exact h1.trans ((mul_lt_mul_of_pos_left hCL (by norm_num)).trans_eq (by ring))
      have hlog_gt11 : (11 : ℝ) < Real.log (100 * C_col * Real.log Q / (σ_v * ε)) := by
        rw [← Real.log_exp 11]; exact Real.log_lt_log (Real.exp_pos 11) harg_gt
      have hpref_gt : (1 : ℝ) < 2 / (δ * Real.log Q) := by
        rw [lt_div_iff₀ (mul_pos hδ hlogQ_pos), one_mul]
        exact (mul_le_mul hδ_hi hlogQ_hi.le hlogQ_pos.le (by norm_num)).trans_lt (by norm_num)
      unfold kCollarThreshold; nlinarith [hA_lo, hlog_gt11, hpref_gt]

-- ============================================================================
-- SECTION 4: MASTER SUMMARY THEOREM
-- ============================================================================

/-- Master summary theorem for `M8` (`SmoothMellinHuxleyCollarG4ABridge`). -/
theorem smooth_mellin_huxley_collar_g4a_summary :
    ((∀ σ_v σ γ : ℝ,
        ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (γ : ℂ))‖ =
          Real.exp ((1 / 2 : ℝ) * σ_v ^ 2 * ((1 - σ) ^ 2 - γ ^ 2)) ∧
        (0 < σ_v →
          (∀ s : ℂ, gaussianToeplitzWeilKernel ({0} : Finset (Fin 1)) (1 / σ_v ^ 2) 0
            (fun _ => 0) (fun _ => 1) (1 - s) =
            ((Real.pi * σ_v ^ 2 : ℝ) : ℂ) * gaussMellinKernel σ_v s) ∧
          Integrable (fun t : ℝ => ‖gaussMellinKernel σ_v ((σ : ℂ) + Complex.I * (t : ℂ))‖))) ∧
      (∀ {Y : ℝ}, 0 ≤ Y →
        (∫ γ in (0 : ℝ)..Y, (1 + γ)⁻¹) = Real.log (1 + Y) ∧
        (∫ γ in (0 : ℝ)..Y, ((1 + γ)⁻¹) ^ 3) ≤ 1 / 2)) ∧
    ((∀ {Q : ℕ}, 2 ≤ Q → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 800 →
        dhWidth dhContractDistinct ε (Q : ℝ) ≤ dhBoundary42 (Q : ℝ) ε 0) ∧
      (∀ {Q : ℕ} {A₁ A₂ σ_v k σ γ : ℝ}, 2 ≤ Q → A₁ ≤ A₂ → σ ≤ 1 →
        mellinZDCollarDensity (Q : ℝ) A₁ σ_v k σ γ ≤ mellinZDCollarDensity (Q : ℝ) A₂ σ_v k σ γ) ∧
      (∀ {P_Siegel : Prop}, TwinGate4HeathBrownInterface P_Siegel →
        (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k))) ∧
    ((∀ {A Q σ_v k_deep : ℝ}, 1 < Q →
        (mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 ↔ 2 * A + σ_v ^ 2 / (2 * Real.log Q) ≤ k_deep) ∧
        (2 ≤ A → mellinQCollarExponent Q A σ_v k_deep (1 / 2) 0 ≤ 0 → 4 + σ_v ^ 2 / (2 * Real.log Q) ≤ k_deep)) ∧
      (let Q : ℝ := (10 : ℝ) ^ 12; let ε : ℝ := (10 : ℝ) ^ (-4 : ℤ)
       ∀ {A : ℝ}, 2 ≤ A → A ≤ 24 / 10 →
         77 < kDeepThreshold A Q 64 ∧ 299 < kDeepThreshold A Q 128 ∧
         ∀ {σ_v δ C_col : ℝ}, 0 < σ_v → 0 < δ → δ ≤ 1 / 2800 → (1 / 10 : ℝ) ≤ C_col →
           12 < max (kDeepThreshold A Q σ_v) (kCollarThreshold A Q δ C_col ε σ_v))) := by
  refine ⟨⟨fun σ_v σ γ => ⟨(gaussMellinKernel_norm_and_shiftedGaussian_bridge σ_v σ γ).2.1,
      fun hσv => ⟨((gaussMellinKernel_norm_and_shiftedGaussian_bridge σ_v σ γ).2.2 hσv).1,
        ((gaussMellinKernel_norm_and_shiftedGaussian_bridge σ_v σ γ).2.2 hσv).2.2.1⟩⟩,
      fun hY => ⟨(hannMellinKernel_cubic_decay_and_perron_log_divergence.2.2 hY).1,
        (hannMellinKernel_cubic_decay_and_perron_log_divergence.2.2 hY).2.2⟩⟩,
    ⟨grh61a_height_strip_42_and_dhContractDistinct_comparison.2.1,
     grh61a_height_strip_42_and_dhContractDistinct_comparison.2.2.1,
     fun iface => unbounded_twin_primes_of_twinGate4HeathBrownInterface iface⟩,
    ⟨fun hQ => ⟨(r8_guard_t5_deep_strip_saddle_wall_iff hQ).1,
       fun hA2 => ((r8_guard_t5_deep_strip_saddle_wall_iff hQ).2.2.2.1 hA2).2⟩,
     fun hA2 hA24 => ⟨(r8_guard_t5_all_sigma_v_gt_twelve_and_r7_guard_t5.1 hA2 hA24).1.1,
       (r8_guard_t5_all_sigma_v_gt_twelve_and_r7_guard_t5.1 hA2 hA24).1.2,
       fun hσv hδ hδ_hi hC => (r8_guard_t5_all_sigma_v_gt_twelve_and_r7_guard_t5.1 hA2 hA24).2 hσv hδ hδ_hi hC⟩⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothMellinHuxleyCollarG4ABridge
