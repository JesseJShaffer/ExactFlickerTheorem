module

public import RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel

@[expose] public section

/-!
# `GRH22c.2a` — Exact Elementary Exponential Kernel for Imaginary Quadratic Dedekind Zeta `ζ_{ℚ(√-D)}`

For EVERY odd real primitive Dirichlet character lift `(D, χ, χZ)` (`D ≥ 2`, `χ.IsPrimitive`,
`χ.Odd`, `χ⁻¹ = χ`, `χ.rootNumber = 1`, `IsRealCharLift D χ χZ`), the Pólya convolution kernel
`dedekindQuadKernel D χZ .odd1 u = (1/2) ∫_ℝ Φ_*(v) Φ_{D, χZ, .odd1}(u - v) dv` collapses
identically — via the exact Gaussian–sinh substitution `y = 2 sinh t` (`K_{1/2}(z) = √(π/(2z)) e^{-z}`)
— into a **100% elementary exponential series (zero Bessel functions!)**:
  `dedekindQuadExpKernel D χZ u = 2 √D e^{u/2} ∑_{k ≥ 1} r_D(k) (z_k^2 - 2 z_k) e^{-z_k}`,
  `z_k = (2 π k / √D) e^u`, `r_D(k) = ∑_{d ∣ k} χZ(d)`.
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS & ARITHMETIC DIVISOR-SUM PROPERTIES
-- ============================================================================

/-- Ideal-norm divisor sum `r_D(k) = ∑_{d ∣ k} χZ(d)` for a quadratic field character lift `χZ`. -/
noncomputable def quadDivisorSum (χZ : ℤ → ℤ) (k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors, (χZ (d : ℤ) : ℝ)

/-- Exact elementary exponential kernel for imaginary quadratic Dedekind zeta `ζ_{ℚ(√-D)}`:
    `2 √D e^{u/2} ∑_{k ≥ 1} r_D(k) (z_k^2 - 2 z_k) e^{-z_k}` with `z_k = (2 π k / √D) e^u`. -/
noncomputable def dedekindQuadExpKernel (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ :=
  2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) *
    ∑' k : ℕ, quadDivisorSum χZ (k + 1) *
      ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) ^ 2 -
        2 * (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u)) *
      Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))

/-- Basic arithmetic properties of `quadDivisorSum`: `r_D(1) = 1` and `|r_D(k)| ≤ k`. -/
theorem quadDivisorSum_props {χZ : ℤ → ℤ} (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) :
    quadDivisorSum χZ 1 = 1 ∧ ∀ k : ℕ, |quadDivisorSum χZ k| ≤ (k : ℝ) := by
  refine ⟨by unfold quadDivisorSum; simp [h1], fun k => ?_⟩
  unfold quadDivisorSum
  have hcard : k.divisors.card ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc k.divisors.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card fun d hd => by
            have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hk, Nat.le_of_dvd hk hdvd⟩
        _ = k := by simp [Nat.card_Icc]
  calc |∑ d ∈ k.divisors, (χZ (d : ℤ) : ℝ)|
      ≤ ∑ d ∈ k.divisors, |(χZ (d : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => habs (d : ℤ)
    _ = (k.divisors.card : ℝ) := by simp
    _ ≤ (k : ℝ) := by exact_mod_cast hcard

-- ============================================================================
-- SECTION 2: EXACT ELEMENTARY GAUSSIAN–SINH SINGLE-TERM CONVOLUTION
-- ============================================================================

private theorem integrable_sq_mul_exp_neg_half {z : ℝ} (hz : 0 < z) :
    Integrable (fun y : ℝ => y ^ 2 * Real.exp (-(z / 2) * y ^ 2)) := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hdom := (integrable_and_integral_abs_pow_exp_neg 2 zero_lt_one).2.2.1.const_mul (Real.exp (1 / (2 * z)))
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs y, neg_one_mul]
  have hsq : 0 ≤ (Real.sqrt (z / 2) * |y| - 1 / Real.sqrt (2 * z)) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt (z / 2)) ^ 2 = z / 2 := Real.sq_sqrt hz2.le
  have h2 : (1 / Real.sqrt (2 * z)) ^ 2 = 1 / (2 * z) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have h3 : 2 * Real.sqrt (z / 2) * (1 / Real.sqrt (2 * z)) = 1 := by
    have hmul : Real.sqrt (z / 2) * Real.sqrt (2 * z) = z := by
      rw [← Real.sqrt_mul hz2.le, show z / 2 * (2 * z) = z ^ 2 by ring, Real.sqrt_sq hz.le]
    have hsr2 : Real.sqrt (2 * z) * Real.sqrt (2 * z) = 2 * z := Real.mul_self_sqrt (by positivity)
    have hlin : 2 * Real.sqrt (z / 2) = Real.sqrt (2 * z) := by
      nlinarith [Real.sqrt_nonneg (z / 2), Real.sqrt_nonneg (2 * z)]
    rw [hlin]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
  have hquad_nn : 0 ≤ (z / 2) * |y| ^ 2 - |y| + 1 / (2 * z) := by
    have hexp_eq : (Real.sqrt (z / 2) * |y| - 1 / Real.sqrt (2 * z)) ^ 2 =
        (z / 2) * |y| ^ 2 - |y| + 1 / (2 * z) := by
      linear_combination |y| ^ 2 * h1 + h2 - |y| * h3
    linarith
  calc |y| ^ 2 * Real.exp (-(z / 2) * |y| ^ 2)
      ≤ |y| ^ 2 * Real.exp (1 / (2 * z) - |y|) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    _ = Real.exp (1 / (2 * z)) * (|y| ^ 2 * Real.exp (-|y|)) := by rw [sub_eq_add_neg, Real.exp_add]; ring

private theorem integral_exp_neg_half_sq {z : ℝ} (hz : 0 < z) :
    (∫ y : ℝ, Real.exp (-(z / 2) * y ^ 2)) = Real.sqrt (2 * Real.pi / z) := by
  have h := integral_gaussian (z / 2)
  rw [show Real.pi / (z / 2) = 2 * Real.pi / z by field_simp [hz.ne']] at h
  exact (integral_congr_ae (Eventually.of_forall fun y => by ring_nf)).trans h

private theorem integral_sq_mul_exp_neg_half {z : ℝ} (hz : 0 < z) :
    (∫ y : ℝ, y ^ 2 * Real.exp (-(z / 2) * y ^ 2)) = (1 / z) * Real.sqrt (2 * Real.pi / z) := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hgauss := integral_exp_neg_half_sq hz
  have hint0 : Integrable (fun y : ℝ => Real.exp (-(z / 2) * y ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hz2
  have hint2 := integrable_sq_mul_exp_neg_half hz
  let F : ℝ → ℝ := fun y => -(1 / z) * y * Real.exp (-(z / 2) * y ^ 2)
  have hFd : ∀ y : ℝ, HasDerivAt F ((y ^ 2 - 1 / z) * Real.exp (-(z / 2) * y ^ 2)) y := fun y => by
    have h1 : HasDerivAt (fun t : ℝ => -(1 / z) * t) (-(1 / z)) y := by
      simpa using (hasDerivAt_id y).const_mul (-(1 / z))
    have h2 : HasDerivAt (fun t : ℝ => -(z / 2) * t ^ 2) (-z * y) y :=
      ((hasDerivAt_pow 2 y).const_mul (-(z / 2))).congr_deriv (by ring)
    refine (h1.mul h2.exp).congr_deriv ?_; field_simp [hz.ne']; ring
  have hlim_pos : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ => (1 / z) * (2 / z) * (1 / y)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hz,
        abs_of_pos hy, abs_of_pos (Real.exp_pos _)]
      have hfac := pow_mul_exp_neg_le_fact 1 hz2 (sq_nonneg y)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hfac
      have hinv : y ^ 2 * Real.exp (-(z / 2) * y ^ 2) ≤ 2 / z := by
        have : 1 / (z / 2) = 2 / z := by field_simp [hz.ne']
        linarith
      rw [show (1 / z) * (2 / z) * (1 / y) = (2 / z) / (z * y) by field_simp [hz.ne', hy.ne'],
        le_div_iff₀ (mul_pos hz hy)]
      calc 1 / z * y * Real.exp (-(z / 2) * y ^ 2) * (z * y)
          = y ^ 2 * Real.exp (-(z / 2) * y ^ 2) := by field_simp [hz.ne']
        _ ≤ 2 / z := hinv
    · simpa using tendsto_inv_atTop_zero.const_mul ((1 / z) * (2 / z))
  have hlim_neg : Tendsto F atBot (𝓝 0) := by
    have hodd : ∀ y : ℝ, F (-y) = -F y := fun y => by dsimp only [F]; ring_nf
    simpa [Function.comp_def, hodd] using (hlim_pos.neg).comp tendsto_neg_atBot_atTop
  have hint_sub : Integrable (fun y : ℝ => (y ^ 2 - 1 / z) * Real.exp (-(z / 2) * y ^ 2)) :=
    (hint2.sub (hint0.const_mul (1 / z))).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have hftc : (∫ y : ℝ, (y ^ 2 - 1 / z) * Real.exp (-(z / 2) * y ^ 2)) = 0 := by
    linarith [integral_of_hasDerivAt_of_tendsto hFd hint_sub hlim_neg hlim_pos]
  have hsub : (∫ y : ℝ, (y ^ 2 - 1 / z) * Real.exp (-(z / 2) * y ^ 2)) =
      (∫ y : ℝ, y ^ 2 * Real.exp (-(z / 2) * y ^ 2)) - (1 / z) * ∫ y : ℝ, Real.exp (-(z / 2) * y ^ 2) := by
    rw [← integral_const_mul, ← integral_sub hint2 (hint0.const_mul (1 / z))]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hgauss] at hsub; linarith

private theorem integrable_exp_cosh2 {z : ℝ} (hz : 0 < z) (k : ℝ) :
    Integrable (fun t : ℝ => Real.exp (k * t) * Real.exp (-z * Real.cosh (2 * t))) := by
  obtain ⟨M, _, hM⟩ := double_exp_dom_exp (c := z / 2) (half_pos hz) |k|
  have hdom : Integrable (fun t : ℝ => M * Real.exp (-|t|)) := by
    simpa using (integrable_and_integral_abs_pow_exp_neg 0 zero_lt_one).2.2.1.const_mul M
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), ← Real.exp_add]
  have hkt : k * t ≤ |k| * |t| := (le_abs_self _).trans_eq (abs_mul k t)
  have hc2 : (1 / 2 : ℝ) * Real.exp (2 * |t|) ≤ Real.cosh (2 * t) := by
    rw [Real.cosh_eq]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * t))]
    · rw [abs_of_nonpos ht]
      have h2t : 2 * -t = -(2 * t) := by ring
      rw [h2t]; linarith [Real.exp_pos (2 * t)]
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans (hM |t| (abs_nonneg t))

private theorem integral_exp_cosh2_exact {z : ℝ} (hz : 0 < z) :
    (∫ t : ℝ, Real.exp t * Real.exp (-z * Real.cosh (2 * t))) =
      Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) ∧
    (∫ t : ℝ, Real.exp (3 * t) * Real.exp (-z * Real.cosh (2 * t))) =
      (1 + 1 / z) * Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by
  have hz2 : 0 < z / 2 := half_pos hz
  have himg : (fun t : ℝ => 2 * Real.sinh t) '' (Set.univ : Set ℝ) = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    have hsq4 : 0 < Real.sqrt (y ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hgt : |y| < Real.sqrt (y ^ 2 + 4) := by
      have : |y| ^ 2 < Real.sqrt (y ^ 2 + 4) ^ 2 := by rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [abs_nonneg y]
    have hpos : 0 < (y + Real.sqrt (y ^ 2 + 4)) / 2 := by linarith [neg_le_abs y]
    refine ⟨Real.log ((y + Real.sqrt (y ^ 2 + 4)) / 2), ?_⟩
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
    have hmul4 : ((y + Real.sqrt (y ^ 2 + 4)) / 2) * ((Real.sqrt (y ^ 2 + 4) - y) / 2) = 1 := by
      have hs : Real.sqrt (y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
      linear_combination (1 / 4 : ℝ) * hs
    rw [inv_eq_of_mul_eq_one_right hmul4]; ring
  have hsub : ∀ (g : ℝ → ℝ),
      (∫ t : ℝ, (2 * Real.cosh t) * g (2 * Real.sinh t)) = ∫ y : ℝ, g y := fun g => by
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := (Set.univ : Set ℝ))
      (f := fun t : ℝ => 2 * Real.sinh t) (f' := fun t => 2 * Real.cosh t) (g := g)
      MeasurableSet.univ
      (fun t _ => ((Real.hasDerivAt_sinh t).const_mul 2).hasDerivWithinAt)
      (fun x _ y _ hxy => Real.sinh_injective (by linarith))
    rw [himg, setIntegral_univ, setIntegral_univ] at h
    rw [h]; exact integral_congr_ae (Eventually.of_forall fun t => by
      dsimp only; rw [abs_of_pos (mul_pos two_pos (Real.cosh_pos t)), smul_eq_mul])
  have hcosh2 : ∀ t : ℝ, Real.cosh (2 * t) = 1 + (2 * Real.sinh t) ^ 2 / 2 := fun t => by
    rw [Real.cosh_eq, Real.sinh_eq, show 2 * t = t + t by ring, show -(t + t) = (-t) + (-t) by ring,
      Real.exp_add, Real.exp_add]
    have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination h1
  have hcosh3 : ∀ t : ℝ, Real.cosh (3 * t) = Real.cosh t * ((2 * Real.sinh t) ^ 2 + 1) := fun t => by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq,
      show 3 * t = t + t + t by ring, show -(t + t + t) = (-t) + (-t) + (-t) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination ((1 / 2 : ℝ) * (Real.exp t + Real.exp (-t))) * h1
  have hsymm : ∀ (k : ℝ),
      (∫ t : ℝ, Real.exp (k * t) * Real.exp (-z * Real.cosh (2 * t))) =
        ∫ t : ℝ, Real.cosh (k * t) * Real.exp (-z * Real.cosh (2 * t)) := fun k => by
    have hint := integrable_exp_cosh2 hz k
    have hneg : (∫ t : ℝ, Real.exp (k * (-t)) * Real.exp (-z * Real.cosh (2 * (-t)))) =
        ∫ t : ℝ, Real.exp (k * t) * Real.exp (-z * Real.cosh (2 * t)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => Real.exp (k * t) * Real.exp (-z * Real.cosh (2 * t)))
    have hint_n : Integrable (fun t : ℝ => Real.exp (-(k * t)) * Real.exp (-z * Real.cosh (2 * t))) :=
      (integrable_exp_cosh2 hz (-k)).congr (Eventually.of_forall fun t => by dsimp only; rw [neg_mul])
    have havg : (∫ t : ℝ, Real.cosh (k * t) * Real.exp (-z * Real.cosh (2 * t))) =
        (1 / 2 : ℝ) * ((∫ t : ℝ, Real.exp (k * t) * Real.exp (-z * Real.cosh (2 * t))) +
          (∫ t : ℝ, Real.exp (-(k * t)) * Real.exp (-z * Real.cosh (2 * t)))) := by
      rw [← integral_add hint hint_n, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [Real.cosh_eq]; ring)
    have hneg' : (∫ t : ℝ, Real.exp (-(k * t)) * Real.exp (-z * Real.cosh (2 * t))) =
        ∫ t : ℝ, Real.exp (k * t) * Real.exp (-z * Real.cosh (2 * t)) := by
      rw [← hneg]; exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [mul_neg, mul_neg, Real.cosh_neg])
    linarith
  have hgauss := integral_exp_neg_half_sq hz
  have hsqrt_half : (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / z) = Real.sqrt (Real.pi / (2 * z)) := by
    have h1 : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  constructor
  · have h1 := hsymm 1; simp only [one_mul] at h1
    rw [h1]
    have h2 : (∫ t : ℝ, Real.cosh t * Real.exp (-z * Real.cosh (2 * t))) =
        ((1 / 2 : ℝ) * Real.exp (-z)) * ∫ t : ℝ, (2 * Real.cosh t) * Real.exp (-(z / 2) * (2 * Real.sinh t) ^ 2) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hcosh2 t, show -z * (1 + (2 * Real.sinh t) ^ 2 / 2) = (-z) + (-(z / 2) * (2 * Real.sinh t) ^ 2) by ring,
        Real.exp_add]; ring
    rw [h2, hsub (fun y => Real.exp (-(z / 2) * y ^ 2)), hgauss]
    calc (1 / 2 : ℝ) * Real.exp (-z) * Real.sqrt (2 * Real.pi / z)
        = ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / z)) * Real.exp (-z) := by ring
      _ = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by rw [hsqrt_half]
  · rw [hsymm 3]
    have h2 : (∫ t : ℝ, Real.cosh (3 * t) * Real.exp (-z * Real.cosh (2 * t))) =
        ((1 / 2 : ℝ) * Real.exp (-z)) *
          ∫ t : ℝ, (2 * Real.cosh t) * (((2 * Real.sinh t) ^ 2 + 1) * Real.exp (-(z / 2) * (2 * Real.sinh t) ^ 2)) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hcosh3 t, hcosh2 t,
        show -z * (1 + (2 * Real.sinh t) ^ 2 / 2) = (-z) + (-(z / 2) * (2 * Real.sinh t) ^ 2) by ring,
        Real.exp_add]; ring
    rw [h2, hsub (fun y => (y ^ 2 + 1) * Real.exp (-(z / 2) * y ^ 2))]
    have hint0 : Integrable (fun y : ℝ => Real.exp (-(z / 2) * y ^ 2)) := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hz2
    have hsplit : (∫ y : ℝ, (y ^ 2 + 1) * Real.exp (-(z / 2) * y ^ 2)) =
        (∫ y : ℝ, y ^ 2 * Real.exp (-(z / 2) * y ^ 2)) + ∫ y : ℝ, Real.exp (-(z / 2) * y ^ 2) := by
      rw [← integral_add (integrable_sq_mul_exp_neg_half hz) hint0]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hsplit, integral_sq_mul_exp_neg_half hz, hgauss]
    calc (1 / 2 : ℝ) * Real.exp (-z) * (1 / z * Real.sqrt (2 * Real.pi / z) + Real.sqrt (2 * Real.pi / z))
        = (1 + 1 / z) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / z)) * Real.exp (-z) := by ring
      _ = (1 + 1 / z) * Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by rw [hsqrt_half]

/-- **Exact Single-Term Imaginary-Quadratic Dedekind Convolution Identity (`K_{1/2}` Collapse):** -/
theorem single_odd_dedekind_conv {D m n : ℕ} (hD2 : 2 ≤ D) (hm : 1 ≤ m) (hn : 1 ≤ n) (u : ℝ) :
    (1 / 2 : ℝ) * ∫ v : ℝ, polyaTerm (m - 1) v *
        (4 * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
          Real.exp ((3 / 2 : ℝ) * (u - v))) =
      2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) *
        ((2 * Real.pi * (((m * n : ℕ) : ℝ)) / Real.sqrt (D : ℝ) * Real.exp u) ^ 2 -
          2 * (2 * Real.pi * (((m * n : ℕ) : ℝ)) / Real.sqrt (D : ℝ) * Real.exp u)) *
        Real.exp (-(2 * Real.pi * (((m * n : ℕ) : ℝ)) / Real.sqrt (D : ℝ) * Real.exp u)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set z : ℝ := 2 * Real.pi * (((m * n : ℕ) : ℝ)) / Real.sqrt (D : ℝ) * Real.exp u
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  set v₀ : ℝ := (1 / 2 : ℝ) * (u + Real.log ((n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ))))
  have he2v0 : Real.exp (2 * v₀) = Real.exp u * ((n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ))) := by
    dsimp only [v₀]
    rw [show 2 * ((1 / 2 : ℝ) * (u + Real.log ((n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ))))) =
      u + Real.log ((n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ))) by ring, Real.exp_add, Real.exp_log (by positivity)]
  have hev0_neg : Real.exp (-v₀) = Real.exp (-(u / 2)) * Real.sqrt ((m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ)) := by
    have hsq : Real.exp (-v₀) ^ 2 = (Real.exp (-(u / 2)) * Real.sqrt ((m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        show (2 : ℕ) * (-v₀) = -(2 * v₀) by push_cast; ring,
        show (2 : ℕ) * (-(u / 2)) = -u by push_cast; ring, Real.exp_neg, Real.exp_neg, he2v0]
      field_simp [hm_pos.ne', hn_pos.ne', hsrD.ne', (Real.exp_pos u).ne']
    nlinarith [Real.exp_pos (-v₀), mul_pos (Real.exp_pos (-(u / 2)))
      (Real.sqrt_pos.mpr (by positivity : 0 < (m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ)))]
  have hshift : (∫ v : ℝ, polyaTerm (m - 1) v *
      (4 * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
        Real.exp ((3 / 2 : ℝ) * (u - v)))) =
      ∫ t : ℝ, (8 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-v₀)) *
        ((z ^ 2 * (Real.exp (3 * t) * Real.exp (-z * Real.cosh (2 * t)))) -
         (3 * z * (Real.exp t * Real.exp (-z * Real.cosh (2 * t))))) := by
    rw [← MeasureTheory.integral_add_right_eq_self _ v₀]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; unfold polyaTerm; rw [Nat.sub_add_cancel hm]
    have hxm : Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)) = (z / 2) * Real.exp (2 * t) := by
      rw [show 2 * (t + v₀) = 2 * t + 2 * v₀ by ring, Real.exp_add, he2v0]
      dsimp only [z]; rw [Nat.cast_mul]; field_simp [hm_pos.ne', hsrD.ne']
    have hyn : Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ) = (z / 2) * Real.exp (-(2 * t)) := by
      have hsub : Real.exp (2 * (u - (t + v₀))) = Real.exp (2 * u) * Real.exp (-(2 * t)) / Real.exp (2 * v₀) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      have he2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      rw [hsub, he2u, he2v0]; dsimp only [z]; rw [Nat.cast_mul]
      field_simp [hm_pos.ne', hn_pos.ne', hsrD.ne', hD_pos.ne', (Real.exp_pos u).ne']
      rw [Real.sq_sqrt hD_pos.le]
    have hexp_sum : Real.exp (-(Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ)) =
        Real.exp (-z * Real.cosh (2 * t)) := by
      rw [show -Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ) =
        -(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ)) by ring,
        hxm, hyn, ← Real.exp_add, Real.cosh_eq]; congr 1; ring
    have hexp_lin : Real.exp ((t + v₀) / 2) * Real.exp ((3 / 2 : ℝ) * (u - (t + v₀))) =
        Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-v₀) * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-t) * Real.exp (2 * t) ^ 2 = Real.exp (3 * t) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * Real.exp ((t + v₀) / 2) * (4 * (Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀))) ^ 2 -
            6 * (Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
          Real.exp (-(Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
          (4 * (n : ℝ) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ)) *
            Real.exp ((3 / 2 : ℝ) * (u - (t + v₀))))
        = 8 * (n : ℝ) * (Real.exp ((t + v₀) / 2) * Real.exp ((3 / 2 : ℝ) * (u - (t + v₀)))) *
            (z ^ 2 * Real.exp (2 * t) ^ 2 - 3 * z * Real.exp (2 * t)) *
            (Real.exp (-(Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
              Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ))) := by rw [hxm]; ring
      _ = 8 * (n : ℝ) * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-v₀)) *
            (z ^ 2 * (Real.exp (-t) * Real.exp (2 * t) ^ 2) - 3 * z * (Real.exp (-t) * Real.exp (2 * t))) *
            Real.exp (-z * Real.cosh (2 * t)) := by rw [hexp_lin, hexp_sum]; ring
      _ = _ := by rw [he3, he1]; ring
  have hint1 : Integrable (fun t : ℝ => Real.exp t * Real.exp (-z * Real.cosh (2 * t))) := by
    simpa using integrable_exp_cosh2 hz_pos 1
  rw [hshift, integral_const_mul,
    integral_sub ((integrable_exp_cosh2 hz_pos 3).const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, (integral_exp_cosh2_exact hz_pos).1, (integral_exp_cosh2_exact hz_pos).2]
  have hpre : 4 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-v₀) * Real.sqrt (Real.pi / (2 * z)) =
      2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) := by
    rw [hev0_neg]
    have hsq : (4 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        (Real.exp (-(u / 2)) * Real.sqrt ((m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ))) *
        Real.sqrt (Real.pi / (2 * z))) ^ 2 = (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2)) ^ 2 := by
      have he1 : Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-(u / 2)) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hre : 4 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
          (Real.exp (-(u / 2)) * Real.sqrt ((m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ))) *
          Real.sqrt (Real.pi / (2 * z)) =
          4 * (n : ℝ) * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-(u / 2))) *
            Real.sqrt ((m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ)) * Real.sqrt (Real.pi / (2 * z)) := by ring
      rw [hre, he1, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hD_pos.le, he2]
      dsimp only [z]; rw [Nat.cast_mul]
      field_simp [hm_pos.ne', hn_pos.ne', hsrD.ne', Real.pi_ne_zero, (Real.exp_pos u).ne']
      rw [Real.sq_sqrt hD_pos.le]; ring
    have hlhs : 0 < 4 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        (Real.exp (-(u / 2)) * Real.sqrt ((m : ℝ) * Real.sqrt (D : ℝ) / (n : ℝ))) *
        Real.sqrt (Real.pi / (2 * z)) := by positivity
    nlinarith [mul_pos (mul_pos two_pos hsrD) (Real.exp_pos (u / 2))]
  have hz_cancel : z ^ 2 * (1 + 1 / z) - 3 * z = z ^ 2 - 2 * z := by field_simp [hz_pos.ne']; ring
  calc (1 / 2 : ℝ) * (8 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-v₀) *
        (z ^ 2 * ((1 + 1 / z) * Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z)) -
         3 * z * (Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z))))
      = (4 * (n : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-v₀) * Real.sqrt (Real.pi / (2 * z))) *
          (z ^ 2 * (1 + 1 / z) - 3 * z) * Real.exp (-z) := by ring
    _ = 2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) * (z ^ 2 - 2 * z) * Real.exp (-z) := by rw [hpre, hz_cancel]

-- ============================================================================
-- SECTION 3: EXACT DEDEKIND CONVOLUTION IDENTITY, EVENNESS & CONTINUITY
-- ============================================================================

/-- Exact odd real theta bridge: `charPolyaKernel D χZ .odd1 v = 2 * (complexCharLogTheta D χ v).re`
    and `charPolyaKernel D χZ .odd1 (-u) = charPolyaKernel D χZ .odd1 u`. -/
theorem charPolyaKernel_odd_bridge_and_even {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    (∀ v : ℝ, ((charPolyaKernel D χZ .odd1 v : ℝ) : ℂ) = 2 * complexCharLogTheta D χ v) ∧
    (∀ u : ℝ, charPolyaKernel D χZ .odd1 (-u) = charPolyaKernel D χZ .odd1 u) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hth : ∀ {t : ℝ}, 0 < t →
      (∑' n : ℤ, χ (n : ZMod D) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) =
        ((realParityTheta D χZ .odd1 t : ℝ) : ℂ) := fun {t} ht => by
    set c_t : ℝ := Real.pi * t / (D : ℝ)
    have hct_pos : 0 < c_t := by dsimp only [c_t]; positivity
    have hsm_nat : Summable (fun m : ℕ => χ ((m + 1 : ℕ) : ZMod D) * (((m + 1 : ℕ) : ℕ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) :=
      Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq hct_pos 1) fun m => by
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_natCast,
          show -((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)) =
            ((-c_t * ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by dsimp only [c_t]; push_cast; ring,
          Complex.ofReal_re, pow_one]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (χ.norm_le_one _)) (Real.exp_pos _).le
    have hfev : ∀ n : ℤ, χ ((-n : ℤ) : ZMod D) * ((-n : ℤ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((-n : ℤ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) =
        χ (n : ZMod D) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) := fun n => by
      have hno : χ ((-n : ℤ) : ZMod D) = -χ (n : ZMod D) := by
        rw [Int.cast_neg, show -(n : ZMod D) = (-1 : ZMod D) * (n : ZMod D) by ring, map_mul, (hodd : χ (-1 : ZMod D) = -1), neg_one_mul]
      rw [hno]; push_cast; ring_nf
    have hsumZ : Summable (fun n : ℤ => χ (n : ZMod D) * (n : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable (fun n : ℕ => χ ((n : ℤ) : ZMod D) * ((n : ℤ) : ℂ) *
          Complex.exp (-((Real.pi : ℂ) * ((n : ℤ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hsm_nat)
      exact ⟨hnat, hnat.congr fun n => (hfev (n : ℤ)).symm⟩
    rw [tsum_int_eq_zero_add_tsum_pnat hsumZ]
    simp only [Int.cast_zero, χ.map_zero' (by lia), zero_mul, zero_add]
    have hneg_eq : (∑' n : ℕ+, χ ((-(n : ℤ) : ℤ) : ZMod D) * ((-(n : ℤ) : ℤ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((-(n : ℤ) : ℤ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) =
        ∑' n : ℕ+, χ ((n : ℤ) : ZMod D) * ((n : ℤ) : ℂ) *
          Complex.exp (-((Real.pi : ℂ) * ((n : ℤ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) :=
      tsum_congr fun n => hfev (n : ℤ)
    rw [hneg_eq, ← two_mul, ← Equiv.pnatEquivNat.symm.tsum_eq]
    unfold realParityTheta
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun m => ?_
    simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Int.cast_natCast, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_natCast, Complex.ofReal_exp]
    have hl : ((χZ ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) = χ (((m + 1 : ℕ) : ℤ) : ZMod D) := hlift.1 ((m + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast] at hl; rw [hl]
    congr 2; push_cast; ring
  have hreal_eq : ∀ v : ℝ, ((charPolyaKernel D χZ .odd1 v : ℝ) : ℂ) = 2 * complexCharLogTheta D χ v := fun v => by
    unfold charPolyaKernel complexCharLogTheta complexParityThetaKernel
    simp only [hodd.not_even, ↓reduceIte, hth (Real.exp_pos (2 * v))]; push_cast; ring
  refine ⟨hreal_eq, fun u => Complex.ofReal_injective ?_⟩
  rw [hreal_eq (-u), hreal_eq u, (complexCharLogTheta_feq_and_bound hD2 hprim).1 u, hroot, one_mul, hinv]

private theorem tsum_prod_eq_tsum_divisors_real {g : ℕ × ℕ → ℝ} (hg : Summable (fun p : ℕ × ℕ => ‖g p‖)) :
    (∑' p : ℕ × ℕ, g p) = ∑' k : ℕ, ∑ d ∈ (k + 1).divisors, g (d - 1, (k + 1) / d - 1) := by
  let S : ℕ → ℝ := fun k => ∑ d ∈ (k + 1).divisors, g (d - 1, (k + 1) / d - 1)
  have hbi_eq : ∀ (f : ℕ × ℕ → ℝ) (N : ℕ),
      ∑ k ∈ Finset.range N, ∑ d ∈ (k + 1).divisors, f (d - 1, (k + 1) / d - 1) =
        ∑ p ∈ (Finset.range N).biUnion (fun k => (k + 1).divisors.image fun d => (d - 1, (k + 1) / d - 1)), f p := fun f N => by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image]
      intro d₁ hd₁ d₂ hd₂ hpair
      have h1 : d₁ - 1 = d₂ - 1 := congrArg Prod.fst hpair
      have := Nat.pos_of_mem_divisors hd₁; have := Nat.pos_of_mem_divisors hd₂; lia
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨d₂, hd₂, hpair⟩ := Finset.mem_image.mp hp2
      have hfst : d₂ - 1 = d₁ - 1 := congrArg Prod.fst hpair
      have hsnd : (k₂ + 1) / d₂ - 1 = (k₁ + 1) / d₁ - 1 := congrArg Prod.snd hpair
      have hp1' := Nat.pos_of_mem_divisors hd₁; have hp2' := Nat.pos_of_mem_divisors hd₂
      have hq1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k₁) (Nat.dvd_of_mem_divisors hd₁)) hp1'
      have hq2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k₂) (Nat.dvd_of_mem_divisors hd₂)) hp2'
      have hm1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have hm2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hd_eq : d₁ = d₂ := by lia
      have hq_eq : (k₁ + 1) / d₁ = (k₂ + 1) / d₂ := by lia
      rw [hq_eq, hd_eq] at hm1; lia
  have hS_norm : Summable (fun k : ℕ => ‖S k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sum_le _ _)
      (summable_of_sum_range_le (c := ∑' p : ℕ × ℕ, ‖g p‖)
        (fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun N => by
          rw [hbi_eq (fun p => ‖g p‖) N]; exact hg.sum_le_tsum _ (fun _ _ => norm_nonneg _))
  have hS_hasSum : HasSum S (∑' p : ℕ × ℕ, g p) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hS_norm, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hg.hasSum (ε / 2) (half_pos hε))
    refine ⟨F₀.sup (fun p => (p.1 + 1) * (p.2 + 1)), fun N hN => ?_⟩
    set F_N := (Finset.range N).biUnion (fun k => (k + 1).divisors.image fun d => (d - 1, (k + 1) / d - 1))
    have hF₀_sub : F₀ ⊆ F_N := fun p hp => by
      have hle : (p.1 + 1) * (p.2 + 1) ≤ N := le_trans (Finset.le_sup (f := fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) hp) hN
      have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
      refine Finset.mem_biUnion.mpr ⟨(p.1 + 1) * (p.2 + 1) - 1, Finset.mem_range.mpr (by lia), ?_⟩
      refine Finset.mem_image.mpr ⟨p.1 + 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hpos]; exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, by lia⟩
      · rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ (Nat.succ_pos p.1)]; ext <;> simp
    rw [show ∑ k ∈ Finset.range N, S k = ∑ p ∈ F_N, g p from hbi_eq g N, dist_eq_norm]
    have htsum_diff : (∑ p ∈ F_N, g p) - (∑' p : ℕ × ℕ, g p) = -(∑' p : ↑(↑F_N : Set (ℕ × ℕ))ᶜ, g p.1) := by
      linear_combination (Summable.of_norm hg).sum_add_tsum_compl (s := F_N)
    rw [htsum_diff, norm_neg]
    have hle1 := norm_tsum_le_tsum_norm (hg.comp_injective (Subtype.val_injective (p := fun x : ℕ × ℕ => x ∈ (↑F_N : Set (ℕ × ℕ))ᶜ)))
    have hnorm_sp := hg.sum_add_tsum_compl (s := F_N)
    have hdist_F := hF₀ F_N hF₀_sub
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hg.sum_le_tsum F_N (fun _ _ => norm_nonneg _)]), neg_sub] at hdist_F
    linarith
  exact hS_hasSum.tsum_eq.symm

private theorem inv_one_sub_exp_neg_half_le {c : ℝ} (hc : 0 < c) :
    (1 - Real.exp (-(c / 2)))⁻¹ ≤ 1 + 2 / c := by
  have he_neg : Real.exp (-(c / 2)) ≤ 1 / (1 + c / 2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (c / 2)])
  have hsub : (c / 2) / (1 + c / 2) ≤ 1 - Real.exp (-(c / 2)) := by
    have : 1 - 1 / (1 + c / 2) = (c / 2) / (1 + c / 2) := by field_simp [(by linarith : 1 + c / 2 ≠ 0)]; ring
    linarith
  have h2' : ((c / 2) / (1 + c / 2))⁻¹ = 1 + 2 / c := by field_simp [hc.ne']; ring
  linarith [inv_anti₀ (by positivity : 0 < (c / 2) / (1 + c / 2)) hsub]

private theorem polyaTerm_abs_sum_bound (v : ℝ) :
    Summable (fun m : ℕ => |polyaTerm m v|) ∧
    (∑' m : ℕ, |polyaTerm m v|) ≤
      96 * Real.exp (v / 2) * (1 + 2 / (Real.pi * Real.exp (2 * v))) *
        Real.exp (-(Real.pi * Real.exp (2 * v) / 2)) := by
  set c : ℝ := Real.pi * Real.exp (2 * v)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hgeo : Summable (fun m : ℕ => (Real.exp (-(c / 2))) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hpt : ∀ m : ℕ, |polyaTerm m v| ≤
      (96 * Real.exp (v / 2) * Real.exp (-(c / 2))) * (Real.exp (-(c / 2))) ^ m := fun m => by
    unfold polyaTerm
    set x : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hx_eq : x = c * ((m + 1 : ℕ) : ℝ) ^ 2 := by dsimp only [x, c]; ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hquad : |4 * x ^ 2 - 6 * x| ≤ 4 * x ^ 2 + 6 * x := by rw [abs_le]; constructor <;> nlinarith
    have hx2 : x ^ 2 * Real.exp (-(x / 2)) ≤ 8 := by
      have h := pow_mul_exp_neg_le_fact 2 (by norm_num : (0 : ℝ) < 1 / 2) hx
      rw [show (Nat.factorial 2 : ℝ) / (1 / 2 : ℝ) ^ 2 = 8 by norm_num [Nat.factorial],
        show -(1 / 2 : ℝ) * x = -(x / 2) by ring] at h; exact h
    have hx1 : x * Real.exp (-(x / 2)) ≤ 2 := by
      have h := pow_mul_exp_neg_le_fact 1 (by norm_num : (0 : ℝ) < 1 / 2) hx
      rw [show (Nat.factorial 1 : ℝ) / (1 / 2 : ℝ) ^ 1 = 2 by norm_num [Nat.factorial], pow_one,
        show -(1 / 2 : ℝ) * x = -(x / 2) by ring] at h; exact h
    have hpoly : |4 * x ^ 2 - 6 * x| * Real.exp (-(x / 2)) ≤ 48 := by
      have h1 := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-(x / 2))).le
      linarith [show (4 * x ^ 2 + 6 * x) * Real.exp (-(x / 2)) =
        4 * (x ^ 2 * Real.exp (-(x / 2))) + 6 * (x * Real.exp (-(x / 2))) by ring]
    have hgeo_m : Real.exp (-(x / 2)) ≤ Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ m := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      rw [hx_eq]; nlinarith
    rw [show Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) by rw [← Real.exp_add]; congr 1; ring]
    calc 2 * Real.exp (v / 2) * |4 * x ^ 2 - 6 * x| * (Real.exp (-(x / 2)) * Real.exp (-(x / 2)))
        = 2 * Real.exp (v / 2) * (|4 * x ^ 2 - 6 * x| * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by ring
      _ ≤ 2 * Real.exp (v / 2) * 48 * (Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hgeo_m (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hsm := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (hgeo.mul_left _)
  refine ⟨hsm, ?_⟩
  have hsum_le := (Summable.tsum_le_tsum hpt hsm (hgeo.mul_left _)).trans_eq (by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))])
  calc (∑' m : ℕ, |polyaTerm m v|)
      ≤ 96 * Real.exp (v / 2) * Real.exp (-(c / 2)) * (1 + 2 / c) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_half_le hc) (by positivity))
    _ = 96 * Real.exp (v / 2) * (1 + 2 / c) * Real.exp (-(c / 2)) := by ring

private theorem oddTheta_abs_sum_bound {D : ℕ} (hD2 : 2 ≤ D) (w : ℝ) :
    Summable (fun n : ℕ => 4 * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ)) * Real.exp ((3 / 2 : ℝ) * w)) ∧
    (∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ)) * Real.exp ((3 / 2 : ℝ) * w)) ≤
      4 * Real.exp ((3 / 2 : ℝ) * w) * (1 + 2 / (Real.pi * Real.exp (2 * w) / (D : ℝ))) ^ 2 *
        Real.exp (-(Real.pi * Real.exp (2 * w) / (2 * (D : ℝ)))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  set c : ℝ := Real.pi * Real.exp (2 * w) / (D : ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hgeo : Summable (fun n : ℕ => (Real.exp (-(c / 2))) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hpt : ∀ n : ℕ, 4 * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ)) * Real.exp ((3 / 2 : ℝ) * w) ≤
      (4 * Real.exp ((3 / 2 : ℝ) * w) * (1 + 2 / c) * Real.exp (-(c / 2))) * (Real.exp (-(c / 2))) ^ n := fun n => by
    set x : ℝ := ((n + 1 : ℕ) : ℝ)
    rw [show -Real.pi * x ^ 2 * Real.exp (2 * w) / (D : ℝ) = -c * x ^ 2 by dsimp only [c]; ring,
      show Real.exp (-c * x ^ 2) = Real.exp (-(c / 2) * x ^ 2) * Real.exp (-(c / 2) * x ^ 2) by
        rw [← Real.exp_add]; congr 1; ring]
    have hx_bd : x * Real.exp (-(c / 2) * x ^ 2) ≤ 1 + 2 / c := by
      have hx2 : x ≤ x ^ 2 := by dsimp only [x]; push_cast; nlinarith
      have hf := pow_mul_exp_neg_le_fact 1 (half_pos hc) (sq_nonneg x)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hf
      rw [show 1 / (c / 2) = 2 / c by field_simp [hc.ne']] at hf
      linarith [(mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le).trans hf]
    have hgm : Real.exp (-(c / 2) * x ^ 2) ≤ Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : (n : ℝ) + 1 ≤ x ^ 2 := by dsimp only [x]; push_cast; nlinarith
      nlinarith
    calc 4 * x * (Real.exp (-(c / 2) * x ^ 2) * Real.exp (-(c / 2) * x ^ 2)) * Real.exp ((3 / 2 : ℝ) * w)
        = 4 * Real.exp ((3 / 2 : ℝ) * w) * (x * Real.exp (-(c / 2) * x ^ 2)) * Real.exp (-(c / 2) * x ^ 2) := by ring
      _ ≤ 4 * Real.exp ((3 / 2 : ℝ) * w) * (1 + 2 / c) * (Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx_bd (by positivity)) hgm (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hsm := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hgeo.mul_left _)
  refine ⟨hsm, ?_⟩
  have hsum_le := (Summable.tsum_le_tsum hpt hsm (hgeo.mul_left _)).trans_eq (by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))])
  rw [← show -(c / 2) = -(Real.pi * Real.exp (2 * w) / (2 * (D : ℝ))) by dsimp only [c]; ring]
  calc _ ≤ 4 * Real.exp ((3 / 2 : ℝ) * w) * (1 + 2 / c) * Real.exp (-(c / 2)) * (1 + 2 / c) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_half_le hc) (by positivity))
    _ = 4 * Real.exp ((3 / 2 : ℝ) * w) * (1 + 2 / c) ^ 2 * Real.exp (-(c / 2)) := by ring

private theorem summable_pow_mul_exp_geo_d (d : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (Real.exp (-z₀)) ^ k) := by
  have hg : Summable (fun k : ℕ => (Real.exp (-(z₀ / 2))) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (hg.mul_left (((Nat.factorial d : ℝ) / (z₀ / 2) ^ d) * Real.exp (z₀ / 2)))
  have h1 := pow_mul_exp_neg_le_fact d (half_pos hz₀) (Nat.cast_nonneg (k + 1))
  have hrew : (Real.exp (-z₀)) ^ k = Real.exp (-(z₀ / 2) * ((k + 1 : ℕ) : ℝ)) *
      Real.exp (z₀ / 2) * (Real.exp (-(z₀ / 2))) ^ k := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hrew, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)

/-- **`GRH22c.2a` (Exact Elementary Exponential Convolution Identity, Evenness & Continuity):** -/
theorem dedekindQuadKernel_odd_eq_exp_and_cont {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    (∀ u : ℝ, dedekindQuadKernel D χZ .odd1 u = dedekindQuadExpKernel D χZ u) ∧
    (∀ u : ℝ, dedekindQuadExpKernel D χZ (-u) = dedekindQuadExpKernel D χZ u) ∧
    Continuous (dedekindQuadExpKernel D χZ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hprops := isRealCharLift_props hD2 hlift
  have hqdiv := quadDivisorSum_props hprops.2.1 hprops.2.2.1
  have hphi_ev := polyaKernelPhi_pos_even_and_zero_derivs.1
  have hchi_ev := (charPolyaKernel_odd_bridge_and_even hD2 hprim hodd hinv hroot hlift).2
  have hconv : ∀ u : ℝ, dedekindQuadKernel D χZ .odd1 u = dedekindQuadExpKernel D χZ u := by
    intro u
    let term : ℕ × ℕ → ℝ → ℝ := fun p v =>
      polyaTerm p.1 v * ((χZ (p.2 + 1 : ℕ) : ℝ) * (4 * ((p.2 + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
        Real.exp ((3 / 2 : ℝ) * (u - v))))
    let bound : ℕ × ℕ → ℝ → ℝ := fun p v =>
      |polyaTerm p.1 v| * (4 * ((p.2 + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
        Real.exp ((3 / 2 : ℝ) * (u - v)))
    have hbound_sum : ∀ v : ℝ, Summable (fun p : ℕ × ℕ => bound p v) ∧
        (∑' p : ℕ × ℕ, bound p v) =
          (∑' m : ℕ, |polyaTerm m v|) *
          (∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℝ) *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
            Real.exp ((3 / 2 : ℝ) * (u - v))) := fun v => by
      have hs1 := (polyaTerm_abs_sum_bound v).1
      have hs2 := (oddTheta_abs_sum_bound hD2 (u - v)).1
      exact ⟨hs1.mul_of_nonneg hs2 (fun _ => abs_nonneg _) (fun _ => by positivity),
        (tsum_mul_tsum_of_summable_norm (hs1.congr fun _ => (Real.norm_of_nonneg (abs_nonneg _)).symm)
          (hs2.congr fun _ => (Real.norm_of_nonneg (by positivity)).symm)).symm⟩
    have hbound_int : Integrable (fun v : ℝ => ∑' p : ℕ × ℕ, bound p v) := by
      set c₂ : ℝ := Real.pi * Real.exp (2 * u) / (D : ℝ)
      have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
      set c_u : ℝ := min (Real.pi / 2) (c₂ / 2)
      have hcu_pos : 0 < c_u := by dsimp only [c_u]; positivity
      obtain ⟨M, _, hM_bd⟩ := double_exp_dom_exp hcu_pos 8
      set K_u : ℝ := 384 * Real.exp ((3 / 2 : ℝ) * u) * (1 + 2 / Real.pi) * (1 + 2 / c₂) ^ 2 * M
      have hdom_int : Integrable (fun v : ℝ => K_u * Real.exp (-|v|)) := by
        simpa using (integrable_and_integral_abs_pow_exp_neg 0 zero_lt_one).2.2.1.const_mul K_u
      refine hdom_int.mono' (AEStronglyMeasurable.tsum fun p => (by dsimp only [bound]; unfold polyaTerm; fun_prop : Continuous (bound p)).aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      rw [(hbound_sum v).2, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => by positivity))]
      have h1 := (polyaTerm_abs_sum_bound v).2
      have h2 := (oddTheta_abs_sum_bound hD2 (u - v)).2
      have hmul := mul_le_mul h1 h2 (tsum_nonneg fun _ => by positivity) (by positivity)
      have hb_pow : ∀ {a x : ℝ}, 0 < a → 1 + 2 / (a * Real.exp x) ≤ (1 + 2 / a) * Real.exp |x| := fun {a x} ha => by
        have h1' : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
        have h2' : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [neg_le_abs x])
        have hdiv : 2 / (a * Real.exp x) = (2 / a) * Real.exp (-x) := by
          rw [Real.exp_neg]; field_simp [ha.ne', (Real.exp_pos x).ne']
        rw [hdiv]; nlinarith [show 0 < 2 / a by positivity]
      have hb1 : 1 + 2 / (Real.pi * Real.exp (2 * v)) ≤ (1 + 2 / Real.pi) * Real.exp (2 * |v|) := by
        have h := hb_pow Real.pi_pos (x := 2 * v)
        rwa [abs_mul, abs_of_pos two_pos] at h
      have hb2_sq : (1 + 2 / (Real.pi * Real.exp (2 * (u - v)) / (D : ℝ))) ^ 2 ≤ (1 + 2 / c₂) ^ 2 * Real.exp (4 * |v|) := by
        rw [show Real.pi * Real.exp (2 * (u - v)) / (D : ℝ) = c₂ * Real.exp (-(2 * v)) by
          dsimp only [c₂]; rw [show 2 * (u - v) = 2 * u + -(2 * v) by ring, Real.exp_add]; ring]
        have hb := hb_pow hc₂ (x := -(2 * v))
        rw [abs_neg, abs_mul, abs_of_pos two_pos] at hb
        have hsq := sq_le_sq' (by nlinarith [show 0 ≤ 1 + 2 / (c₂ * Real.exp (-(2 * v))) by positivity]) hb
        rw [mul_pow, ← Real.exp_natCast_mul] at hsq
        simpa [show (2 : ℝ) * (2 * |v|) = 4 * |v| by ring] using hsq
      have hexp_lin : Real.exp (v / 2) * Real.exp ((3 / 2 : ℝ) * (u - v)) ≤ Real.exp ((3 / 2 : ℝ) * u) * Real.exp (2 * |v|) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; linarith [neg_le_abs v, abs_nonneg v]
      have hexp_dec : Real.exp (-(Real.pi * Real.exp (2 * v) / 2)) *
          Real.exp (-(Real.pi * Real.exp (2 * (u - v)) / (2 * (D : ℝ)))) ≤ Real.exp (-c_u * Real.exp (2 * |v|)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rcases le_total 0 v with hv | hv
        · rw [abs_of_nonneg hv]
          nlinarith [min_le_left (Real.pi / 2) (c₂ / 2), Real.exp_pos (2 * v),
            show 0 ≤ Real.pi * Real.exp (2 * (u - v)) / (2 * (D : ℝ)) by positivity]
        · rw [abs_of_nonpos hv, show Real.pi * Real.exp (2 * (u - v)) / (2 * (D : ℝ)) = (c₂ / 2) * Real.exp (2 * -v) by
            dsimp only [c₂]; rw [show 2 * (u - v) = 2 * u + 2 * -v by ring, Real.exp_add]; ring]
          nlinarith [min_le_right (Real.pi / 2) (c₂ / 2), Real.exp_pos (2 * -v),
            show 0 ≤ Real.pi * Real.exp (2 * v) / 2 by positivity]
      have he8 : Real.exp (2 * |v|) * Real.exp (2 * |v|) * Real.exp (4 * |v|) * Real.exp (-c_u * Real.exp (2 * |v|)) =
          Real.exp (8 * |v| - c_u * Real.exp (2 * |v|)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ 384 * (Real.exp (v / 2) * Real.exp ((3 / 2 : ℝ) * (u - v))) *
            ((1 + 2 / (Real.pi * Real.exp (2 * v))) * (1 + 2 / (Real.pi * Real.exp (2 * (u - v)) / (D : ℝ))) ^ 2) *
            (Real.exp (-(Real.pi * Real.exp (2 * v) / 2)) * Real.exp (-(Real.pi * Real.exp (2 * (u - v)) / (2 * (D : ℝ))))) := by
            linarith [hmul]
        _ ≤ 384 * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (2 * |v|)) *
            (((1 + 2 / Real.pi) * Real.exp (2 * |v|)) * ((1 + 2 / c₂) ^ 2 * Real.exp (4 * |v|))) *
            Real.exp (-c_u * Real.exp (2 * |v|)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp_lin (by norm_num))
              (mul_le_mul hb1 hb2_sq (by positivity) (by positivity)) (by positivity) (by positivity))
              hexp_dec (by positivity) (by positivity)
        _ = 384 * Real.exp ((3 / 2 : ℝ) * u) * (1 + 2 / Real.pi) * (1 + 2 / c₂) ^ 2 *
            Real.exp (8 * |v| - c_u * Real.exp (2 * |v|)) := by rw [← he8]; ring
        _ ≤ 384 * Real.exp ((3 / 2 : ℝ) * u) * (1 + 2 / Real.pi) * (1 + 2 / c₂) ^ 2 * (M * Real.exp (-|v|)) :=
            mul_le_mul_of_nonneg_left (hM_bd |v| (abs_nonneg v)) (by positivity)
        _ = K_u * Real.exp (-|v|) := by dsimp only [K_u]; ring
    have hpt_sum : ∀ v : ℝ, HasSum (fun p : ℕ × ℕ => term p v)
        (polyaKernelPhi v * charPolyaKernel D χZ .odd1 (u - v)) := fun v => by
      let f1 : ℕ → ℝ := fun m => polyaTerm m v
      let f2 : ℕ → ℝ := fun n => (χZ (n + 1 : ℕ) : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
        Real.exp ((3 / 2 : ℝ) * (u - v)))
      have hs1_n : Summable (fun m : ℕ => ‖f1 m‖) := (polyaTerm_abs_sum_bound v).1.congr fun _ => (Real.norm_eq_abs _).symm
      have hs2_n : Summable (fun n : ℕ => ‖f2 n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
          dsimp only [f2]
          have hnn : 0 ≤ 4 * ((n + 1 : ℕ) : ℝ) *
              Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
              Real.exp ((3 / 2 : ℝ) * (u - v)) := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_of_le_one_left hnn (hprops.2.2.1 _)) (oddTheta_abs_sum_bound hD2 (u - v)).1
      have hprod_sum : Summable (fun p : ℕ × ℕ => f1 p.1 * f2 p.2) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_mul_le _ _)
          (hs1_n.mul_of_nonneg hs2_n (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)))
      have hval : (∑' m : ℕ, f1 m) * (∑' n : ℕ, f2 n) =
          polyaKernelPhi v * charPolyaKernel D χZ .odd1 (u - v) := by
        dsimp only [f1, f2]; unfold polyaKernelPhi charPolyaKernel realParityTheta
        congr 1
        rw [show (∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
            Real.exp ((3 / 2 : ℝ) * (u - v)))) =
            (4 * Real.exp ((3 / 2 : ℝ) * (u - v))) * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
              Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) by
          rw [← tsum_mul_left]; exact tsum_congr fun n => by ring]
        ring
      rw [← hval, tsum_mul_tsum_of_summable_norm hs1_n hs2_n]
      exact hprod_sum.hasSum
    have hhs := hasSum_integral_of_dominated_convergence (F := term) bound
      (fun p => (by dsimp only [term]; unfold polyaTerm; fun_prop : Continuous (term p)).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun v => by
        dsimp only [term, bound]
        have hnn : 0 ≤ 4 * ((p.2 + 1 : ℕ) : ℝ) *
            Real.exp (-Real.pi * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
            Real.exp ((3 / 2 : ℝ) * (u - v)) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnn (hprops.2.2.1 _)) (abs_nonneg _))
      (Eventually.of_forall fun v => (hbound_sum v).1) hbound_int (Eventually.of_forall hpt_sum)
    have hterm_int : ∀ p : ℕ × ℕ, (1 / 2 : ℝ) * ∫ v : ℝ, term p v =
        (χZ (p.2 + 1 : ℕ) : ℝ) * (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) *
          ((2 * Real.pi * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) ^ 2 -
            2 * (2 * Real.pi * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u)) *
          Real.exp (-(2 * Real.pi * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))) := fun p => by
      have hfac : (∫ v : ℝ, term p v) = (χZ (p.2 + 1 : ℕ) : ℝ) *
          ∫ v : ℝ, polyaTerm p.1 v * (4 * ((p.2 + 1 : ℕ) : ℝ) *
            Real.exp (-Real.pi * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)) *
            Real.exp ((3 / 2 : ℝ) * (u - v))) := by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun v => by dsimp only [term]; ring)
      rw [hfac, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
      have hsing := single_odd_dedekind_conv hD2 (Nat.succ_pos p.1) (Nat.succ_pos p.2) u
      rw [Nat.succ_sub_one] at hsing; exact congrArg ((χZ (p.2 + 1 : ℕ) : ℝ) * ·) hsing
    have hnorm_sum : Summable (fun p : ℕ × ℕ => ‖(1 / 2 : ℝ) * ∫ v : ℝ, term p v‖) := by
      set z₀ : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp u
      have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
      have hs_exp := summable_pow_mul_exp_geo_d 2 hz₀
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        ((hs_exp.mul_of_nonneg hs_exp (fun _ => by positivity) (fun _ => by positivity)).mul_left
          (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) * (z₀ ^ 2 + 2 * z₀) * Real.exp (-z₀)))
      rw [hterm_int p, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.sqrt (D : ℝ) * Real.exp (u / 2)), abs_of_pos (Real.exp_pos _)]
      set m : ℝ := (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)
      have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by nlinarith : 1 ≤ (p.1 + 1) * (p.2 + 1))
      have harg : 2 * Real.pi * m / Real.sqrt (D : ℝ) * Real.exp u = m * z₀ := by dsimp only [z₀]; ring
      rw [harg]
      have hquad : |(m * z₀) ^ 2 - 2 * (m * z₀)| ≤ m ^ 2 * (z₀ ^ 2 + 2 * z₀) := by
        have hm_le : m ≤ m ^ 2 := by nlinarith
        rw [abs_le]; constructor <;> nlinarith
      have hexp_mn : Real.exp (-(m * z₀)) ≤ Real.exp (-z₀) * ((Real.exp (-z₀)) ^ p.1 * (Real.exp (-z₀)) ^ p.2) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hle : (p.1 : ℝ) + (p.2 : ℝ) + 1 ≤ m := by
          dsimp only [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
        nlinarith
      calc |(χZ (p.2 + 1 : ℕ) : ℝ)| * (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) * |(m * z₀) ^ 2 - 2 * (m * z₀)| *
            Real.exp (-(m * z₀)))
          ≤ 1 * (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) * (m ^ 2 * (z₀ ^ 2 + 2 * z₀)) *
            (Real.exp (-z₀) * ((Real.exp (-z₀)) ^ p.1 * (Real.exp (-z₀)) ^ p.2))) :=
            mul_le_mul (hprops.2.2.1 _) (mul_le_mul (mul_le_mul_of_nonneg_left hquad (by positivity))
              hexp_mn (Real.exp_pos _).le (by positivity)) (by positivity) zero_le_one
        _ = 2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) * (z₀ ^ 2 + 2 * z₀) * Real.exp (-z₀) *
            ((((p.1 + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ p.1) * (((p.2 + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ p.2)) := by
            dsimp only [m]; rw [Nat.cast_mul, mul_pow]; ring
    have hgroup := tsum_prod_eq_tsum_divisors_real hnorm_sum
    have hhs_half := hhs.mul_left (1 / 2 : ℝ)
    unfold dedekindQuadKernel; rw [← hhs_half.tsum_eq, hgroup]
    unfold dedekindQuadExpKernel; rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hk_eq : ∀ d ∈ (k + 1).divisors,
        (1 / 2 : ℝ) * ∫ v : ℝ, term (d - 1, (k + 1) / d - 1) v =
          (χZ (((k + 1) / d : ℕ) : ℤ) : ℝ) *
            (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2) *
              ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) ^ 2 -
                2 * (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u)) *
              Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))) := fun d hd => by
      rw [hterm_int (d - 1, (k + 1) / d - 1)]
      have hd1 := Nat.pos_of_mem_divisors hd
      have hq1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)) hd1
      simp only [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hq1, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    rw [Finset.sum_congr rfl hk_eq, ← Finset.sum_mul]
    have hdiv_swap : (∑ d ∈ (k + 1).divisors, (χZ (((k + 1) / d : ℕ) : ℤ) : ℝ)) = quadDivisorSum χZ (k + 1) := by
      unfold quadDivisorSum
      have hdiv_mem : ∀ {d : ℕ}, d ∈ (k + 1).divisors → (k + 1) / d ∈ (k + 1).divisors := fun hd =>
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), (Nat.mem_divisors.mp hd).2⟩
      refine Finset.sum_bij (fun d _ => (k + 1) / d) (fun _ hd => hdiv_mem hd) ?_ ?_ (fun _ _ => rfl)
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
        have h2' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
        have hd_pos : 0 < (k + 1) / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
        exact Nat.eq_of_mul_eq_mul_right hd_pos (by rw [h1', heq, h2'])
      · intro b hb
        exact ⟨(k + 1) / b, hdiv_mem hb, Nat.div_div_self (Nat.dvd_of_mem_divisors hb) (Nat.mem_divisors.mp hb).2⟩
    rw [hdiv_swap]; ring
  have heven : ∀ u : ℝ, dedekindQuadExpKernel D χZ (-u) = dedekindQuadExpKernel D χZ u := fun u => by
    rw [← hconv (-u), ← hconv u]; unfold dedekindQuadKernel; congr 1
    have hneg_i : (∫ v : ℝ, polyaKernelPhi (-v) * charPolyaKernel D χZ .odd1 (-u - -v)) =
        ∫ v : ℝ, polyaKernelPhi v * charPolyaKernel D χZ .odd1 (-u - v) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ => polyaKernelPhi v * charPolyaKernel D χZ .odd1 (-u - v))
    rw [← hneg_i]
    exact integral_congr_ae (Eventually.of_forall fun v => by
      dsimp only; rw [hphi_ev v, show -u - -v = -(u - v) by ring, hchi_ev (u - v)])
  have hcont : Continuous (dedekindQuadExpKernel D χZ) := by
    refine continuous_iff_continuousAt.mpr fun u₀ => ?_
    unfold dedekindQuadExpKernel
    refine ContinuousAt.mul (by fun_prop) ?_
    set z₀ : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp (u₀ - 1)
    set z₁ : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp (u₀ + 1)
    have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
    have hcont_on : ContinuousOn (fun u : ℝ => ∑' k : ℕ, quadDivisorSum χZ (k + 1) *
        ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) ^ 2 -
          2 * (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u)) *
        Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))) (Metric.ball u₀ 1) := by
      refine continuousOn_tsum (u := fun k => ((z₁ ^ 2 + 2 * z₁) * Real.exp (-z₀)) *
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Real.exp (-z₀)) ^ k))
        (fun k => (by fun_prop : Continuous _).continuousOn)
        ((summable_pow_mul_exp_geo_d 3 hz₀).mul_left _) fun k u hu => ?_
      have hlt := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
      set z : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp u
      have hz_lo : z₀ ≤ z := by dsimp only [z₀, z]; gcongr; linarith
      have hz_hi : z ≤ z₁ := by dsimp only [z, z₁]; gcongr; linarith
      have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hz_lo
      have harg : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u = ((k + 1 : ℕ) : ℝ) * z := by
        dsimp only [z]; ring
      rw [harg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hq : |(((k + 1 : ℕ) : ℝ) * z) ^ 2 - 2 * (((k + 1 : ℕ) : ℝ) * z)| ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (z₁ ^ 2 + 2 * z₁) := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hk12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hsq_z : z ^ 2 ≤ z₁ ^ 2 := by nlinarith
        rw [abs_le]; constructor <;> nlinarith
      have he : Real.exp (-(((k + 1 : ℕ) : ℝ) * z)) ≤ Real.exp (-z₀) * (Real.exp (-z₀)) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc |quadDivisorSum χZ (k + 1)| * |(((k + 1 : ℕ) : ℝ) * z) ^ 2 - 2 * (((k + 1 : ℕ) : ℝ) * z)| *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * z))
          ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 * (z₁ ^ 2 + 2 * z₁)) * (Real.exp (-z₀) * (Real.exp (-z₀)) ^ k) :=
            mul_le_mul (mul_le_mul (hqdiv.2 (k + 1)) hq (abs_nonneg _) (by positivity)) he (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    exact hcont_on.continuousAt (Metric.ball_mem_nhds u₀ zero_lt_one)
  exact ⟨hconv, heven, hcont⟩

end

#print axioms quadDivisorSum_props
#print axioms single_odd_dedekind_conv
#print axioms charPolyaKernel_odd_bridge_and_even
#print axioms dedekindQuadKernel_odd_eq_exp_and_cont

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
