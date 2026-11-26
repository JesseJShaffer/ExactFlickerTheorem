module

public import RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims

@[expose] public section

/-!
# `GRH22b` — Pure-Elementary Modified Bessel `K₀(z)` Calculus, Exact ODE, Sharp Ratio Sandwich
  & Exponential Log-Curvature Engine for Self-Dual Complex & Dedekind Autocorrelation Kernels

Zero external Bessel dependencies: builds `besselK0 z = ∫_{t > 0} exp(-z * cosh t) dt` and its
first two derivatives from elementary real analysis:
1. **Strict Positivity & Parametric Differentiation (`z > 0`):**
   `HasDerivAt besselK0 (besselK0Deriv1 z) z`, `HasDerivAt besselK0Deriv1 (besselK0Deriv2 z) z`,
   `0 < besselK0 z`, `besselK0Deriv1 z < 0`, `0 < besselK0Deriv2 z`, and `1 < besselK0Ratio z`.
2. **Exact Bessel ODE & Two-Step IBP Sharp Ratio Sandwich:**
   - Exact ODE: `z * besselK0Deriv2 z + besselK0Deriv1 z = z * besselK0 z` (`∀ z > 0`);
   - Upper bound (`∀ z ≥ 1`): `r(z) ≤ 2 * z / (2 * z - 1)`;
   - Lower bound (`∀ z ≥ 2`): `(2 * z - 2) / (z * (4 * z - 1)) < r(z) - 1`.
3. **1-Line Exponential Scaling Bounds (`∀ a ≥ 1, z > 0`):**
   `besselK0 (a * z) ≤ exp(-(a - 1) * z) * besselK0 z`, plus exact `|K₀'(a z)|` and `K₀''(a z)`
   tail ratio bounds for `a * z ≥ 1`.
4. **Exact Log-Curvature of `M₁(w) = exp(α w) * K₀(2 c exp(2 w))`:**
   - `(log M₁)'(w) = α - 2 z r(z)` and `(log M₁)''(w) = -4 z^2 (r(z)^2 - 1)` identically;
   - For all `z(w) ≥ 20` and `0 ≤ α ≤ 3`:
     `(19 / 5) * z ≤ -(log M₁)''(w) ≤ (21 / 5) * z` and
     `(37 / 20) * z ≤ -(log M₁)'(w) ≤ (103 / 50) * z`,
     placing the seam ratio `-(log M₁)' / (-(log M₁)'') ∈ [0.44, 0.543] ⊂ [1/3, 3/5]`
     with wide perturbation margin for `GRH20`'s `tail_logConcave_expCurvature_kernel_gorz`!
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS & ELEMENTARY `cosh` INTEGRABILITY DOMINATORS
-- ============================================================================

/-- Modified Bessel function `K₀(z) = ∫_{t > 0} exp(-z * cosh t) dt` for `z > 0`. -/
noncomputable def besselK0 (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)

/-- First derivative `K₀'(z) = -∫_{t > 0} cosh t * exp(-z * cosh t) dt`. -/
noncomputable def besselK0Deriv1 (z : ℝ) : ℝ :=
  -∫ t in Set.Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)

/-- Second derivative `K₀''(z) = ∫_{t > 0} cosh^2 t * exp(-z * cosh t) dt`. -/
noncomputable def besselK0Deriv2 (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)

/-- Positive logarithmic-derivative ratio `r(z) = -K₀'(z) / K₀(z) > 1` for `z > 0`. -/
noncomputable def besselK0Ratio (z : ℝ) : ℝ :=
  -besselK0Deriv1 z / besselK0 z

/-- Leading Bessel profile `M(c, α, w) = exp(α w) * K₀(2 c exp(2 w))`. -/
noncomputable def besselMainProfile (c α w : ℝ) : ℝ :=
  Real.exp (α * w) * besselK0 (2 * c * Real.exp (2 * w))

private theorem cosh_ge_half_t {t : ℝ} : t / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  linarith

private theorem cosh_mono_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 ≤ Real.exp b - Real.exp a := by linarith [Real.exp_le_exp.mpr hab]
  have h2 : 0 ≤ 1 - Real.exp (-(a + b)) := by
    have : Real.exp (-(a + b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hprod : (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) =
      (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) := by
    have ha' : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb' : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -ha' + hb'
  have hnn : 0 ≤ (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) := mul_nonneg h1 h2
  linarith

private theorem cosh_pow_mul_exp_le (k : ℕ) {z t : ℝ} (hz : 0 < z) :
    Real.cosh t ^ k * Real.exp (-z * Real.cosh t) ≤
      ((Nat.factorial k : ℝ) / (z / 2) ^ k) * Real.exp (-(z / 4) * t) := by
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hsplit : Real.exp (-z * Real.cosh t) =
      Real.exp (-(z / 2) * Real.cosh t) * Real.exp (-(z / 2) * Real.cosh t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.cosh t ^ k * Real.exp (-(z / 2) * Real.cosh t) ≤
      (Nat.factorial k : ℝ) / (z / 2) ^ k :=
    pow_mul_exp_neg_le_fact k (half_pos hz) hc_pos.le
  have h2 : Real.exp (-(z / 2) * Real.cosh t) ≤ Real.exp (-(z / 4) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [cosh_ge_half_t (t := t)])
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

theorem besselK0_cosh_pow_integrableOn (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ k * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
  have hdom := (integrableOn_and_integral_exp_neg_Ioi (c := z / 4) (by positivity)).1.const_mul
    ((Nat.factorial k : ℝ) / (z / 2) ^ k)
  refine hdom.mono'
    (((Real.continuous_cosh.pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t _ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.cosh_pos t).le _) (Real.exp_pos _).le)]
  exact cosh_pow_mul_exp_le k hz

-- ============================================================================
-- SECTION 2: POSITIVITY & PARAMETRIC DIFFERENTIATION (`K₀, K₀', K₀''`)
-- ============================================================================

/-- **`GRH22b.1` (Strict Positivity, Derivatives & `r(z) > 1` for All `z > 0`):**
    For every `z > 0`:
    1. `0 < besselK0 z`, `besselK0Deriv1 z < 0`, `0 < besselK0Deriv2 z`, `1 < besselK0Ratio z`;
    2. `HasDerivAt besselK0 (besselK0Deriv1 z) z`;
    3. `HasDerivAt besselK0Deriv1 (besselK0Deriv2 z) z`. -/
theorem besselK0_pos_and_derivs {z : ℝ} (hz : 0 < z) :
    0 < besselK0 z ∧
    besselK0Deriv1 z < 0 ∧
    0 < besselK0Deriv2 z ∧
    1 < besselK0Ratio z ∧
    HasDerivAt besselK0 (besselK0Deriv1 z) z ∧
    HasDerivAt besselK0Deriv1 (besselK0Deriv2 z) z := by
  have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
    simpa using besselK0_cosh_pow_integrableOn 0 hz
  have hint1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
    simpa using besselK0_cosh_pow_integrableOn 1 hz
  have hint2 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
    besselK0_cosh_pow_integrableOn 2 hz
  have hsub12 : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1])
  have hcosh_le2 : ∀ t ∈ Set.Icc (1 : ℝ) 2, Real.cosh t ≤ Real.cosh 2 := fun t ht =>
    cosh_mono_of_nonneg (by linarith [ht.1]) ht.2
  have hK0_pos : 0 < besselK0 z := by
    have hc : 0 < Real.exp (-z * Real.cosh 2) := Real.exp_pos _
    have hlow : Real.exp (-z * Real.cosh 2) ≤ ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-z * Real.cosh t) := by
      have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-z * Real.cosh 2)) = Real.exp (-z * Real.cosh 2) := by
        simp; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint0.mono_set hsub12) measurableSet_Icc fun t ht => ?_
      exact Real.exp_le_exp.mpr (by nlinarith [hcosh_le2 t ht])
    have hmono : (∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-z * Real.cosh t)) ≤ besselK0 z :=
      setIntegral_mono_set hint0 ((ae_restrict_mem measurableSet_Ioi).mono fun t _ => (Real.exp_pos _).le)
        (Eventually.of_forall hsub12)
    linarith
  have hdiff_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.exp (-z * Real.cosh t) := by
    have hint_diff : IntegrableOn (fun t : ℝ => (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint1.sub hint0) (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hcosh1_gt : (1 : ℝ) < Real.cosh 1 := by
      rw [Real.cosh_eq]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos 1, Real.exp_pos (-1)]
    have hcosh_ge1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, Real.cosh 1 ≤ Real.cosh t := fun t ht =>
      cosh_mono_of_nonneg (by norm_num) ht.1
    let c0 : ℝ := (Real.cosh 1 - 1) * Real.exp (-z * Real.cosh 2)
    have hc0 : 0 < c0 := mul_pos (by linarith) (Real.exp_pos _)
    have hlow : c0 ≤ ∫ t in Set.Icc (1 : ℝ) 2, (Real.cosh t - 1) * Real.exp (-z * Real.cosh t) := by
      have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, c0) = c0 := by simp; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_diff.mono_set hsub12) measurableSet_Icc fun t ht => ?_
      exact mul_le_mul (by linarith [hcosh_ge1 t ht]) (Real.exp_le_exp.mpr (by nlinarith [hcosh_le2 t ht]))
        (Real.exp_pos _).le (by linarith [Real.one_le_cosh t])
    have hmono : (∫ t in Set.Icc (1 : ℝ) 2, (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) ≤
        ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.exp (-z * Real.cosh t) :=
      setIntegral_mono_set hint_diff
        ((ae_restrict_mem measurableSet_Ioi).mono fun t _ => mul_nonneg (by linarith [Real.one_le_cosh t]) (Real.exp_pos _).le)
        (Eventually.of_forall hsub12)
    linarith
  have hdiff_eq : (∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) =
      (-besselK0Deriv1 z) - besselK0 z := by
    unfold besselK0Deriv1 besselK0
    rw [neg_neg, ← integral_sub hint1 hint0]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hK1_neg : besselK0Deriv1 z < 0 := by linarith
  have hK2_pos : 0 < besselK0Deriv2 z := by
    have hle : besselK0 z ≤ besselK0Deriv2 z :=
      setIntegral_mono_on hint0 hint2 measurableSet_Ioi fun t _ => by
        have hc : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
        nlinarith [Real.exp_pos (-z * Real.cosh t)]
    linarith
  have hr_gt1 : 1 < besselK0Ratio z := by
    unfold besselK0Ratio; rw [one_lt_div hK0_pos]; linarith
  have hball : Metric.ball z (z / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos hz)
  have hD1 : HasDerivAt besselK0 (besselK0Deriv1 z) z := by
    let D : ℝ → ℝ := fun t => ((Nat.factorial 1 : ℝ) / ((z / 2) / 2) ^ 1) * Real.exp (-((z / 2) / 4) * t)
    have hD_int : IntegrableOn D (Set.Ioi 0) :=
      (integrableOn_and_integral_exp_neg_Ioi (c := (z / 2) / 4) (by positivity)).1.const_mul _
    have hraw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun s t => Real.exp (-s * Real.cosh t))
      (F' := fun s t => -Real.cosh t * Real.exp (-s * Real.cosh t))
      (bound := D) hball
      (Eventually.of_forall fun s =>
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).aestronglyMeasurable)
      hint0
      ((Real.continuous_cosh.neg.mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ s hs => by
        have hs_ge : z / 2 ≤ s := by
          have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).1; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos t), abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-s * Real.cosh t) ≤ Real.exp (-(z / 2) * Real.cosh t) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
        exact (mul_le_mul_of_nonneg_left he (Real.cosh_pos t).le).trans
          (by simpa [D] using cosh_pow_mul_exp_le 1 (half_pos hz) (t := t)))
      hD_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ s _ => by
        have hl : HasDerivAt (fun x : ℝ => -x * Real.cosh t) (-Real.cosh t) s := by
          simpa using (hasDerivAt_id s).neg.mul_const (Real.cosh t)
        exact hl.exp.congr_deriv (by ring))).2
    refine hraw.congr_deriv ?_
    unfold besselK0Deriv1
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hD2 : HasDerivAt besselK0Deriv1 (besselK0Deriv2 z) z := by
    let D : ℝ → ℝ := fun t => ((Nat.factorial 2 : ℝ) / ((z / 2) / 2) ^ 2) * Real.exp (-((z / 2) / 4) * t)
    have hD_int : IntegrableOn D (Set.Ioi 0) :=
      (integrableOn_and_integral_exp_neg_Ioi (c := (z / 2) / 4) (by positivity)).1.const_mul _
    have hraw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun s t => Real.cosh t * Real.exp (-s * Real.cosh t))
      (F' := fun s t => -(Real.cosh t ^ 2 * Real.exp (-s * Real.cosh t)))
      (bound := D) hball
      (Eventually.of_forall fun s =>
        (Real.continuous_cosh.mul
          (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable)
      hint1
      (((Real.continuous_cosh.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).neg.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ s hs => by
        have hs_ge : z / 2 ≤ s := by
          have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).1; linarith
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        have he : Real.exp (-s * Real.cosh t) ≤ Real.exp (-(z / 2) * Real.cosh t) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
        exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
          (cosh_pow_mul_exp_le 2 (half_pos hz) (t := t)))
      hD_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ s _ => by
        have hl : HasDerivAt (fun x : ℝ => -x * Real.cosh t) (-Real.cosh t) s := by
          simpa using (hasDerivAt_id s).neg.mul_const (Real.cosh t)
        exact (hl.exp.const_mul (Real.cosh t)).congr_deriv (by ring))).2
    have hneg := hraw.neg
    refine hneg.congr_deriv ?_
    unfold besselK0Deriv2
    rw [integral_neg, neg_neg]
  exact ⟨hK0_pos, hK1_neg, hK2_pos, hr_gt1, hD1, hD2⟩

-- ============================================================================
-- SECTION 3: EXACT BESSEL `K₀` ODE, SHARP RATIO SANDWICH & SCALING BOUNDS
-- ============================================================================

private theorem tendsto_cosh_pow_mul_exp_zero (k : ℕ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℝ => Real.cosh t ^ k * Real.exp (-z * Real.cosh t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by
      have h1 : Tendsto (fun t : ℝ => -(z / 4) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith : -(z / 4) < 0) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((Nat.factorial k : ℝ) / (z / 2) ^ k))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.cosh_pos t).le _) (Real.exp_pos _).le)]
  simpa [neg_mul] using cosh_pow_mul_exp_le k hz (t := t)

/-- **`GRH22b.2` (Exact Bessel `K₀` ODE & Two-Step IBP Sharp Ratio Sandwich):**
    1. Exact ODE (`∀ z > 0`): `z * besselK0Deriv2 z + besselK0Deriv1 z = z * besselK0 z`;
    2. Upper sandwich (`∀ z ≥ 1`): `besselK0Ratio z ≤ 2 * z / (2 * z - 1)`;
    3. Lower sandwich (`∀ z ≥ 2`): `(2 * z - 2) / (z * (4 * z - 1)) < besselK0Ratio z - 1`. -/
theorem besselK0_exact_ode_and_ratio_sandwich :
    (∀ {z : ℝ}, 0 < z → z * besselK0Deriv2 z + besselK0Deriv1 z = z * besselK0 z) ∧
    (∀ {z : ℝ}, 1 ≤ z → besselK0Ratio z ≤ 2 * z / (2 * z - 1)) ∧
    (∀ {z : ℝ}, 2 ≤ z → (2 * z - 2) / (z * (4 * z - 1)) < besselK0Ratio z - 1) := by
  have hibp1 : ∀ {z : ℝ}, 0 < z →
      z * (∫ t in Set.Ioi (0 : ℝ), Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) =
        -besselK0Deriv1 z := fun {z} hz => by
    let F : ℝ → ℝ := fun t => Real.sinh t * Real.exp (-z * Real.cosh t)
    let F' : ℝ → ℝ := fun t => (Real.cosh t - z * Real.sinh t ^ 2) * Real.exp (-z * Real.cosh t)
    have hF_d : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
      have h1 : HasDerivAt (fun s => -z * Real.cosh s) (-z * Real.sinh t) t := by
        simpa using (Real.hasDerivAt_cosh t).const_mul (-z)
      exact ((Real.hasDerivAt_sinh t).mul h1.exp).congr_deriv (by dsimp only [F']; ring)
    have hsinh_sq : ∀ t : ℝ, Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := fun t => by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 0 hz
    have hint1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 1 hz
    have hint2 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      besselK0_cosh_pow_integrableOn 2 hz
    have hint_sh : IntegrableOn (fun t : ℝ => Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint2.sub hint0)
        (fun t _ => by simp only [Pi.sub_apply, hsinh_sq t]; ring) measurableSet_Ioi
    have hint_F' : IntegrableOn F' (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint1.sub (hint_sh.const_mul z))
        (fun t _ => by simp only [Pi.sub_apply, F']; ring) measurableSet_Ioi
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_cosh_pow_mul_exp_zero 1 hz)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
      have hsh_le : |Real.sinh t| ≤ Real.cosh t := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      exact mul_le_mul_of_nonneg_right hsh_le (Real.exp_pos _).le
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun t _ => hF_d t) hint_F' hF_lim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : (∫ t in Set.Ioi (0 : ℝ), F' t) =
        (-besselK0Deriv1 z) - z * (∫ t in Set.Ioi (0 : ℝ), Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) := by
      unfold besselK0Deriv1; rw [neg_neg, ← integral_const_mul, ← integral_sub hint1 (hint_sh.const_mul z)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [F']; ring
    linarith
  have hode : ∀ {z : ℝ}, 0 < z → z * besselK0Deriv2 z + besselK0Deriv1 z = z * besselK0 z := fun {z} hz => by
    have h1 := hibp1 hz
    have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 0 hz
    have hint2 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      besselK0_cosh_pow_integrableOn 2 hz
    have hsh_eq : (∫ t in Set.Ioi (0 : ℝ), Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) =
        besselK0Deriv2 z - besselK0 z := by
      unfold besselK0Deriv2 besselK0
      rw [← integral_sub hint2 hint0]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        have hs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
        rw [hs]; ring
    rw [hsh_eq] at h1; linarith
  have hupper : ∀ {z : ℝ}, 1 ≤ z → besselK0Ratio z ≤ 2 * z / (2 * z - 1) := fun {z} hz1 => by
    have hz : 0 < z := by linarith
    have hK0_pos := (besselK0_pos_and_derivs hz).1
    have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 0 hz
    have hint1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 1 hz
    have hint2 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      besselK0_cosh_pow_integrableOn 2 hz
    have hint_c1 : IntegrableOn (fun t : ℝ => (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint1.sub hint0) (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hint_sh : IntegrableOn (fun t : ℝ => Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint2.sub hint0)
        (fun t _ => by
          simp only [Pi.sub_apply]
          have hs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
          rw [hs]; ring) measurableSet_Ioi
    have hmono : 2 * (∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_c1.const_mul 2) hint_sh measurableSet_Ioi fun t _ => ?_
      have hsq : Real.sinh t ^ 2 = (Real.cosh t - 1) * (Real.cosh t + 1) := by
        linarith [Real.cosh_sq_sub_sinh_sq t]
      have h1 : 2 * (Real.cosh t - 1) ≤ (Real.cosh t - 1) * (Real.cosh t + 1) := by
        nlinarith [Real.one_le_cosh t]
      rw [hsq]
      nlinarith [Real.exp_pos (-z * Real.cosh t)]
    have hc1_eq : (∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) =
        (-besselK0Deriv1 z) - besselK0 z := by
      unfold besselK0Deriv1 besselK0; rw [neg_neg, ← integral_sub hint1 hint0]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    have hkey : 2 * z * ((-besselK0Deriv1 z) - besselK0 z) ≤ -besselK0Deriv1 z := by
      have h2 := mul_le_mul_of_nonneg_left hmono hz.le
      rw [hibp1 hz, hc1_eq] at h2; linarith
    have hK1_eq : -besselK0Deriv1 z = besselK0Ratio z * besselK0 z := by
      unfold besselK0Ratio; exact (div_mul_cancel₀ _ hK0_pos.ne').symm
    rw [hK1_eq] at hkey
    have hlin : (2 * z - 1) * besselK0Ratio z ≤ 2 * z := by nlinarith
    rw [le_div_iff₀ (by linarith : 0 < 2 * z - 1)]; linarith
  have hlower : ∀ {z : ℝ}, 2 ≤ z → (2 * z - 2) / (z * (4 * z - 1)) < besselK0Ratio z - 1 := fun {z} hz2 => by
    have hz : 0 < z := by linarith
    have hK0_pos := (besselK0_pos_and_derivs hz).1
    have hr_gt1 := (besselK0_pos_and_derivs hz).2.2.2.1
    have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 0 hz
    have hint1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 1 hz
    have hint2 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      besselK0_cosh_pow_integrableOn 2 hz
    have hint3 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 3 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      besselK0_cosh_pow_integrableOn 3 hz
    set I1 : ℝ := ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)
    set I2 : ℝ := ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) ^ 2 * Real.exp (-z * Real.cosh t)
    have hint_I1 : IntegrableOn (fun t : ℝ => (Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint1.sub hint0) (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hint_I2 : IntegrableOn (fun t : ℝ => (Real.cosh t - 1) ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint2.sub (hint1.const_mul 2)).add hint0)
        (fun t _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
    have hint_csh : IntegrableOn (fun t : ℝ => (Real.cosh t - 1) * Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (((hint3.sub hint2).sub hint1).add hint0)
        (fun t _ => by
          simp only [Pi.add_apply, Pi.sub_apply]
          have hs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
          rw [hs]; ring) measurableSet_Ioi
    let G : ℝ → ℝ := fun t => (Real.cosh t - 1) * Real.sinh t * Real.exp (-z * Real.cosh t)
    let G' : ℝ → ℝ := fun t =>
      (3 * (Real.cosh t - 1) + 2 * (Real.cosh t - 1) ^ 2 - z * ((Real.cosh t - 1) * Real.sinh t ^ 2)) *
        Real.exp (-z * Real.cosh t)
    have hG_d : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.cosh s - 1) (Real.sinh t) t :=
        (Real.hasDerivAt_cosh t).sub_const 1
      have h2 : HasDerivAt (fun s => -z * Real.cosh s) (-z * Real.sinh t) t := by
        simpa using (Real.hasDerivAt_cosh t).const_mul (-z)
      refine ((h1.mul (Real.hasDerivAt_sinh t)).mul h2.exp).congr_deriv ?_
      dsimp only [G', Pi.mul_apply]
      have hs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      linear_combination (Real.exp (-z * Real.cosh t)) * hs
    have hint_12 : IntegrableOn (fun t : ℝ =>
        3 * ((Real.cosh t - 1) * Real.exp (-z * Real.cosh t)) +
        2 * ((Real.cosh t - 1) ^ 2 * Real.exp (-z * Real.cosh t))) (Set.Ioi 0) :=
      (hint_I1.const_mul 3).add (hint_I2.const_mul 2)
    have hint_G' : IntegrableOn G' (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_12.sub (hint_csh.const_mul z))
        (fun t _ => by simp only [Pi.sub_apply, G']; ring) measurableSet_Ioi
    have hG_lim : Tendsto G atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_cosh_pow_mul_exp_zero 2 hz)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [Real.one_le_cosh t]),
        abs_of_pos (Real.exp_pos _)]
      have hsh_le : |Real.sinh t| ≤ Real.cosh t := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      have hprod : (Real.cosh t - 1) * |Real.sinh t| ≤ Real.cosh t ^ 2 := by
        nlinarith [Real.one_le_cosh t, abs_nonneg (Real.sinh t)]
      exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun t _ => hG_d t) hint_G' hG_lim
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero] at hftc
    have hG_split : (∫ t in Set.Ioi (0 : ℝ), G' t) =
        3 * I1 + 2 * I2 - z * (∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) := by
      dsimp only [I1, I2]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_I1.const_mul 3) (hint_I2.const_mul 2),
        ← integral_sub hint_12 (hint_csh.const_mul z)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [G']; ring
    have hI2_mono : 2 * I2 ≤ ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - 1) * Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t) := by
      dsimp only [I2]; rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_I2.const_mul 2) hint_csh measurableSet_Ioi fun t _ => ?_
      have hsq : Real.sinh t ^ 2 = (Real.cosh t - 1) * (Real.cosh t + 1) := by
        linarith [Real.cosh_sq_sub_sinh_sq t]
      have h1 : 2 * (Real.cosh t - 1) ^ 2 ≤ (Real.cosh t - 1) * ((Real.cosh t - 1) * (Real.cosh t + 1)) := by
        nlinarith [Real.one_le_cosh t, sq_nonneg (Real.cosh t - 1)]
      rw [hsq]; nlinarith [Real.exp_pos (-z * Real.cosh t)]
    have hI2_le : (2 * z - 2) * I2 ≤ 3 * I1 := by nlinarith
    have hsh_decomp : (∫ t in Set.Ioi (0 : ℝ), Real.sinh t ^ 2 * Real.exp (-z * Real.cosh t)) = 2 * I1 + I2 := by
      dsimp only [I1, I2]
      rw [← integral_const_mul, ← integral_add (hint_I1.const_mul 2) hint_I2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        have hs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
        rw [hs]; ring
    have hI1_eq : I1 = (besselK0Ratio z - 1) * besselK0 z := by
      dsimp only [I1]; unfold besselK0Ratio
      rw [sub_mul, div_mul_cancel₀ _ hK0_pos.ne', one_mul]
      unfold besselK0Deriv1 besselK0; rw [neg_neg, ← integral_sub hint1 hint0]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    have hK1_eq : -besselK0Deriv1 z = besselK0Ratio z * besselK0 z := by
      unfold besselK0Ratio; exact (div_mul_cancel₀ _ hK0_pos.ne').symm
    have hmain := hibp1 hz
    rw [hsh_decomp, hK1_eq] at hmain
    have hcomb : (2 * z - 2) * (besselK0Ratio z * besselK0 z) ≤ z * (4 * z - 1) * I1 := by nlinarith
    rw [hI1_eq] at hcomb
    have hstrict : (2 * z - 2) < z * (4 * z - 1) * (besselK0Ratio z - 1) := by
      have h1 : (2 * z - 2) * besselK0Ratio z ≤ z * (4 * z - 1) * (besselK0Ratio z - 1) := by nlinarith
      nlinarith
    rw [div_lt_iff₀ (by nlinarith : 0 < z * (4 * z - 1))]; linarith
  exact ⟨hode, hupper, hlower⟩

/-- **`GRH22b.3` (1-Line Exponential Scaling Bounds for `K₀(a z), K₀'(a z), K₀''(a z)`):**
    For every `z > 0` and scaling factor `a ≥ 1`:
    1. `besselK0 (a * z) ≤ exp(-(a - 1) * z) * besselK0 z`;
    2. If `1 ≤ a * z`: `|besselK0Deriv1 (a * z)| ≤ 2 * exp(-(a - 1) * z) * besselK0 z` and
       `besselK0Deriv2 (a * z) ≤ 3 * exp(-(a - 1) * z) * besselK0 z`. -/
theorem besselK0_scale_ratio_bounds {a z : ℝ} (ha : 1 ≤ a) (hz : 0 < z) :
    besselK0 (a * z) ≤ Real.exp (-(a - 1) * z) * besselK0 z ∧
    (1 ≤ a * z →
      |besselK0Deriv1 (a * z)| ≤ 2 * Real.exp (-(a - 1) * z) * besselK0 z ∧
      besselK0Deriv2 (a * z) ≤ 3 * Real.exp (-(a - 1) * z) * besselK0 z) := by
  have haz : 0 < a * z := by nlinarith
  have hK0_le : besselK0 (a * z) ≤ Real.exp (-(a - 1) * z) * besselK0 z := by
    have hint_az : IntegrableOn (fun t : ℝ => Real.exp (-(a * z) * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 0 haz
    have hint_z : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t)) (Set.Ioi 0) := by
      simpa using besselK0_cosh_pow_integrableOn 0 hz
    unfold besselK0
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_az (hint_z.const_mul _) measurableSet_Ioi fun t _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc1 : 0 ≤ Real.cosh t - 1 := by linarith [Real.one_le_cosh t]
    have h3 : 0 ≤ (a - 1) * z * (Real.cosh t - 1) := by positivity
    linarith
  refine ⟨hK0_le, fun haz1 => ?_⟩
  have hK0a_pos := (besselK0_pos_and_derivs haz).1
  have hK1a_neg := (besselK0_pos_and_derivs haz).2.1
  have hr_le : besselK0Ratio (a * z) ≤ 2 := by
    have h1 := besselK0_exact_ode_and_ratio_sandwich.2.1 haz1
    have h2 : 2 * (a * z) / (2 * (a * z) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hK1_le : |besselK0Deriv1 (a * z)| ≤ 2 * Real.exp (-(a - 1) * z) * besselK0 z := by
    rw [abs_of_neg hK1a_neg]
    have hreq : -besselK0Deriv1 (a * z) = besselK0Ratio (a * z) * besselK0 (a * z) := by
      unfold besselK0Ratio; exact (div_mul_cancel₀ _ hK0a_pos.ne').symm
    rw [hreq]
    nlinarith [Real.exp_pos (-(a - 1) * z), (besselK0_pos_and_derivs hz).1]
  have hK2_le : besselK0Deriv2 (a * z) ≤ 3 * Real.exp (-(a - 1) * z) * besselK0 z := by
    have hode := besselK0_exact_ode_and_ratio_sandwich.1 haz
    have h1 : a * z * besselK0Deriv2 (a * z) = a * z * besselK0 (a * z) + (-besselK0Deriv1 (a * z)) := by linarith
    have h2 : -besselK0Deriv1 (a * z) ≤ 2 * (a * z) * besselK0 (a * z) := by
      have habs : -besselK0Deriv1 (a * z) = |besselK0Deriv1 (a * z)| := (abs_of_neg hK1a_neg).symm
      have hreq : -besselK0Deriv1 (a * z) = besselK0Ratio (a * z) * besselK0 (a * z) := by
        unfold besselK0Ratio; exact (div_mul_cancel₀ _ hK0a_pos.ne').symm
      rw [hreq]; nlinarith
    have h3 : besselK0Deriv2 (a * z) ≤ 3 * besselK0 (a * z) := by nlinarith
    nlinarith [Real.exp_pos (-(a - 1) * z), (besselK0_pos_and_derivs hz).1]
  exact ⟨hK1_le, hK2_le⟩

-- ============================================================================
-- SECTION 4: EXACT LOG-CURVATURE & SEAM BOUNDS FOR `M(w) = e^{α w} K₀(2 c e^{2w})`
-- ============================================================================

/-- **`GRH22b.4` (Exact Log-Derivatives & `GRH20`-Ready Exponential Curvature Bounds):**
    For `c > 0`, `α ∈ ℝ`, let `M(w) = besselMainProfile c α w` and `z(w) = 2 c exp(2 w)`.
    1. `0 < M(w)` for all `w : ℝ`, with exact log-derivatives:
       - `HasDerivAt (fun t => Real.log (M t)) (α - 2 * z(w) * r(z(w))) w`,
       - `HasDerivAt (fun t => α - 2 * z(t) * r(z(t))) (-4 * z(w)^2 * (r(z(w))^2 - 1)) w`;
    2. For every `w` with `20 ≤ z(w)` and every `α ∈ [0, 3]`:
       - `(19 / 5) * z(w) ≤ 4 * z(w)^2 * (r(z(w))^2 - 1) ≤ (21 / 5) * z(w)`,
       - `(37 / 20) * z(w) ≤ 2 * z(w) * r(z(w)) - α ≤ (103 / 50) * z(w)`. -/
theorem besselMainProfile_log_derivs_and_bounds {c α : ℝ} (hc : 0 < c) :
    let z : ℝ → ℝ := fun w => 2 * c * Real.exp (2 * w)
    (∀ w : ℝ, 0 < besselMainProfile c α w) ∧
    (∀ w : ℝ, HasDerivAt (fun t => Real.log (besselMainProfile c α t))
      (α - 2 * z w * besselK0Ratio (z w)) w) ∧
    (∀ w : ℝ, HasDerivAt (fun t => α - 2 * z t * besselK0Ratio (z t))
      (-4 * z w ^ 2 * (besselK0Ratio (z w) ^ 2 - 1)) w) ∧
    (0 ≤ α → α ≤ 3 → ∀ w : ℝ, 20 ≤ z w →
      (19 / 5 : ℝ) * z w ≤ 4 * z w ^ 2 * (besselK0Ratio (z w) ^ 2 - 1) ∧
      4 * z w ^ 2 * (besselK0Ratio (z w) ^ 2 - 1) ≤ (21 / 5 : ℝ) * z w ∧
      (37 / 20 : ℝ) * z w ≤ 2 * z w * besselK0Ratio (z w) - α ∧
      2 * z w * besselK0Ratio (z w) - α ≤ (103 / 50 : ℝ) * z w) := by
  intro z
  have hz_pos : ∀ w : ℝ, 0 < z w := fun w => by dsimp only [z]; positivity
  have hz_d : ∀ w : ℝ, HasDerivAt z (2 * z w) w := fun w => by
    dsimp only [z]
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 w := by simpa using (hasDerivAt_id w).const_mul 2
    exact (h1.exp.const_mul (2 * c)).congr_deriv (by ring)
  have hpos : ∀ w : ℝ, 0 < besselMainProfile c α w := fun w =>
    mul_pos (Real.exp_pos _) (besselK0_pos_and_derivs (hz_pos w)).1
  have hd1 : ∀ w : ℝ, HasDerivAt (fun t => Real.log (besselMainProfile c α t))
      (α - 2 * z w * besselK0Ratio (z w)) w := fun w => by
    have hK := besselK0_pos_and_derivs (hz_pos w)
    have hK_comp : HasDerivAt (fun t => besselK0 (z t)) (besselK0Deriv1 (z w) * (2 * z w)) w :=
      hK.2.2.2.2.1.comp w (hz_d w)
    have hexp_d : HasDerivAt (fun t => Real.exp (α * t)) (α * Real.exp (α * w)) w := by
      have h1 : HasDerivAt (fun t => α * t) α w := by simpa using (hasDerivAt_id w).const_mul α
      exact h1.exp.congr_deriv (by ring)
    have hM_d : HasDerivAt (besselMainProfile c α)
        (α * Real.exp (α * w) * besselK0 (z w) + Real.exp (α * w) * (besselK0Deriv1 (z w) * (2 * z w))) w :=
      hexp_d.mul hK_comp
    refine (hM_d.log (hpos w).ne').congr_deriv ?_
    unfold besselMainProfile besselK0Ratio
    change (α * Real.exp (α * w) * besselK0 (z w) + Real.exp (α * w) * (besselK0Deriv1 (z w) * (2 * z w))) /
      (Real.exp (α * w) * besselK0 (z w)) = α - 2 * z w * (-besselK0Deriv1 (z w) / besselK0 (z w))
    have he_ne : Real.exp (α * w) ≠ 0 := (Real.exp_pos _).ne'
    have hK_ne : besselK0 (z w) ≠ 0 := hK.1.ne'
    field_simp [he_ne, hK_ne]; ring
  have hd2 : ∀ w : ℝ, HasDerivAt (fun t => α - 2 * z t * besselK0Ratio (z t))
      (-4 * z w ^ 2 * (besselK0Ratio (z w) ^ 2 - 1)) w := fun w => by
    have hK := besselK0_pos_and_derivs (hz_pos w)
    have hode := besselK0_exact_ode_and_ratio_sandwich.1 (hz_pos w)
    have hK_ne : besselK0 (z w) ≠ 0 := hK.1.ne'
    have hnum_d : HasDerivAt (fun s => s * besselK0Deriv1 s)
        (besselK0Deriv1 (z w) + z w * besselK0Deriv2 (z w)) (z w) := by
      have h := (hasDerivAt_id (z w)).mul hK.2.2.2.2.2
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hq_d : HasDerivAt (fun s => s * besselK0Deriv1 s / besselK0 s)
        (z w * (1 - besselK0Ratio (z w) ^ 2)) (z w) := by
      refine (hnum_d.div hK.2.2.2.2.1 hK_ne).congr_deriv ?_
      unfold besselK0Ratio
      have hode' : besselK0Deriv1 (z w) + z w * besselK0Deriv2 (z w) = z w * besselK0 (z w) := by linarith
      rw [hode']; field_simp [hK_ne]
    have hcomp := (hq_d.comp w (hz_d w)).const_mul 2
    have hfun : (fun t => α - 2 * z t * besselK0Ratio (z t)) =
        fun t => α + 2 * (z t * besselK0Deriv1 (z t) / besselK0 (z t)) := by
      funext t; unfold besselK0Ratio; ring
    rw [hfun]
    exact (hcomp.const_add α).congr_deriv (by ring)
  refine ⟨hpos, hd1, hd2, fun hα0 hα3 w hzw => ?_⟩
  set x := z w
  have hx20 : 20 ≤ x := hzw
  have hr_gt1 : 1 < besselK0Ratio x := (besselK0_pos_and_derivs (by linarith)).2.2.2.1
  have hr_up : besselK0Ratio x ≤ 2 * x / (2 * x - 1) :=
    besselK0_exact_ode_and_ratio_sandwich.2.1 (by linarith)
  have hr_lo : (2 * x - 2) / (x * (4 * x - 1)) < besselK0Ratio x - 1 :=
    besselK0_exact_ode_and_ratio_sandwich.2.2 (by linarith)
  have hcurv_lo : (19 / 5 : ℝ) * x ≤ 4 * x ^ 2 * (besselK0Ratio x ^ 2 - 1) := by
    have h1 : 8 * x ^ 2 * (besselK0Ratio x - 1) ≤ 4 * x ^ 2 * (besselK0Ratio x ^ 2 - 1) := by
      have hfac : besselK0Ratio x ^ 2 - 1 = (besselK0Ratio x - 1) * (besselK0Ratio x + 1) := by ring
      have hnn : 0 ≤ 4 * x ^ 2 * (besselK0Ratio x - 1) := by
        have hx2 : 0 ≤ 4 * x ^ 2 := by positivity
        nlinarith
      rw [hfac]; nlinarith
    have h2 : 2 * x - 2 < (besselK0Ratio x - 1) * (x * (4 * x - 1)) :=
      (div_lt_iff₀ (by nlinarith : 0 < x * (4 * x - 1))).mp hr_lo
    have h3 : (19 / 5 : ℝ) * x * (4 * x - 1) ≤ 8 * x * (2 * x - 2) := by nlinarith
    have h4 : (19 / 5 : ℝ) * x * (4 * x - 1) ≤ 8 * x ^ 2 * (4 * x - 1) * (besselK0Ratio x - 1) := by
      nlinarith
    have h5 : (19 / 5 : ℝ) * x ≤ 8 * x ^ 2 * (besselK0Ratio x - 1) := by nlinarith
    linarith
  have hcurv_hi : 4 * x ^ 2 * (besselK0Ratio x ^ 2 - 1) ≤ (21 / 5 : ℝ) * x := by
    have h1 : besselK0Ratio x * (2 * x - 1) ≤ 2 * x := (le_div_iff₀ (by linarith)).mp hr_up
    have hprod_nn : 0 ≤ besselK0Ratio x * (2 * x - 1) := by nlinarith
    have hsq : (besselK0Ratio x * (2 * x - 1)) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
    have h2 : (2 * x - 1) ^ 2 * (besselK0Ratio x ^ 2 - 1) ≤ 4 * x - 1 := by nlinarith
    have h3 : 4 * x ^ 2 * (4 * x - 1) ≤ (21 / 5 : ℝ) * x * (2 * x - 1) ^ 2 := by nlinarith
    nlinarith
  have hd1_lo : (37 / 20 : ℝ) * x ≤ 2 * x * besselK0Ratio x - α := by nlinarith
  have hd1_hi : 2 * x * besselK0Ratio x - α ≤ (103 / 50 : ℝ) * x := by
    have h1 : besselK0Ratio x * (2 * x - 1) ≤ 2 * x := (le_div_iff₀ (by linarith)).mp hr_up
    have h2 : besselK0Ratio x ≤ 103 / 100 := by nlinarith
    nlinarith
  exact ⟨hcurv_lo, hcurv_hi, hd1_lo, hd1_hi⟩

end

#print axioms besselK0_cosh_pow_integrableOn
#print axioms besselK0_pos_and_derivs
#print axioms besselK0_exact_ode_and_ratio_sandwich
#print axioms besselK0_scale_ratio_bounds
#print axioms besselMainProfile_log_derivs_and_bounds

end ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
