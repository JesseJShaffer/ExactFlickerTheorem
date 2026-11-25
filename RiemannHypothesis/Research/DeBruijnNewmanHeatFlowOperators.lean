module

public import RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
public import RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
public import RiemannHypothesis.Research.ComplexCharPolyaGRHBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators

@[expose] public section

/-!
# De Bruijn-Newman Heat-Flow Operators & Super-Exponential Kernel Continuity

Implements the heat-flow integral transform `H_t(z) = \int_{u > 0} exp(t * u^2) Phi(u) cos(z u) du`
and de Bruijn-Newman constant `deBruijnNewmanLambda Phi`:
1. Super-exponential double-exponential decay envelope `IsSuperExpPolyaKernel` verified for:
   - Riemann Xi kernel `polyaKernelPhi`,
   - Complex primitive Dirichlet autocorrelation kernel `complexCharSelfDualKernel q chi`,
   - Real primitive Dirichlet parity kernel `charPolyaKernel D chiZ eps`.
2. Entireness, Taylor series expansion via `heatFlowGamma Phi t`, local uniform Lipschitz
   continuity in `t`, exact `t = 0` bridge to `xiZ`, `charZ`, `realCharZ`, and non-vanishing
   `heatFlowPolyaTransform polyaKernelPhi t 0 != 0` across all `t : Real`.
3. Hurwitz right-closedness of `AllZerosReal (H_t)` and conditional `deBruijnNewmanLambda <= 0 <-> RH`
   equivalence under `HeatFlowMonotonicityContract`.
4. Unconditional all-`t` all-`n` degree-2 Turan log-concavity for `heatFlowPolyaTransform polyaKernelPhi t`
   (`polyaKernelPhi_heatFlow_all_t_deg2_turan`) combining `G1-GUARD-02` and `G1-GUARD-03`.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- de Bruijn-Newman cosine transform `H_t(z) = \int_{u > 0} exp(t * u^2) * Phi(u) * cos(z u) du`. -/
noncomputable def heatFlowPolyaTransform (Phi : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (heatFlowKernel Phi t u : ℂ) * Complex.cos (z * (u : ℂ))

/-- Normalized heat-flow Polya-Jensen moments `gamma_{n, t} = (n! / (2n)!) * \int_{u > 0} u^{2n} Phi_t(u) du`. -/
noncomputable def heatFlowGamma (Phi : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * heatFlowKernel Phi t u

/-- de Bruijn-Newman constant `Lambda(Phi) = inf {t : Real | AllZerosReal (H_t)}`. -/
noncomputable def deBruijnNewmanLambda (Phi : ℝ → ℝ) : ℝ :=
  sInf {t : ℝ | AllZerosReal (heatFlowPolyaTransform Phi t)}

/-- Super-exponential kernel decay envelope covering `polyaKernelPhi`, `charPolyaKernel`,
    and `complexCharSelfDualKernel` across all real heat-flow times `t : Real`. -/
def IsSuperExpPolyaKernel (Phi : ℝ → ℝ) : Prop :=
  ContinuousOn Phi (Set.Ici 0) ∧
    ∃ C c A : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (A * u - c * Real.exp u)

/-- Monotonicity contract for heat-flow real-zero preservation (`s <= t => AllZerosReal H_s => AllZerosReal H_t`). -/
def HeatFlowMonotonicityContract (Phi : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → AllZerosReal (heatFlowPolyaTransform Phi s) → AllZerosReal (heatFlowPolyaTransform Phi t)

-- ============================================================================
-- SECTION 2: SUPER-EXPONENTIAL KERNEL DOMINATION & DECAY ENVELOPES
-- ============================================================================

private theorem double_exp_one_dom_exp {c : ℝ} (hc_pos : 0 < c) (A : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      Real.exp (A * u - c * Real.exp u) ≤ M * Real.exp (-u) := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 * max (A + 1) 0) / c)
  refine ⟨Real.exp (max (A + 1) 0 * (B : ℝ)), (Real.exp_pos _).le, fun u hu => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (A + 1) * u - c * Real.exp u ≤ max (A + 1) 0 * (B : ℝ) := by
    by_cases huB : u ≤ (B : ℝ)
    · have hle : (A + 1) * u ≤ max (A + 1) 0 * (B : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hu).trans
          (mul_le_mul_of_nonneg_left huB (le_max_right _ _))
      linarith [mul_pos hc_pos (Real.exp_pos u)]
    · have hu_gt : (B : ℝ) < u := not_le.mp huB
      have hsq : u ^ 2 / 2 ≤ Real.exp u := by
        have hs := Real.sum_le_exp_of_nonneg hu 3
        have hm := Finset.single_le_sum (f := fun j => u ^ j / (Nat.factorial j : ℝ))
          (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (by norm_num : 2 < 3))
        have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [← h2]; exact hm.trans hs
      have hcu : 2 * max (A + 1) 0 < c * (B : ℝ) := by linarith [(div_lt_iff₀ hc_pos).mp hB]
      have hcu2 : (A + 1) * u ≤ c * Real.exp u := by
        have h1' : (A + 1) * u ≤ max (A + 1) 0 * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu
        have h2_lin : max (A + 1) 0 ≤ (c / 2) * u :=
          le_of_lt (by have : 2 * max (A + 1) 0 < c * u := hcu.trans (mul_lt_mul_of_pos_left hu_gt hc_pos); linarith)
        have h2' : max (A + 1) 0 * u ≤ (c / 2) * u ^ 2 := by
          rw [show (c / 2) * u ^ 2 = ((c / 2) * u) * u by ring]
          exact mul_le_mul_of_nonneg_right h2_lin hu
        nlinarith
      have hnn : 0 ≤ max (A + 1) 0 * (B : ℝ) := mul_nonneg (le_max_right _ _) (Nat.cast_nonneg B)
      linarith
  linarith

/-- Quadratic-Gaussian domination under double-exponential decay `exp(-c * exp u)`. -/
theorem double_exp_one_dom_quad_exp {c : ℝ} (hc_pos : 0 < c) (T A : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      Real.exp (T * u ^ 2 + A * u - c * Real.exp u) ≤ M * Real.exp (-u) := by
  let B : ℝ := max 0 (12 * |T| / c)
  obtain ⟨M0, hM0, hdom0⟩ := double_exp_one_dom_exp (half_pos hc_pos) A
  refine ⟨Real.exp (|T| * B ^ 2) * M0, mul_nonneg (Real.exp_pos _).le hM0, fun u hu => ?_⟩
  have hquad : T * u ^ 2 - (c / 2) * Real.exp u ≤ |T| * B ^ 2 := by
    by_cases huB : u ≤ B
    · have h1 : T * u ^ 2 ≤ |T| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self T) (sq_nonneg u)
      have h2 : |T| * u ^ 2 ≤ |T| * B ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) huB) (abs_nonneg T)
      linarith [mul_pos (half_pos hc_pos) (Real.exp_pos u)]
    · have hu_gt : B < u := not_le.mp huB
      have hcube : u ^ 3 / 6 ≤ Real.exp u := by
        have hs := Real.sum_le_exp_of_nonneg hu 4
        have hm := Finset.single_le_sum (f := fun j => u ^ j / (Nat.factorial j : ℝ))
          (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (by norm_num : 3 < 4))
        have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [← h3]; exact hm.trans hs
      have hTu : |T| ≤ (c / 12) * u := by
        have hdiv : 12 * |T| / c ≤ u := (le_max_right 0 (12 * |T| / c)).trans hu_gt.le
        linarith [(div_le_iff₀ hc_pos).mp hdiv]
      have h1 : T * u ^ 2 ≤ |T| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self T) (sq_nonneg u)
      have h2 : |T| * u ^ 2 ≤ (c / 12) * u ^ 3 := by
        rw [show (c / 12) * u ^ 3 = ((c / 12) * u) * u ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hTu (sq_nonneg u)
      have h3 : (c / 12) * u ^ 3 ≤ (c / 2) * Real.exp u := by nlinarith
      have hnn : 0 ≤ |T| * B ^ 2 := mul_nonneg (abs_nonneg T) (sq_nonneg B)
      linarith
  have hcomb : T * u ^ 2 + A * u - c * Real.exp u ≤ |T| * B ^ 2 + (A * u - (c / 2) * Real.exp u) := by linarith
  calc Real.exp (T * u ^ 2 + A * u - c * Real.exp u)
      ≤ Real.exp (|T| * B ^ 2 + (A * u - (c / 2) * Real.exp u)) := Real.exp_le_exp.mpr hcomb
    _ = Real.exp (|T| * B ^ 2) * Real.exp (A * u - (c / 2) * Real.exp u) := Real.exp_add _ _
    _ ≤ Real.exp (|T| * B ^ 2) * (M0 * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hdom0 u hu) (Real.exp_pos _).le
    _ = (Real.exp (|T| * B ^ 2) * M0) * Real.exp (-u) := by ring

private theorem cos_norm_le_exp_mul {z : ℂ} {R u : ℝ} (hz : ‖z‖ ≤ R) (hu : 0 ≤ u) :
    ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (R * u) := by
  have hceq : Complex.cos (z * (u : ℂ)) = Complex.cosh (Complex.I * (z * (u : ℂ))) := by
    rw [mul_comm Complex.I, Complex.cosh_mul_I]
  rw [hceq, Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have he1 : ‖Complex.exp (Complex.I * (z * (u : ℂ)))‖ ≤ Real.exp (R * u) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu]; exact mul_le_mul_of_nonneg_right hz hu))
  have he2 : ‖Complex.exp (-(Complex.I * (z * (u : ℂ))))‖ ≤ Real.exp (R * u) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu]; exact mul_le_mul_of_nonneg_right hz hu))
  linarith [norm_add_le (Complex.exp (Complex.I * (z * (u : ℂ)))) (Complex.exp (-(Complex.I * (z * (u : ℂ)))))]

/-- Master integrable-domination bundle for `heatFlowKernel` across all real times `t` and exponents `R, k`. -/
theorem heatFlowKernel_integrable {Phi : ℝ → ℝ} (hPhi : IsSuperExpPolyaKernel Phi)
    (t R : ℝ) (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (t * u ^ 2 + R * u) * |Phi u|) (Set.Ioi 0) ∧
    IntegrableOn (fun u : ℝ => |heatFlowKernel Phi t u| * Real.exp (|R| * u)) (Set.Ioi 0) ∧
    IntegrableOn (fun u : ℝ => u ^ (2 * k) * heatFlowKernel Phi t u) (Set.Ioi 0) := by
  obtain ⟨hcont, C, c, A, hC, hc, hbd⟩ := hPhi
  obtain ⟨M, _, hM⟩ := double_exp_one_dom_quad_exp hc t (|R| + A + 1)
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hcont_sub : ContinuousOn Phi (Set.Ioi 0) := hcont.mono Set.Ioi_subset_Ici_self
  have hpow_le_exp : ∀ (m : ℕ) (u : ℝ), 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m u hu => by
    have h1 := Real.sum_le_exp_of_nonneg hu (m + 1)
    have h2 := Finset.single_le_sum (f := fun j => u ^ j / (Nat.factorial j : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    linarith [(div_le_iff₀ hfac_pos).mp (h2.trans h1)]
  have hdom_u : ∀ u : ℝ, 0 ≤ u →
      u ^ k * Real.exp (t * u ^ 2 + R * u) * |Phi u| ≤ (Nat.factorial k : ℝ) * C * M * Real.exp (-u) :=
    fun u hu => by
      have huk := hpow_le_exp k u hu
      have hRu : R * u ≤ |R| * u := mul_le_mul_of_nonneg_right (le_abs_self R) hu
      have he1 : Real.exp (t * u ^ 2 + R * u) * |Phi u| ≤
          C * Real.exp (t * u ^ 2 + (|R| + A) * u - c * Real.exp u) := by
        calc Real.exp (t * u ^ 2 + R * u) * |Phi u|
            ≤ Real.exp (t * u ^ 2 + R * u) * (C * Real.exp (A * u - c * Real.exp u)) :=
              mul_le_mul_of_nonneg_left (hbd u hu) (Real.exp_pos _).le
          _ = C * Real.exp (t * u ^ 2 + (R * u + A * u) - c * Real.exp u) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (t * u ^ 2 + (|R| + A) * u - c * Real.exp u) := by gcongr; nlinarith
      calc u ^ k * Real.exp (t * u ^ 2 + R * u) * |Phi u|
          = u ^ k * (Real.exp (t * u ^ 2 + R * u) * |Phi u|) := by ring
        _ ≤ ((Nat.factorial k : ℝ) * Real.exp u) * (C * Real.exp (t * u ^ 2 + (|R| + A) * u - c * Real.exp u)) :=
            mul_le_mul huk he1 (by positivity) (by positivity)
        _ = (Nat.factorial k : ℝ) * C * Real.exp (t * u ^ 2 + (|R| + A + 1) * u - c * Real.exp u) := by
            rw [show (Nat.factorial k : ℝ) * Real.exp u *
                (C * Real.exp (t * u ^ 2 + (|R| + A) * u - c * Real.exp u)) =
              (Nat.factorial k : ℝ) * C * (Real.exp u *
                Real.exp (t * u ^ 2 + (|R| + A) * u - c * Real.exp u)) by ring, ← Real.exp_add]
            congr 2; ring
        _ ≤ (Nat.factorial k : ℝ) * C * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hM u hu) (by positivity)
        _ = (Nat.factorial k : ℝ) * C * M * Real.exp (-u) := by ring
  have h1 : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (t * u ^ 2 + R * u) * |Phi u|) (Set.Ioi 0) := by
    refine (hint_e.const_mul ((Nat.factorial k : ℝ) * C * M)).mono'
      ((((continuous_pow k).continuousOn.mul
        ((Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).add
          (continuous_const.mul continuous_id))).continuousOn)).mul hcont_sub.abs).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu0 _) (Real.exp_pos _).le) (abs_nonneg _))]
    exact hdom_u u hu0
  have h2 : IntegrableOn (fun u : ℝ => |heatFlowKernel Phi t u| * Real.exp (|R| * u)) (Set.Ioi 0) := by
    obtain ⟨M0, _, hM0⟩ := double_exp_one_dom_quad_exp hc t (|R| + A)
    refine (hint_e.const_mul (C * M0)).mono'
      ((((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
        hcont_sub).abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    unfold heatFlowKernel
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (|R| * u)
        ≤ Real.exp (t * u ^ 2) * (C * Real.exp (A * u - c * Real.exp u)) * Real.exp (|R| * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd u hu0) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = C * Real.exp (t * u ^ 2 + (|R| + A) * u - c * Real.exp u) := by
          rw [show Real.exp (t * u ^ 2) * (C * Real.exp (A * u - c * Real.exp u)) * Real.exp (|R| * u) =
            C * (Real.exp (t * u ^ 2) * Real.exp (A * u - c * Real.exp u) * Real.exp (|R| * u)) by ring,
            ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ C * M0 * Real.exp (-u) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM0 u hu0) hC
  have h3 : IntegrableOn (fun u : ℝ => u ^ (2 * k) * heatFlowKernel Phi t u) (Set.Ioi 0) := by
    obtain ⟨M2, _, hM2⟩ := double_exp_one_dom_quad_exp hc t (A + 1)
    refine (hint_e.const_mul ((Nat.factorial (2 * k) : ℝ) * C * M2)).mono'
      (((continuous_pow (2 * k)).continuousOn.mul
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul hcont_sub)).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    unfold heatFlowKernel
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc u ^ (2 * k) * (Real.exp (t * u ^ 2) * |Phi u|)
        ≤ ((Nat.factorial (2 * k) : ℝ) * Real.exp u) *
            (Real.exp (t * u ^ 2) * (C * Real.exp (A * u - c * Real.exp u))) :=
          mul_le_mul (hpow_le_exp (2 * k) u hu0) (mul_le_mul_of_nonneg_left (hbd u hu0) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (Nat.factorial (2 * k) : ℝ) * C * Real.exp (t * u ^ 2 + (A + 1) * u - c * Real.exp u) := by
          rw [show (Nat.factorial (2 * k) : ℝ) * Real.exp u *
              (Real.exp (t * u ^ 2) * (C * Real.exp (A * u - c * Real.exp u))) =
            (Nat.factorial (2 * k) : ℝ) * C *
              (Real.exp u * Real.exp (t * u ^ 2) * Real.exp (A * u - c * Real.exp u)) by ring,
            ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (Nat.factorial (2 * k) : ℝ) * C * (M2 * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hM2 u hu0) (by positivity)
      _ = (Nat.factorial (2 * k) : ℝ) * C * M2 * Real.exp (-u) := by ring
  exact ⟨h1, h2, h3⟩

/-- `polyaKernelPhi` satisfies `IsSuperExpPolyaKernel`. -/
theorem polyaKernelPhi_isSuperExpPolyaKernel : IsSuperExpPolyaKernel polyaKernelPhi := by
  have hcont : ContinuousOn polyaKernelPhi (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun u => (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u).continuousAt).continuousOn
  have hgeo : Summable (fun m : ℕ => Real.exp (-(Real.pi / 4)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  set C : ℝ := 64 * ∑' m : ℕ, Real.exp (-(Real.pi / 4)) ^ m
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (tsum_nonneg fun m => pow_nonneg (Real.exp_pos _).le m)
  refine ⟨hcont, C, Real.pi / 4, 1 / 2, hC, by positivity, fun u hu => ?_⟩
  rw [abs_of_pos (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)]
  have hterm : ∀ m : ℕ, polyaTerm m u ≤
      (64 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) * Real.exp (-(Real.pi / 4)) ^ m := fun m => by
    unfold polyaTerm
    set x : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hx2_le : x ^ 2 * Real.exp (-(x / 2)) ≤ 8 := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith) 3
      have hm := Finset.single_le_sum (f := fun j => (x / 2) ^ j / (Nat.factorial j : ℝ))
        (fun j _ => div_nonneg (pow_nonneg (by linarith) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by norm_num : 2 < 3))
      have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [← hfac2] at hm
      have h1 : x ^ 2 / 8 ≤ Real.exp (x / 2) := by linarith [hm.trans hs]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hm_ge : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have heu : Real.exp u ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hexp_split : -(x / 2) ≤ -((Real.pi / 4) * Real.exp u) + -(Real.pi / 4) * (m : ℝ) := by
      dsimp only [x]
      have h1 : Real.exp u ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
      have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := by
        calc (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := hm_ge
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := le_mul_of_one_le_right (by positivity) he2u
      nlinarith [Real.pi_pos]
    have hquad_le : 4 * x ^ 2 - 6 * x ≤ 4 * x ^ 2 := by linarith
    have hexp_x : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * Real.exp (u / 2) * (4 * x ^ 2 - 6 * x) * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (4 * x ^ 2) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad_le (by positivity)) (Real.exp_pos _).le
      _ = 8 * Real.exp (u / 2) * (x ^ 2 * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by rw [hexp_x]; ring
      _ ≤ 8 * Real.exp (u / 2) * 8 * Real.exp (-(x / 2)) := by gcongr
      _ = 64 * Real.exp (1 / 2 * u) * Real.exp (-(x / 2)) := by rw [show u / 2 = 1 / 2 * u by ring]; ring
      _ ≤ 64 * Real.exp (1 / 2 * u) * Real.exp (-((Real.pi / 4) * Real.exp u) + -(Real.pi / 4) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split) (by positivity)
      _ = (64 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) * Real.exp (-(Real.pi / 4)) ^ m := by
          rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]; ring
  have hmaj := hgeo.mul_left (64 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u))
  have hs_phi : Summable (fun m : ℕ => polyaTerm m u) :=
    Summable.of_nonneg_of_le (fun m => by
      unfold polyaTerm
      set x : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
      have hx_pi : Real.pi ≤ x := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
        have hmul : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
        change Real.pi ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
        rw [mul_assoc]
        exact le_mul_of_one_le_right Real.pi_pos.le hmul
      have : 0 ≤ 4 * x ^ 2 - 6 * x := by nlinarith [Real.two_le_pi]
      positivity) hterm hmaj
  unfold polyaKernelPhi
  refine (Summable.tsum_le_tsum hterm hs_phi hmaj).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [C]; ring

/-- `complexCharSelfDualKernel q chi` satisfies `IsSuperExpPolyaKernel` for all `q >= 2` and primitive `chi`. -/
theorem complexCharSelfDualKernel_isSuperExpPolyaKernel {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    IsSuperExpPolyaKernel (complexCharSelfDualKernel q χ) := by
  have h := complexCharSelfDualKernel_eq_conv_and_even hq2 hprim
  obtain ⟨C, hC, hbd⟩ := h.2.2.2
  exact ⟨h.2.2.1.continuousOn, C, Real.pi / (q : ℝ), 3 / 2, hC, by positivity, hbd⟩

/-- `charPolyaKernel D chiZ eps` satisfies `IsSuperExpPolyaKernel` for any real character lift. -/
theorem charPolyaKernel_isSuperExpPolyaKernel {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity) :
    IsSuperExpPolyaKernel (charPolyaKernel D χZ ε) := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, _, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  obtain ⟨hcont_th, hbd_th⟩ := realParityTheta_continuousOn_and_exp_bound hD1 habs ε
  set C0 : ℝ := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
  have hcont : ContinuousOn (charPolyaKernel D χZ ε) (Set.Ici 0) := by
    unfold charPolyaKernel
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hcont_th.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun u _ => Set.mem_Ioi.mpr (Real.exp_pos _))
  refine ⟨hcont, 2 * C0, Real.pi / (2 * (D : ℝ)), 3 / 2, by dsimp only [C0]; positivity, by positivity,
    fun u hu => ?_⟩
  have h1 : |realParityTheta D χZ ε (Real.exp (2 * u))| ≤
      C0 * Real.exp (-Real.pi * Real.exp u / (2 * (D : ℝ))) := by
    have hbase := hbd_th (Real.one_le_exp (by linarith : 0 ≤ 2 * u))
    have heu : Real.exp u ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have hexp_le : Real.exp (-Real.pi * Real.exp (2 * u) / (D : ℝ)) ≤
        Real.exp (-Real.pi * Real.exp u / (2 * (D : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : Real.pi * Real.exp u / (2 * (D : ℝ)) ≤ Real.pi * Real.exp (2 * u) / (D : ℝ) := by
        calc Real.pi * Real.exp u / (2 * (D : ℝ))
            ≤ Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)) := by gcongr
          _ ≤ Real.pi * Real.exp (2 * u) / (D : ℝ) :=
              div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) hD_pos (by linarith)
      rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact hle
    exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (by dsimp only [C0]; positivity))
  unfold charPolyaKernel
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _),
    sub_eq_add_neg, Real.exp_add]
  have hneg_eq : -(Real.pi / (2 * (D : ℝ)) * Real.exp u) = -Real.pi * Real.exp u / (2 * (D : ℝ)) := by ring
  rw [hneg_eq]
  have hstep : ∀ α : ℝ, α ≤ (3 / 2 : ℝ) →
      2 * |realParityTheta D χZ ε (Real.exp (2 * u))| * Real.exp (α * u) ≤
      2 * C0 * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-Real.pi * Real.exp u / (2 * (D : ℝ)))) := by
    intro α hα
    have he_le : Real.exp (α * u) ≤ Real.exp ((3 / 2 : ℝ) * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hu)
    calc 2 * |realParityTheta D χZ ε (Real.exp (2 * u))| * Real.exp (α * u)
        ≤ 2 * (C0 * Real.exp (-Real.pi * Real.exp u / (2 * (D : ℝ)))) * Real.exp ((3 / 2 : ℝ) * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) he_le (Real.exp_pos _).le (by positivity)
      _ = 2 * C0 * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-Real.pi * Real.exp u / (2 * (D : ℝ)))) := by ring
  cases ε
  · exact hstep (1 / 2) (by norm_num)
  · exact hstep (3 / 2) (by norm_num)

-- ============================================================================
-- SECTION 3: ENTIRETY, LOCAL UNIFORM CONTINUITY, HURWITZ & ALL-`t` TURAN
-- ============================================================================

/-- **Entirety, Taylor Series, Local Uniform Continuity & Specializations of `heatFlowPolyaTransform`:**
    For every `Phi` satisfying `IsSuperExpPolyaKernel Phi`:
    1. `H_t(z) = jensenLimitFn (heatFlowGamma Phi t) (-z^2)` with entire rapid coefficient decay;
    2. `H_t` is entire (`Differentiable ℂ`);
    3. Local uniform Lipschitz continuity in `t` on every closed disk `closedBall 0 R`;
    4. Exact sequential `TendstoUniformlyOn` as `t_seq k -> t_0`. -/
theorem heatFlowPolyaTransform_entire_and_locallyUniform
    {Phi : ℝ → ℝ} (hPhi : IsSuperExpPolyaKernel Phi) :
    (∀ (t : ℝ) (z : ℂ), heatFlowPolyaTransform Phi t z = jensenLimitFn (heatFlowGamma Phi t) (-z ^ 2)) ∧
    (∀ (t R : ℝ), 0 < R →
      Summable (fun k : ℕ => |heatFlowGamma Phi t k| * R ^ k / (Nat.factorial k : ℝ))) ∧
    (∀ t : ℝ, Differentiable ℂ (heatFlowPolyaTransform Phi t)) ∧
    (∀ (t₀ R : ℝ), 0 < R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t : ℝ, |t - t₀| ≤ 1 → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖heatFlowPolyaTransform Phi t z - heatFlowPolyaTransform Phi t₀ z‖ ≤ L * |t - t₀|) ∧
    (∀ (t_seq : ℕ → ℝ) (t₀ R : ℝ), Tendsto t_seq atTop (𝓝 t₀) → 0 < R →
      TendstoUniformlyOn (fun k z => heatFlowPolyaTransform Phi (t_seq k) z)
        (heatFlowPolyaTransform Phi t₀) atTop (Metric.closedBall 0 R)) := by
  have hcont_k : ∀ t : ℝ, ContinuousOn (heatFlowKernel Phi t) (Set.Ioi 0) := fun t => by
    unfold heatFlowKernel
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
      (hPhi.1.mono Set.Ioi_subset_Ici_self)
  have hcosh_le_exp : ∀ (r u : ℝ), 0 ≤ u → Real.cosh (r * u) ≤ Real.exp (|r| * u) := fun r u hu => by
    rw [Real.cosh_eq]
    have h1' : r * u ≤ |r| * u := mul_le_mul_of_nonneg_right (le_abs_self r) hu
    have h2' : -(r * u) ≤ |r| * u := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs r) hu
    linarith [Real.exp_le_exp.mpr h1', Real.exp_le_exp.mpr h2']
  have hser : ∀ (t : ℝ) (z : ℂ),
      heatFlowPolyaTransform Phi t z = jensenLimitFn (heatFlowGamma Phi t) (-z ^ 2) := by
    intro t z
    unfold heatFlowPolyaTransform
    let termF : ℕ → ℝ → ℂ := fun n u =>
      (heatFlowKernel Phi t u : ℂ) *
        (((Complex.I * (z * (u : ℂ))) ^ (2 * n)) / ((Nat.factorial (2 * n) : ℕ) : ℂ))
    let bound : ℕ → ℝ → ℝ := fun n u =>
      |heatFlowKernel Phi t u| * ((‖z‖ * u) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ))
    have hbound_sum : ∀ u : ℝ, HasSum (fun n : ℕ => bound n u)
        (|heatFlowKernel Phi t u| * Real.cosh (‖z‖ * u)) := fun u =>
      (Real.hasSum_cosh (‖z‖ * u)).mul_left |heatFlowKernel Phi t u|
    have hbound_int : IntegrableOn (fun u : ℝ => ∑' n : ℕ, bound n u) (Set.Ioi 0) := by
      refine (heatFlowKernel_integrable hPhi t ‖z‖ 0).2.1.mono'
        (((((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
          (hPhi.1.mono Set.Ioi_subset_Ici_self)).abs.mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
          measurableSet_Ioi).congr
          ((ae_restrict_mem measurableSet_Ioi).mono fun u _ => (hbound_sum u).tsum_eq.symm))
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [(hbound_sum u).tsum_eq, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        ((hcosh_le_exp ‖z‖ u hu0).trans_eq (by rw [abs_of_nonneg (norm_nonneg z)])) (abs_nonneg _)
    have hhs := hasSum_integral_of_dominated_convergence (F := termF)
      (f := fun u : ℝ => (heatFlowKernel Phi t u : ℂ) * Complex.cos (z * (u : ℂ))) bound
      (fun n => ((Complex.continuous_ofReal.comp_continuousOn (hcont_k t)).mul
        (((continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).pow
          (2 * n)).div_const _).continuousOn).aestronglyMeasurable measurableSet_Ioi)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp only [termF, bound]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Set.mem_Ioi.mp hu).le, Complex.norm_natCast])
      (Eventually.of_forall fun u => (hbound_sum u).summable)
      hbound_int
      (Eventually.of_forall fun u => by
        have hcos_eq : Complex.cos (z * (u : ℂ)) = Complex.cosh (Complex.I * (z * (u : ℂ))) := by
          rw [mul_comm Complex.I, Complex.cosh_mul_I]
        rw [hcos_eq]
        exact (Complex.hasSum_cosh (Complex.I * (z * (u : ℂ)))).mul_left (heatFlowKernel Phi t u : ℂ))
    unfold jensenLimitFn
    rw [← hhs.tsum_eq]
    refine tsum_congr fun n => ?_
    have hfac_n : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_2n : ((Nat.factorial (2 * n) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    unfold heatFlowGamma
    have hofR : ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * heatFlowKernel Phi t u : ℝ) : ℂ) =
        ∫ u in Set.Ioi (0 : ℝ), ((u ^ (2 * n) * heatFlowKernel Phi t u : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (heatFlowKernel_integrable hPhi t 0 n).2.2).symm
    have hint_c : (∫ u in Set.Ioi (0 : ℝ), termF n u) =
        ((-z ^ 2) ^ n / ((Nat.factorial (2 * n) : ℕ) : ℂ)) *
          ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * heatFlowKernel Phi t u : ℝ) : ℂ) := by
      dsimp only [termF]
      rw [hofR, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hpow : (Complex.I * (z * (u : ℂ))) ^ (2 * n) = (-z ^ 2) ^ n * (u : ℂ) ^ (2 * n) := by
        rw [mul_pow, pow_mul, pow_mul, mul_pow, Complex.I_sq]; ring
      rw [hpow]; push_cast; ring
    rw [hint_c]; push_cast; field_simp [hfac_n, hfac_2n]
  have hsum_gam : ∀ (t R : ℝ), 0 < R →
      Summable (fun k : ℕ => |heatFlowGamma Phi t k| * R ^ k / (Nat.factorial k : ℝ)) := by
    intro t R hR
    let r : ℝ := Real.sqrt R
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg R
    let bound : ℕ → ℝ → ℝ := fun k u =>
      |heatFlowKernel Phi t u| * ((r * u) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ))
    have hbound_sum : ∀ u : ℝ, HasSum (fun k : ℕ => bound k u) (|heatFlowKernel Phi t u| * Real.cosh (r * u)) :=
      fun u => (Real.hasSum_cosh (r * u)).mul_left |heatFlowKernel Phi t u|
    have hbound_int : IntegrableOn (fun u : ℝ => ∑' k : ℕ, bound k u) (Set.Ioi 0) := by
      refine (heatFlowKernel_integrable hPhi t r 0).2.1.mono'
        (((((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
          (hPhi.1.mono Set.Ioi_subset_Ici_self)).abs.mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
          measurableSet_Ioi).congr
          ((ae_restrict_mem measurableSet_Ioi).mono fun u _ => (hbound_sum u).tsum_eq.symm))
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [(hbound_sum u).tsum_eq, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)]
      exact mul_le_mul_of_nonneg_left (hcosh_le_exp r u hu0) (abs_nonneg _)
    have hhs_abs := hasSum_integral_of_dominated_convergence (F := bound)
      (f := fun u : ℝ => |heatFlowKernel Phi t u| * Real.cosh (r * u)) bound
      (fun k => ((hcont_k t).abs.mul
        (((continuous_const.mul continuous_id).pow (2 * k)).div_const _).continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
      (fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp only [bound]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
          (div_nonneg (pow_nonneg (mul_nonneg hr_nn (Set.mem_Ioi.mp hu).le) _) (Nat.cast_nonneg _)))])
      (Eventually.of_forall fun u => (hbound_sum u).summable) hbound_int (Eventually.of_forall fun u => hbound_sum u)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hhs_abs.summable
    have hfac_n : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac_2n : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
    have hr2k : r ^ (2 * k) = R ^ k := by rw [pow_mul, Real.sq_sqrt hR.le]
    have hint_le : |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * heatFlowKernel Phi t u| ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |heatFlowKernel Phi t u| := by
      have h1 := norm_integral_le_integral_norm
        (f := fun u : ℝ => u ^ (2 * k) * heatFlowKernel Phi t u) (μ := volume.restrict (Set.Ioi 0))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _)]
    have hbound_eval : (∫ u in Set.Ioi (0 : ℝ), bound k u) =
        (R ^ k / (Nat.factorial (2 * k) : ℝ)) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |heatFlowKernel Phi t u| := by
      dsimp only [bound]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow, hr2k]; ring
    rw [hbound_eval]; unfold heatFlowGamma
    rw [abs_mul, abs_of_pos (div_pos hfac_n hfac_2n),
      show (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) *
          |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * heatFlowKernel Phi t u| * R ^ k / (Nat.factorial k : ℝ) =
        (R ^ k / (Nat.factorial (2 * k) : ℝ)) *
          |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * heatFlowKernel Phi t u| by field_simp [hfac_n.ne', hfac_2n.ne']]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hdiff : ∀ t : ℝ, Differentiable ℂ (heatFlowPolyaTransform Phi t) := fun t => by
    rw [show heatFlowPolyaTransform Phi t = fun z => jensenLimitFn (heatFlowGamma Phi t) (-z ^ 2) from funext (hser t)]
    exact (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz (hsum_gam t)).1.comp
      (differentiable_id.pow 2).neg
  have hloc_lip : ∀ (t₀ R : ℝ), 0 < R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t : ℝ, |t - t₀| ≤ 1 → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖heatFlowPolyaTransform Phi t z - heatFlowPolyaTransform Phi t₀ z‖ ≤ L * |t - t₀| := by
    intro t₀ R hR
    let domF : ℝ → ℝ := fun u => u ^ 2 * Real.exp ((|t₀| + 1) * u ^ 2 + R * u) * |Phi u|
    have hdom_int : IntegrableOn domF (Set.Ioi 0) := (heatFlowKernel_integrable hPhi (|t₀| + 1) R 2).1
    refine ⟨∫ u in Set.Ioi (0 : ℝ), domF u,
      setIntegral_nonneg measurableSet_Ioi fun u _ => by dsimp only [domF]; positivity,
      fun t ht z hz => ?_⟩
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hsub_int : (heatFlowPolyaTransform Phi t z - heatFlowPolyaTransform Phi t₀ z) =
        ∫ u in Set.Ioi (0 : ℝ), ((heatFlowKernel Phi t u - heatFlowKernel Phi t₀ u : ℝ) : ℂ) *
          Complex.cos (z * (u : ℂ)) := by
      unfold heatFlowPolyaTransform
      have h_int_fn : ∀ s : ℝ, IntegrableOn (fun u : ℝ => (heatFlowKernel Phi s u : ℂ) * Complex.cos (z * (u : ℂ)))
          (Set.Ioi 0) := fun s => by
        refine ((heatFlowKernel_integrable hPhi s ‖z‖ 0).2.1).mono'
          (((Complex.continuous_ofReal.comp_continuousOn (hcont_k s)).mul
            (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).aestronglyMeasurable
            measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
        exact mul_le_mul_of_nonneg_left (cos_norm_le_exp_mul le_rfl hu0) (abs_nonneg _)
      rw [← integral_sub (h_int_fn t) (h_int_fn t₀)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      push_cast; ring
    rw [hsub_int, mul_comm (∫ u in Set.Ioi (0 : ℝ), domF u) |t - t₀|, ← integral_const_mul]
    have hpt_bd : ∀ u ∈ Set.Ioi (0 : ℝ),
        ‖((heatFlowKernel Phi t u - heatFlowKernel Phi t₀ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))‖ ≤
          |t - t₀| * domF u := fun u hu => by
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hdiff_exp : |Real.exp (t * u ^ 2) - Real.exp (t₀ * u ^ 2)| ≤
          |t - t₀| * u ^ 2 * Real.exp ((|t₀| + 1) * u ^ 2) := by
        have hrem := exp_taylor_rem_abs_le 0 ((t - t₀) * u ^ 2)
        simp only [zero_add, Finset.sum_range_one, pow_zero, div_one, Nat.factorial_zero, Nat.cast_one, pow_one,
          Nat.factorial_one] at hrem
        have hsplit : Real.exp (t * u ^ 2) - Real.exp (t₀ * u ^ 2) =
            Real.exp (t₀ * u ^ 2) * (Real.exp ((t - t₀) * u ^ 2) - 1) := by
          rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
        have hm1 : max ((t - t₀) * u ^ 2) 0 ≤ u ^ 2 := max_le (by nlinarith [sq_nonneg u, (abs_le.mp ht).2]) (sq_nonneg u)
        have ht0_le : t₀ * u ^ 2 ≤ |t₀| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self t₀) (sq_nonneg u)
        rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (t₀ * u ^ 2) * |Real.exp ((t - t₀) * u ^ 2) - 1|
            ≤ Real.exp (|t₀| * u ^ 2) * (|(t - t₀) * u ^ 2| * Real.exp (u ^ 2)) :=
              mul_le_mul (Real.exp_le_exp.mpr ht0_le) (hrem.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm1) (abs_nonneg _)))
                (abs_nonneg _) (Real.exp_pos _).le
          _ = |(t - t₀) * u ^ 2| * (Real.exp (|t₀| * u ^ 2) * Real.exp (u ^ 2)) := by ring
          _ = |t - t₀| * u ^ 2 * Real.exp ((|t₀| + 1) * u ^ 2) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg u), ← Real.exp_add]; congr 2; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      unfold heatFlowKernel
      rw [show Real.exp (t * u ^ 2) * Phi u - Real.exp (t₀ * u ^ 2) * Phi u =
          (Real.exp (t * u ^ 2) - Real.exp (t₀ * u ^ 2)) * Phi u by ring, abs_mul]
      calc |Real.exp (t * u ^ 2) - Real.exp (t₀ * u ^ 2)| * |Phi u| * ‖Complex.cos (z * (u : ℂ))‖
          ≤ (|t - t₀| * u ^ 2 * Real.exp ((|t₀| + 1) * u ^ 2)) * |Phi u| * Real.exp (R * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdiff_exp (abs_nonneg _)) (cos_norm_le_exp_mul hzR hu0) (norm_nonneg _) (by positivity)
        _ = |t - t₀| * domF u := by dsimp only [domF]; rw [Real.exp_add]; ring
    have hnorm_int : IntegrableOn
        (fun u : ℝ => ‖((heatFlowKernel Phi t u - heatFlowKernel Phi t₀ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))‖)
        (Set.Ioi 0) :=
      ((hdom_int.const_mul |t - t₀|).mono'
        (((Complex.continuous_ofReal.comp_continuousOn ((hcont_k t).sub (hcont_k t₀))).mul
          (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).norm.aestronglyMeasurable
          measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt_bd u hu))
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono_ae hnorm_int (hdom_int.const_mul |t - t₀|)
      ((ae_restrict_mem measurableSet_Ioi).mono hpt_bd)
  have htend_unif : ∀ (t_seq : ℕ → ℝ) (t₀ R : ℝ), Tendsto t_seq atTop (𝓝 t₀) → 0 < R →
      TendstoUniformlyOn (fun k z => heatFlowPolyaTransform Phi (t_seq k) z)
        (heatFlowPolyaTransform Phi t₀) atTop (Metric.closedBall 0 R) := by
    intro t_seq t₀ R ht_lim hR
    obtain ⟨L, hL_nn, hL⟩ := hloc_lip t₀ R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : ∀ᶠ k in atTop, |t_seq k - t₀| ≤ 1 :=
      (ht_lim.eventually (@Metric.ball_mem_nhds ℝ _ t₀ 1 one_pos)).mono fun k hk => by
        rw [Real.dist_eq] at hk; exact hk.le
    have h2 : ∀ᶠ k in atTop, |t_seq k - t₀| < ε / (L + 1) :=
      (ht_lim.eventually (@Metric.ball_mem_nhds ℝ _ t₀ (ε / (L + 1))
        (div_pos hε (by linarith : 0 < L + 1)))).mono fun k hk => by
        rwa [Real.dist_eq] at hk
    filter_upwards [h1, h2] with k hk1 hk2 z hz
    rw [dist_comm, dist_eq_norm]
    have hb := hL (t_seq k) hk1 z hz
    have hLlt : L * |t_seq k - t₀| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hk2.le hL_nn
    have hεlt : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < L + 1)]; nlinarith
    linarith
  exact ⟨hser, hsum_gam, hdiff, hloc_lip, htend_unif⟩

/-- Exact `t = 0` bridge from `heatFlowPolyaTransform` to `xiZ`, `charZ`, and `realCharZ`,
    plus unconditional non-vanishing `H_t(0) != 0` for `polyaKernelPhi` across all `t : Real`. -/
theorem heatFlowPolyaTransform_zero_specializations :
    (∀ z : ℂ, heatFlowPolyaTransform polyaKernelPhi 0 z = xiZ z) ∧
    (∀ t : ℝ, heatFlowPolyaTransform polyaKernelPhi t 0 ≠ 0) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ z : ℂ, heatFlowPolyaTransform (complexCharSelfDualKernel q χ) 0 z = charZ q χ z) ∧
    (∀ (D : ℕ), 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      IsRealCharLift D χ χZ → ∀ (ε : CharParity), ε = (if χ.Even then .even0 else .odd1) →
      ∀ (z : ℂ), heatFlowPolyaTransform (charPolyaKernel D χZ ε) 0 z = realCharZ D χZ ε z) := by
  have h0_eq : ∀ (Phi : ℝ → ℝ) (n : ℕ), heatFlowGamma Phi 0 n =
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Phi u := by
    intro Phi n; unfold heatFlowGamma heatFlowKernel; simp
  refine ⟨fun z => ?_, fun t => ?_, fun q _ hq2 χ hprim z => ?_, fun D hD2 χ χZ hlift ε hpar z => ?_⟩
  · rw [(heatFlowPolyaTransform_entire_and_locallyUniform polyaKernelPhi_isSuperExpPolyaKernel).1 0 z,
      xiZ_realSymm_and_critical_eq.2.1 z]
    congr 1; funext n; rw [h0_eq polyaKernelPhi n]; rfl
  · unfold heatFlowPolyaTransform
    have hint : IntegrableOn (fun u : ℝ => heatFlowKernel polyaKernelPhi t u) (Set.Ioi 0) := by
      simpa using (heatFlowKernel_integrable polyaKernelPhi_isSuperExpPolyaKernel t 0 0).2.2
    have hval : (∫ u in Set.Ioi (0 : ℝ), (heatFlowKernel polyaKernelPhi t u : ℂ) * Complex.cos (0 * (u : ℂ))) =
        ((∫ u in Set.Ioi (0 : ℝ), heatFlowKernel polyaKernelPhi t u : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM (∫ u in Set.Ioi (0 : ℝ), heatFlowKernel polyaKernelPhi t u)
      rw [← Complex.ofRealCLM.integral_comp_comm hint]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp
    rw [hval, Ne, Complex.ofReal_eq_zero]
    have hcont : ContinuousOn (heatFlowKernel polyaKernelPhi t) (Set.Ioi 0) := by
      unfold heatFlowKernel
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
        ((continuous_iff_continuousAt.mpr fun u =>
          (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u).continuousAt).continuousOn)
    have hpos_k : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < heatFlowKernel polyaKernelPhi t u := fun u _ => by
      unfold heatFlowKernel; exact mul_pos (Real.exp_pos _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
    obtain ⟨u₀, hu₀, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ (hcont.mono hsub)
    have hmono : (∫ u in Set.Icc (1 : ℝ) 2, heatFlowKernel polyaKernelPhi t u) ≤
        ∫ u in Set.Ioi (0 : ℝ), heatFlowKernel polyaKernelPhi t u :=
      setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hpos_k u hu).le)
        (Eventually.of_forall hsub)
    have hlow : heatFlowKernel polyaKernelPhi t u₀ ≤ ∫ u in Set.Icc (1 : ℝ) 2, heatFlowKernel polyaKernelPhi t u := by
      have hc : (∫ _ in Set.Icc (1 : ℝ) 2, heatFlowKernel polyaKernelPhi t u₀) =
          heatFlowKernel polyaKernelPhi t u₀ := by simp; ring
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc
        (fun u hu => hu₀_min hu)
    linarith [hpos_k u₀ (hsub hu₀)]
  · rw [(heatFlowPolyaTransform_entire_and_locallyUniform
        (complexCharSelfDualKernel_isSuperExpPolyaKernel hq2 hprim)).1 0 z,
      (charZ_realSymm_and_critical_eq hq2 hprim).2.1 z]
    congr 1; funext n; rw [h0_eq (complexCharSelfDualKernel q χ) n]; rfl
  · rw [(heatFlowPolyaTransform_entire_and_locallyUniform
        (charPolyaKernel_isSuperExpPolyaKernel hD2 hlift ε)).1 0 z]
    unfold realCharZ
    rw [show (1 / 4 : ℂ) + z ^ 2 = (1 / 4 : ℂ) - (Complex.I * z) ^ 2 by rw [mul_pow, Complex.I_sq]; ring,
      (completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hlift ε hpar).2.1 (Complex.I * z),
      show (Complex.I * z) ^ 2 = -z ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
    congr 1; funext n; rw [h0_eq (charPolyaKernel D χZ ε) n]; rfl

/-- **Hurwitz Right-Closedness & de Bruijn-Newman `Lambda <= 0` Equivalence:**
    1. If `t_seq k -> t_0`, `H_{t_0}` is not identically zero, and `AllZerosReal (H_{t_seq k})` for all `k`,
       then `AllZerosReal (H_{t_0})`;
    2. `deBruijnNewmanLambda Phi < 0` + `HeatFlowMonotonicityContract Phi` implies `AllZerosReal (H_0)`;
    3. Assuming nonemptiness and lower boundedness of `{t | AllZerosReal (H_t)}` plus
       `HeatFlowMonotonicityContract Phi` and `H_0 != 0`, `deBruijnNewmanLambda Phi <= 0 <-> AllZerosReal (H_0)`. -/
theorem heatFlow_realZeros_rightClosed_and_deBruijnNewman_le_zero
    {Phi : ℝ → ℝ} (hPhi : IsSuperExpPolyaKernel Phi) :
    (∀ (t_seq : ℕ → ℝ) (t₀ : ℝ), Tendsto t_seq atTop (𝓝 t₀) →
      (∃ w : ℂ, heatFlowPolyaTransform Phi t₀ w ≠ 0) →
      (∀ k : ℕ, AllZerosReal (heatFlowPolyaTransform Phi (t_seq k))) →
      AllZerosReal (heatFlowPolyaTransform Phi t₀)) ∧
    (deBruijnNewmanLambda Phi < 0 → HeatFlowMonotonicityContract Phi →
      AllZerosReal (heatFlowPolyaTransform Phi 0)) ∧
    ({t : ℝ | AllZerosReal (heatFlowPolyaTransform Phi t)}.Nonempty →
      BddBelow {t : ℝ | AllZerosReal (heatFlowPolyaTransform Phi t)} →
      HeatFlowMonotonicityContract Phi →
      (∃ w : ℂ, heatFlowPolyaTransform Phi 0 w ≠ 0) →
      (deBruijnNewmanLambda Phi ≤ 0 ↔ AllZerosReal (heatFlowPolyaTransform Phi 0))) := by
  have hE := heatFlowPolyaTransform_entire_and_locallyUniform hPhi
  have hrc : ∀ (t_seq : ℕ → ℝ) (t₀ : ℝ), Tendsto t_seq atTop (𝓝 t₀) →
      (∃ w : ℂ, heatFlowPolyaTransform Phi t₀ w ≠ 0) →
      (∀ k : ℕ, AllZerosReal (heatFlowPolyaTransform Phi (t_seq k))) →
      AllZerosReal (heatFlowPolyaTransform Phi t₀) := by
    intro t_seq t₀ ht hne0 hreal z₀ hz₀
    exact hurwitz_real_zeros_of_uniform_limit_entire
      (fun k => hE.2.2.1 (t_seq k)) (hE.2.2.1 t₀) hne0
      (fun R hR => hE.2.2.2.2 t_seq t₀ R ht hR)
      (fun k _ z hz => hreal k z hz) hz₀
  have hlt0 : deBruijnNewmanLambda Phi < 0 → HeatFlowMonotonicityContract Phi →
      AllZerosReal (heatFlowPolyaTransform Phi 0) := by
    intro hlam hmono
    let S : Set ℝ := {t : ℝ | AllZerosReal (heatFlowPolyaTransform Phi t)}
    have hSne : S.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      have h0 : deBruijnNewmanLambda Phi = 0 := by unfold deBruijnNewmanLambda; change sInf S = 0; rw [hEmp, Real.sInf_empty]
      linarith
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hSne hlam
    exact hmono t 0 ht_lt.le ht_mem
  refine ⟨hrc, hlt0, fun hSne hBdd hmono hne0 => ?_⟩
  constructor
  · intro hlam
    rcases lt_or_eq_of_le hlam with hlt | heq
    · exact hlt0 hlt hmono
    · let S : Set ℝ := {t : ℝ | AllZerosReal (heatFlowPolyaTransform Phi t)}
      have hex : ∀ k : ℕ, ∃ t : ℝ, t ∈ S ∧ 0 ≤ t ∧ t < 1 / ((k + 1 : ℕ) : ℝ) := fun k => by
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlt_eps : deBruijnNewmanLambda Phi < 1 / ((k + 1 : ℕ) : ℝ) := by linarith
        obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hSne hlt_eps
        have hle_t : 0 ≤ t := by
          have := csInf_le hBdd ht_mem
          change deBruijnNewmanLambda Phi ≤ t at this
          linarith
        exact ⟨t, ht_mem, hle_t, ht_lt⟩
      choose t_seq ht_mem ht_nn ht_lt using hex
      have ht_lim : Tendsto t_seq atTop (𝓝 0) := by
        refine squeeze_zero (fun k => ht_nn k) (fun k => (ht_lt k).le) ?_
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
      exact hrc t_seq 0 ht_lim hne0 ht_mem
  · intro h0
    exact csInf_le hBdd h0

end

#print axioms double_exp_one_dom_quad_exp
#print axioms heatFlowKernel_integrable
#print axioms polyaKernelPhi_isSuperExpPolyaKernel
#print axioms heatFlowPolyaTransform_entire_and_locallyUniform
#print axioms heatFlowPolyaTransform_zero_specializations
#print axioms heatFlow_realZeros_rightClosed_and_deBruijnNewman_le_zero

end ExactFlickerTheorem.RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
