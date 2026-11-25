module

public import RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
public import RiemannHypothesis.Research.DirichletCharTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge

@[expose] public section

/-!
# `GRH25.0` — Bessel `F₀` Kernel Helpers, Seam `w₁`, Single-Pair Convolution & Tail Estimates

Clean foundational module supporting `RealQuadDedekindBesselKernelBridge`:
1. `besselKernelF0`, `besselKernelF0Deriv1`, `besselKernelF0Deriv2`, `realQuadDedekindHalfKernel`, `realQuadSeamW1`
2. Exact single-`(m, n)` even Dedekind convolution identity `single_even_dedekind_conv`
3. Even character kernel decay & integrability `charPolyaKernel_even_integrable_and_even`
4. Divisor bijection and Bessel/theta uniform tail bounds.
-/

-- ============================================================================
-- SECTION 1: EXACT BESSEL KERNEL `F₀`, DERIVATIVES, SEAM `w₁`, AND POSITIVITY
-- ============================================================================

/-- Exact integer-order Bessel profile `F₀(z) = z^2 K₀(z) + z K₀'(z)` appearing in real quadratic
    Dedekind convolutions (`GRH25`). -/
noncomputable def besselKernelF0 (z : ℝ) : ℝ :=
  z ^ 2 * besselK0 z + z * besselK0Deriv1 z

/-- Exact first derivative `F₀'(z) = 3 z K₀(z) + z^2 K₀'(z)` for `z > 0`. -/
noncomputable def besselKernelF0Deriv1 (z : ℝ) : ℝ :=
  3 * z * besselK0 z + z ^ 2 * besselK0Deriv1 z

/-- Exact second derivative `F₀''(z) = (z^2 + 3) K₀(z) + 4 z K₀'(z)` for `z > 0`. -/
noncomputable def besselKernelF0Deriv2 (z : ℝ) : ℝ :=
  (z ^ 2 + 3) * besselK0 z + 4 * z * besselK0Deriv1 z

/-- Half-scale Dedekind kernel `Φ_D(w) = dedekindQuadKernel D χZ .even0 (2 * w)` aligning
    main-term scaling with `e^{2 w}` as required by `tail_logConcave_expCurvature_kernel_gorz`. -/
noncomputable def realQuadDedekindHalfKernel (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  dedekindQuadKernel D χZ .even0 (2 * w)

/-- Branchless universal conductor-adaptive tail seam `w₁(D) = (1/2) log(18 √D / π)`, where
    `z₀ = 2 (π / √D) e^{2 w₁} = 36` uniformly for all conductors `D ≥ 2`. -/
noncomputable def realQuadSeamW1 (D : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (18 * Real.sqrt (D : ℝ) / Real.pi)

/-- Branchless lower bound `1 ≤ realQuadSeamW1 D` for every `D ≥ 2`. -/
theorem realQuadSeamW1_ge_one {D : ℕ} (hD2 : 2 ≤ D) : 1 ≤ realQuadSeamW1 D := by
  unfold realQuadSeamW1
  have hD : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
  have hsq : (14 / 10 : ℝ) ≤ Real.sqrt (D : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have hpi : Real.pi < (315 / 100 : ℝ) := lt_trans Real.pi_lt_d4 (by norm_num)
  have hexp1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (74 / 10 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hquot : (8 : ℝ) ≤ 18 * Real.sqrt (D : ℝ) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; nlinarith
  have hlog : (2 : ℝ) ≤ Real.log (18 * Real.sqrt (D : ℝ) / Real.pi) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by linarith)
  linarith

/-- Exact `C²` derivatives and ratio-sandwich positivity/envelope bounds for `besselKernelF0`. -/
theorem besselKernelF0_derivs_and_pos_bounds :
    (∀ {z : ℝ}, 0 < z →
      HasDerivAt besselKernelF0 (besselKernelF0Deriv1 z) z ∧
      HasDerivAt besselKernelF0Deriv1 (besselKernelF0Deriv2 z) z) ∧
    (∀ {z : ℝ}, 3 ≤ z →
      0 < besselKernelF0 z ∧
      z * (z - 2) * besselK0 z ≤ besselKernelF0 z ∧
      besselKernelF0 z ≤ z ^ 2 * besselK0 z ∧
      besselKernelF0Deriv1 z < 0 ∧
      |besselKernelF0Deriv1 z| ≤ 2 * z ^ 2 * besselK0 z ∧
      |besselKernelF0Deriv2 z| ≤ 5 * z ^ 2 * besselK0 z) := by
  refine ⟨fun {z} hz => ?_, fun {z} hz => ?_⟩
  · have hk := besselK0_pos_and_derivs hz
    have hode := besselK0_exact_ode_and_ratio_sandwich.1 hz
    have hd1 : HasDerivAt besselKernelF0 (besselKernelF0Deriv1 z) z := by
      refine (((hasDerivAt_pow 2 z).mul hk.2.2.2.2.1).add ((hasDerivAt_id z).mul hk.2.2.2.2.2)).congr_deriv ?_
      unfold besselKernelF0Deriv1
      simp only [id_eq, one_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      linarith
    have hd2 : HasDerivAt besselKernelF0Deriv1 (besselKernelF0Deriv2 z) z := by
      refine ((((hasDerivAt_id z).const_mul (3 : ℝ)).mul hk.2.2.2.2.1).add
        ((hasDerivAt_pow 2 z).mul hk.2.2.2.2.2)).congr_deriv ?_
      unfold besselKernelF0Deriv2
      simp only [id_eq, mul_one, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      linear_combination z * hode
    exact ⟨hd1, hd2⟩
  · have hz0 : 0 < z := by linarith
    have hk := besselK0_pos_and_derivs hz0
    have hr1 : 1 < besselK0Ratio z := hk.2.2.2.1
    have hr2 : besselK0Ratio z ≤ 2 :=
      (besselK0_exact_ode_and_ratio_sandwich.2.1 (by linarith : (1 : ℝ) ≤ z)).trans
        ((div_le_iff₀ (by linarith : 0 < 2 * z - 1)).mpr (by linarith))
    have hK1_eq : besselK0Deriv1 z = -(besselK0Ratio z * besselK0 z) := by
      unfold besselK0Ratio; field_simp [hk.1.ne']
    have hF0_eq : besselKernelF0 z = (z ^ 2 - z * besselK0Ratio z) * besselK0 z := by
      unfold besselKernelF0; rw [hK1_eq]; ring
    have hF1_eq : besselKernelF0Deriv1 z = -(z ^ 2 * besselK0Ratio z - 3 * z) * besselK0 z := by
      unfold besselKernelF0Deriv1; rw [hK1_eq]; ring
    have hF2_eq : besselKernelF0Deriv2 z = (z ^ 2 + 3 - 4 * z * besselK0Ratio z) * besselK0 z := by
      unfold besselKernelF0Deriv2; rw [hK1_eq]; ring
    have hsq : 3 * z < z ^ 2 * besselK0Ratio z := by
      have hm : z ^ 2 * 1 < z ^ 2 * besselK0Ratio z := mul_lt_mul_of_pos_left hr1 (sq_pos_of_pos hz0)
      nlinarith
    have hF1_neg : besselKernelF0Deriv1 z < 0 := by
      rw [hF1_eq]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hsq)) hk.1
    refine ⟨by rw [hF0_eq]; exact mul_pos (by nlinarith) hk.1,
      by rw [hF0_eq]; exact mul_le_mul_of_nonneg_right (by nlinarith) hk.1.le,
      by rw [hF0_eq]; exact mul_le_mul_of_nonneg_right (by nlinarith) hk.1.le,
      hF1_neg,
      by rw [abs_of_neg hF1_neg, hF1_eq]; nlinarith [hk.1],
      ?_⟩
    rw [hF2_eq, abs_mul, abs_of_pos hk.1]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hk.1.le

-- ============================================================================
-- SECTION 2: SINGLE-`(m, n)` EVEN CONVOLUTION & BESSEL COLLAPSE
-- ============================================================================

theorem integrable_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Set.Ioi 0) volume :=
    (exp_neg_integrableOn_Ioi 0 ha).congr_fun
      (fun x (hx : 0 < x) => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hio : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Set.Iio 0) volume := by
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0) |>.mpr hi
    refine hmp.congr_set_ae ?_ |>.congr_fun (fun x _ => by simp only [Function.comp_apply, abs_neg]) measurableSet_Iio
    filter_upwards with x; simp [Set.mem_Iio]
  have huniv : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) Set.univ volume := by
    rw [show (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ici, true_iff]; exact lt_or_ge x 0]
    exact hio.union (hi.congr_set_ae Ioi_ae_eq_Ici.symm)
  exact integrableOn_univ.mp huniv

private theorem integral_even_real_eq_two_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    (∫ x : ℝ, f x) = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← integral_add_compl measurableSet_Iio hf,
    show (Set.Iio (0 : ℝ))ᶜ = Set.Ici 0 by ext x; simp, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext x; simp [Set.mem_Iio]
  have he := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding f (Set.Ioi 0)
  rw [hpre] at he
  have hneg : (∫ x in Set.Iio (0 : ℝ), f x) = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [← he]; exact setIntegral_congr_fun measurableSet_Iio fun x _ => (heven x).symm
  linarith

private theorem integrable_exp_mul_exp_neg_cosh {z : ℝ} (hz : 0 < z) (k : ℝ) :
    Integrable (fun s : ℝ => Real.exp (k * s) * Real.exp (-z * Real.cosh s)) := by
  obtain ⟨M, hM0, hM⟩ := double_exp_dom_exp (c := z / 2) (by linarith) (2 * |k| + 2)
  refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (by positivity)]
  have hcosh : (1 / 2 : ℝ) * Real.exp |s| ≤ Real.cosh s := by
    rw [Real.cosh_eq]
    rcases abs_choice s with hs | hs <;> rw [hs]
    · linarith [Real.exp_pos (-s)]
    · linarith [Real.exp_pos s]
  have hks : k * s ≤ |k| * |s| := (le_abs_self _).trans (abs_mul k s).le
  have hexp_eq : Real.exp (k * s) * Real.exp (-z * Real.cosh s) ≤
      Real.exp ((2 * |k| + 2) * (|s| / 2) - (z / 2) * Real.exp (2 * (|s| / 2))) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show 2 * (|s| / 2) = |s| by ring]
    have h1 : -z * Real.cosh s ≤ -(z / 2) * Real.exp |s| := by nlinarith
    have h2 : |k| * |s| ≤ (2 * |k| + 2) * (|s| / 2) := by linarith [abs_nonneg s]
    linarith
  have hm := hM (|s| / 2) (by positivity)
  rw [show -(|s| / 2) = -(1 / 2 : ℝ) * |s| by ring] at hm
  exact hexp_eq.trans hm

private theorem integral_exp_mul_exp_neg_cosh_eq_two_cosh {z : ℝ} (hz : 0 < z) (k : ℝ) :
    (∫ s : ℝ, Real.exp (k * s) * Real.exp (-z * Real.cosh s)) =
      2 * ∫ s in Set.Ioi (0 : ℝ), Real.cosh (k * s) * Real.exp (-z * Real.cosh s) := by
  have hi1 := integrable_exp_mul_exp_neg_cosh hz k
  have hi2 := integrable_exp_mul_exp_neg_cosh hz (-k)
  have hcos_eq : (fun s : ℝ => Real.cosh (k * s) * Real.exp (-z * Real.cosh s)) =
      fun s : ℝ => (Real.exp (k * s) * Real.exp (-z * Real.cosh s) +
        Real.exp (-k * s) * Real.exp (-z * Real.cosh s)) / 2 := by
    ext s; rw [Real.cosh_eq]; ring
  have hsinh_eq : (fun s : ℝ => Real.sinh (k * s) * Real.exp (-z * Real.cosh s)) =
      fun s : ℝ => (Real.exp (k * s) * Real.exp (-z * Real.cosh s) -
        Real.exp (-k * s) * Real.exp (-z * Real.cosh s)) / 2 := by
    ext s; rw [Real.sinh_eq]; ring
  have hcos_int : Integrable (fun s : ℝ => Real.cosh (k * s) * Real.exp (-z * Real.cosh s)) := by
    rw [hcos_eq]; exact (hi1.add hi2).div_const 2
  have hodd_int : Integrable (fun s : ℝ => Real.sinh (k * s) * Real.exp (-z * Real.cosh s)) := by
    rw [hsinh_eq]; exact (hi1.sub hi2).div_const 2
  have hsplit : (∫ s : ℝ, Real.exp (k * s) * Real.exp (-z * Real.cosh s)) =
      (∫ s : ℝ, Real.cosh (k * s) * Real.exp (-z * Real.cosh s)) +
      (∫ s : ℝ, Real.sinh (k * s) * Real.exp (-z * Real.cosh s)) := by
    rw [← integral_add hcos_int hodd_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only; rw [← add_mul, Real.cosh_add_sinh]
  have hodd0 : (∫ s : ℝ, Real.sinh (k * s) * Real.exp (-z * Real.cosh s)) = 0 := by
    have hs : (∫ x : ℝ, Real.sinh (k * -x) * Real.exp (-z * Real.cosh (-x))) =
        ∫ x : ℝ, Real.sinh (k * x) * Real.exp (-z * Real.cosh x) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding (fun s : ℝ => Real.sinh (k * s) * Real.exp (-z * Real.cosh s))
    have hneg : (∫ x : ℝ, Real.sinh (k * -x) * Real.exp (-z * Real.cosh (-x))) =
        -(∫ x : ℝ, Real.sinh (k * x) * Real.exp (-z * Real.cosh x)) := by
      simp only [mul_neg, Real.sinh_neg, Real.cosh_neg, neg_mul]; exact integral_neg _
    linarith
  rw [hsplit, hodd0, add_zero]
  exact integral_even_real_eq_two_Ioi hcos_int (fun x => by simp [mul_neg, Real.cosh_neg])

/-- **Exact Single-`(m, n)` Even Dedekind Convolution Formula:**
    Integrates `polyaTerm (m - 1) v * (4 e^{(u-v)/2} e^{-π n^2 e^{2(u-v)} / D})` over `v ∈ ℝ`
    and collapses identically to `8 e^{u/2} besselKernelF0(2 π m n e^u / √D)`. -/
theorem single_even_dedekind_conv {D m n : ℕ} (hD2 : 2 ≤ D) (hm : 1 ≤ m) (hn : 1 ≤ n) (u : ℝ) :
    ∫ v : ℝ, polyaTerm (m - 1) v *
        (4 * Real.exp ((u - v) / 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ))) =
      8 * Real.exp (u / 2) * besselKernelF0 (2 * Real.pi * (m : ℝ) * (n : ℝ) * Real.exp u / Real.sqrt (D : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hsqD2 : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hD_pos.le
  set z : ℝ := 2 * Real.pi * (m : ℝ) * (n : ℝ) * Real.exp u / Real.sqrt (D : ℝ)
  have hz : 0 < z := by positivity
  set v₀ : ℝ := (1 / 2 : ℝ) * Real.log ((n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ)) * Real.exp u)
  have hv₀ : Real.exp (2 * v₀) = (n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ)) * Real.exp u := by
    rw [show 2 * v₀ = Real.log ((n : ℝ) / ((m : ℝ) * Real.sqrt (D : ℝ)) * Real.exp u) by ring]
    exact Real.exp_log (by positivity)
  have hv₀_neg : Real.exp (-2 * v₀) = (m : ℝ) * Real.sqrt (D : ℝ) / ((n : ℝ) * Real.exp u) := by
    rw [neg_mul, Real.exp_neg, hv₀]; field_simp
  have hm_sub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [← integral_add_right_eq_self _ v₀]
  have hintegrand : (fun t : ℝ => polyaTerm (m - 1) (t + v₀) *
      (4 * Real.exp ((u - (t + v₀)) / 2) *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ)))) =
      fun t : ℝ => (8 * Real.exp (u / 2) * z ^ 2) * (Real.exp (2 * (2 * t)) * Real.exp (-z * Real.cosh (2 * t))) -
        (24 * Real.exp (u / 2) * z) * (Real.exp (2 * t) * Real.exp (-z * Real.cosh (2 * t))) := by
    ext t; unfold polyaTerm; dsimp only; rw [hm_sub]
    have hx : Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)) = (z / 2) * Real.exp (2 * t) := by
      rw [show 2 * (t + v₀) = 2 * t + 2 * v₀ by ring, Real.exp_add, hv₀]; dsimp only [z]; field_simp
    have hy : Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ) = (z / 2) * Real.exp (-2 * t) := by
      rw [show 2 * (u - (t + v₀)) = 2 * u + (-2 * t) + (-2 * v₀) by ring, Real.exp_add, Real.exp_add, hv₀_neg,
        show 2 * u = u + u by ring, Real.exp_add]
      dsimp only [z]
      calc Real.pi * (n : ℝ) ^ 2 * (Real.exp u * Real.exp u * Real.exp (-2 * t) *
            ((m : ℝ) * Real.sqrt (D : ℝ) / ((n : ℝ) * Real.exp u))) / (D : ℝ)
          = Real.pi * (m : ℝ) * (n : ℝ) * Real.exp u * Real.sqrt (D : ℝ) * Real.exp (-2 * t) / (Real.sqrt (D : ℝ) ^ 2) := by
            rw [hsqD2]; field_simp
        _ = (2 * Real.pi * (m : ℝ) * (n : ℝ) * Real.exp u / Real.sqrt (D : ℝ) / 2) * Real.exp (-2 * t) := by field_simp
    have hxy : Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)) +
        Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ) = z * Real.cosh (2 * t) := by
      rw [hx, hy, Real.cosh_eq, neg_mul]; ring
    have hexpu : Real.exp ((t + v₀) / 2) * Real.exp ((u - (t + v₀)) / 2) = Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    calc 2 * Real.exp ((t + v₀) / 2) * (4 * (Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀))) ^ 2 -
            6 * (Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
          Real.exp (-(Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
          (4 * Real.exp ((u - (t + v₀)) / 2) *
            Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ)))
        = 8 * (Real.exp ((t + v₀) / 2) * Real.exp ((u - (t + v₀)) / 2)) *
            (4 * ((z / 2) * Real.exp (2 * t)) ^ 2 - 6 * ((z / 2) * Real.exp (2 * t))) *
            (Real.exp (-(Real.pi * (m : ℝ) ^ 2 * Real.exp (2 * (t + v₀)))) *
              Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * (u - (t + v₀))) / (D : ℝ)))) := by
          rw [hx]; ring
      _ = 8 * Real.exp (u / 2) * (z ^ 2 * (Real.exp (2 * t) ^ 2) - 3 * z * Real.exp (2 * t)) *
            Real.exp (-z * Real.cosh (2 * t)) := by
          rw [hexpu, ← Real.exp_add, ← neg_add, hxy]; ring
      _ = (8 * Real.exp (u / 2) * z ^ 2) * (Real.exp (2 * (2 * t)) * Real.exp (-z * Real.cosh (2 * t))) -
            (24 * Real.exp (u / 2) * z) * (Real.exp (2 * t) * Real.exp (-z * Real.cosh (2 * t))) := by
          rw [show Real.exp (2 * t) ^ 2 = Real.exp (2 * (2 * t)) by
            rw [show (2 : ℝ) * (2 * t) = ((2 : ℕ) : ℝ) * (2 * t) by norm_num, Real.exp_natCast_mul]]
          ring
  rw [hintegrand]
  have hi2 : Integrable (fun t : ℝ => Real.exp (2 * (2 * t)) * Real.exp (-z * Real.cosh (2 * t))) := by
    simpa [mul_comm, mul_assoc] using (integrable_exp_mul_exp_neg_cosh hz 2).comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
  have hi1 : Integrable (fun t : ℝ => Real.exp (2 * t) * Real.exp (-z * Real.cosh (2 * t))) := by
    simpa [one_mul, mul_comm, mul_assoc] using (integrable_exp_mul_exp_neg_cosh hz 1).comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
  rw [integral_sub (hi2.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]
  have hsub2 : (∫ t : ℝ, Real.exp (2 * (2 * t)) * Real.exp (-z * Real.cosh (2 * t))) =
      (1 / 2 : ℝ) * ∫ s : ℝ, Real.exp (2 * s) * Real.exp (-z * Real.cosh s) := by
    simpa [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] using
      Measure.integral_comp_mul_left (fun s : ℝ => Real.exp (2 * s) * Real.exp (-z * Real.cosh s)) 2
  have hsub1 : (∫ t : ℝ, Real.exp (2 * t) * Real.exp (-z * Real.cosh (2 * t))) =
      (1 / 2 : ℝ) * ∫ s : ℝ, Real.exp s * Real.exp (-z * Real.cosh s) := by
    simpa [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] using
      Measure.integral_comp_mul_left (fun s : ℝ => Real.exp s * Real.exp (-z * Real.cosh s)) 2
  have hk2 : (∫ s : ℝ, Real.exp (2 * s) * Real.exp (-z * Real.cosh s)) = 4 * besselK0Deriv2 z - 2 * besselK0 z := by
    rw [integral_exp_mul_exp_neg_cosh_eq_two_cosh hz 2]
    have hcongr : (∫ s in Set.Ioi (0 : ℝ), Real.cosh (2 * s) * Real.exp (-z * Real.cosh s)) =
        ∫ s in Set.Ioi (0 : ℝ), (2 * (Real.cosh s ^ 2 * Real.exp (-z * Real.cosh s)) - Real.exp (-z * Real.cosh s)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ => by
        have hch := Real.cosh_two_mul s
        have hid := Real.cosh_sq_sub_sinh_sq s
        nlinarith [Real.exp_pos (-z * Real.cosh s)]
    have h0_int : Integrable (fun s : ℝ => Real.exp (-z * Real.cosh s)) (volume.restrict (Set.Ioi 0)) := by
      simpa only [pow_zero, one_mul] using (besselK0_cosh_pow_integrableOn 0 hz).integrable
    rw [hcongr, integral_sub ((besselK0_cosh_pow_integrableOn 2 hz).integrable.const_mul 2) h0_int, integral_const_mul]
    unfold besselK0Deriv2 besselK0; ring
  have hk1 : (∫ s : ℝ, Real.exp s * Real.exp (-z * Real.cosh s)) = -2 * besselK0Deriv1 z := by
    have h := integral_exp_mul_exp_neg_cosh_eq_two_cosh hz 1
    simp only [one_mul] at h; rw [h]; unfold besselK0Deriv1; ring
  rw [hsub2, hsub1, hk2, hk1]
  have hode := besselK0_exact_ode_and_ratio_sandwich.1 hz
  unfold besselKernelF0
  linear_combination 16 * Real.exp (u / 2) * z * hode

-- ============================================================================
-- SECTION 3: EVEN CHARACTER DECAY & SUMMATION / BESSEL TAIL HELPERS
-- ============================================================================

/-- Integrability, continuity, evenness, and double-exponential decay of `charPolyaKernel D χZ .even0`. -/
theorem charPolyaKernel_even_integrable_and_even {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (heven : χ.Even) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    (∀ u : ℝ, charPolyaKernel D χZ .even0 (-u) = charPolyaKernel D χZ .even0 u) ∧
    Continuous (charPolyaKernel D χZ .even0) ∧
    (∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u : ℝ, |charPolyaKernel D χZ .even0 u| ≤ M * Real.exp (-r * |u|)) ∧
    (∀ n : ℕ, Integrable (fun u : ℝ => u ^ (2 * n) * |charPolyaKernel D χZ .even0 u|)) ∧
    (∀ R : ℝ, Integrable (fun u : ℝ => Real.exp (R * |u|) * |charPolyaKernel D χZ .even0 u|)) := by
  have hev := charPolyaKernel_even hD2 hprim hinv hroot hlift (Or.inl ⟨rfl, heven⟩)
  have hprops := isRealCharLift_props hD2 hlift
  have hth := realParityTheta_continuousOn_and_exp_bound (by linarith : 1 ≤ D) hprops.2.2.1 .even0
  have hcont : Continuous (charPolyaKernel D χZ .even0) := by
    unfold charPolyaKernel
    exact (continuous_const.mul (hth.1.comp_continuous (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)) (fun u => Real.exp_pos _))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  have hexp_bd : ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u : ℝ, |charPolyaKernel D χZ .even0 u| ≤ M * Real.exp (-r * |u|) := fun r hr => by
    obtain ⟨M₀, hM₀, hdom⟩ := double_exp_dom_exp (c := Real.pi / (D : ℝ)) (by positivity) (1 / 2 + r)
    set C : ℝ := 2 * (2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2)
    have hC0 : 0 ≤ C := by positivity
    refine ⟨C * M₀, mul_nonneg hC0 hM₀, fun u => ?_⟩
    have hge : ∀ w : ℝ, 0 ≤ w → |charPolyaKernel D χZ .even0 w| ≤ C * M₀ * Real.exp (-r * w) := fun w hw => by
      have hev_w : |charPolyaKernel D χZ .even0 w| =
          2 * |realParityTheta D χZ .even0 (Real.exp (2 * w))| * Real.exp ((1 / 2 : ℝ) * w) := by
        unfold charPolyaKernel; rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
      rw [hev_w]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hth.2 (Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * w))) (by norm_num : (0 : ℝ) ≤ 2))
        (Real.exp_pos ((1 / 2 : ℝ) * w)).le
      have hexp_eq : C * Real.exp (-Real.pi * Real.exp (2 * w) / (D : ℝ)) * Real.exp ((1 / 2 : ℝ) * w) =
          C * (Real.exp ((1 / 2 + r) * w - Real.pi / (D : ℝ) * Real.exp (2 * w)) * Real.exp (-r * w)) := by
        rw [mul_assoc C, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      have hmul_c : 2 * |realParityTheta D χZ .even0 (Real.exp (2 * w))| * Real.exp ((1 / 2 : ℝ) * w) ≤
          C * Real.exp (-Real.pi * Real.exp (2 * w) / (D : ℝ)) * Real.exp ((1 / 2 : ℝ) * w) := by
        dsimp only [C]; linarith
      rw [hexp_eq] at hmul_c
      have h2 : M₀ * Real.exp (-w) ≤ M₀ := mul_le_of_le_one_right hM₀ (Real.exp_le_one_iff.mpr (by linarith))
      have hle_m : Real.exp ((1 / 2 + r) * w - Real.pi / (D : ℝ) * Real.exp (2 * w)) * Real.exp (-r * w) ≤
          M₀ * Real.exp (-r * w) := by
        have hs1 := mul_le_mul_of_nonneg_right (hdom w hw) (Real.exp_pos (-r * w)).le
        have hs2 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-r * w)).le
        exact hs1.trans hs2
      exact hmul_c.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hle_m hC0)
    rcases le_total 0 u with hu | hu
    · simpa [abs_of_nonneg hu] using hge u hu
    · rw [← hev u, abs_of_nonpos hu]; simpa [neg_mul] using hge (-u) (by linarith)
  have hmom_int : ∀ n : ℕ, Integrable (fun u : ℝ => u ^ (2 * n) * |charPolyaKernel D χZ .even0 u|) := fun n => by
    obtain ⟨M, _, hM⟩ := hexp_bd (2 * (n : ℝ) + 2) (by positivity)
    refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1)).const_mul (M * (Nat.factorial (2 * n) : ℝ))).mono'
      (((continuous_pow (2 * n)).mul hcont.abs).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (Even.pow_nonneg ⟨n, by ring⟩ u) (abs_nonneg _))]
    have hpoly : u ^ (2 * n) ≤ (Nat.factorial (2 * n) : ℝ) * Real.exp |u| := by
      rw [show u ^ (2 * n) = |u| ^ (2 * n) by rw [pow_mul, ← sq_abs u, ← pow_mul]]
      have hp := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) (2 * n)
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * n)))] at hp
      linarith
    have h1 : u ^ (2 * n) * |charPolyaKernel D χZ .even0 u| ≤
        ((Nat.factorial (2 * n) : ℝ) * Real.exp |u|) * (M * Real.exp (-(2 * (n : ℝ) + 2) * |u|)) :=
      mul_le_mul hpoly (hM u) (abs_nonneg _) (by positivity)
    have h2 : ((Nat.factorial (2 * n) : ℝ) * Real.exp |u|) * (M * Real.exp (-(2 * (n : ℝ) + 2) * |u|)) =
        (M * (Nat.factorial (2 * n) : ℝ)) * Real.exp (-(2 * (n : ℝ) + 1) * |u|) := by
      calc ((Nat.factorial (2 * n) : ℝ) * Real.exp |u|) * (M * Real.exp (-(2 * (n : ℝ) + 2) * |u|))
          = (M * (Nat.factorial (2 * n) : ℝ)) * (Real.exp |u| * Real.exp (-(2 * (n : ℝ) + 2) * |u|)) := by ring
        _ = (M * (Nat.factorial (2 * n) : ℝ)) * Real.exp (-(2 * (n : ℝ) + 1) * |u|) := by
            rw [← Real.exp_add]; congr 2; ring
    have h3 : Real.exp (-(2 * (n : ℝ) + 1) * |u|) ≤ Real.exp (-1 * |u|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg u])
    calc u ^ (2 * n) * |charPolyaKernel D χZ .even0 u| ≤ _ := h1
      _ = _ := h2
      _ ≤ (M * (Nat.factorial (2 * n) : ℝ)) * Real.exp (-1 * |u|) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hexp_int : ∀ R : ℝ, Integrable (fun u : ℝ => Real.exp (R * |u|) * |charPolyaKernel D χZ .even0 u|) := fun R => by
    obtain ⟨M, _, hM⟩ := hexp_bd (|R| + 1) (by positivity)
    refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1)).const_mul M).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hcont.abs).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    calc Real.exp (R * |u|) * |charPolyaKernel D χZ .even0 u|
        ≤ Real.exp (|R| * |u|) * (M * Real.exp (-(|R| + 1) * |u|)) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg u)))
            (hM u) (abs_nonneg _) (Real.exp_pos _).le
      _ = M * Real.exp (-1 * |u|) := by rw [mul_comm (Real.exp (|R| * |u|)), mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ⟨hev, hcont, hexp_bd, hmom_int, hexp_int⟩

theorem tsum_prod_eq_tsum_divisors_real' {g : ℕ × ℕ → ℝ}
    (hg : Summable (fun p : ℕ × ℕ => ‖g p‖)) :
    (∑' p : ℕ × ℕ, g p) =
      ∑' k : ℕ, ∑ d ∈ (k + 1).divisors, g (d - 1, (k + 1) / d - 1) := by
  let φ : (Σ k : ℕ, { d : ℕ // d ∈ (k + 1).divisors }) ≃ ℕ × ℕ :=
    { toFun := fun ⟨k, ⟨d, _⟩⟩ => (d - 1, (k + 1) / d - 1)
      invFun := fun p => ⟨(p.1 + 1) * (p.2 + 1) - 1, ⟨p.1 + 1,
        Nat.mem_divisors.mpr ⟨by rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; exact dvd_mul_right _ _,
          (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne'⟩⟩⟩
      left_inv := fun ⟨k, ⟨d, hd⟩⟩ => by
        have hdp : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos k)
        have hq0 : 0 < (k + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) (Nat.mem_divisors.mp hd).1) hdp
        have hmul : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        have h1 : (d - 1 + 1) * ((k + 1) / d - 1 + 1) - 1 = k := by
          rw [Nat.sub_add_cancel hdp, Nat.sub_add_cancel hq0, hmul, Nat.add_sub_cancel]
        refine Sigma.ext h1 ?_
        apply (Subtype.heq_iff_coe_eq (fun x => by dsimp only; rw [h1])).mpr
        exact Nat.sub_add_cancel hdp
      right_inv := fun ⟨m, n⟩ => by
        have hp : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        ext <;> simp [Nat.sub_add_cancel hp, Nat.mul_div_cancel_left _ (Nat.succ_pos _)] }
  have hσ : Summable (fun s => g (φ s)) := hg.of_norm.comp_injective φ.injective
  have hrew : (∑' s : (Σ k : ℕ, { d : ℕ // d ∈ (k + 1).divisors }), g (φ s)) =
      ∑' k : ℕ, ∑' d : { d : ℕ // d ∈ (k + 1).divisors }, g (φ ⟨k, d⟩) :=
    hσ.tsum_sigma' fun _ => Summable.of_finite
  rw [(φ.tsum_eq g).symm, hrew]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (k + 1).divisors (fun d => g (d - 1, (k + 1) / d - 1))

theorem sum_pow_even_exp_neg_sq_le (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      ((Nat.factorial j : ℝ) * 2 ^ (j + 1)) / t ^ (j + 1) := by
  have hlt : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo : Summable (fun n : ℕ => Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ))) := by
    have hbase := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-(t / 2)))
    refine hbase.congr fun n => ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hsum : (∑' n : ℕ, Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ))) ≤ 2 / t := by
    have hts : (∑' n : ℕ, Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ))) =
        Real.exp (-(t / 2)) / (1 - Real.exp (-(t / 2))) := by
      have h1 : (fun n : ℕ => Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ))) =
          fun n : ℕ => Real.exp (-(t / 2)) * (Real.exp (-(t / 2))) ^ n := by
        ext n; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]; ring
    rw [hts, div_le_div_iff₀ (sub_pos.mpr hlt) ht, Real.exp_neg]
    have hinv_pos : 0 ≤ (Real.exp (t / 2))⁻¹ := (inv_pos.mpr (Real.exp_pos _)).le
    have hm := mul_le_mul_of_nonneg_left (show 1 + t / 2 ≤ Real.exp (t / 2) by linarith [Real.add_one_le_exp (t / 2)]) hinv_pos
    have hid : (Real.exp (t / 2))⁻¹ * Real.exp (t / 2) = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    nlinarith [Real.exp_pos (-(t / 2))]
  have hb : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      ((Nat.factorial j : ℝ) * 2 ^ j / t ^ j) * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ)) := fun n => by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
    have hp := Real.pow_div_factorial_le_exp (t / 2 * ((n + 1 : ℕ) : ℝ)) (by positivity) j
    have hmul : ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ)) ≤
        (Nat.factorial j : ℝ) * 2 ^ j / t ^ j := by
      rw [show -(t / 2) * ((n + 1 : ℕ) : ℝ) = -(t / 2 * ((n + 1 : ℕ) : ℝ)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [div_le_iff₀ (by positivity), mul_pow] at hp
      calc ((n + 1 : ℕ) : ℝ) ^ j * t ^ j = ((t / 2) ^ j * ((n + 1 : ℕ) : ℝ) ^ j) * (2 : ℝ) ^ j := by
            rw [div_pow]; field_simp
        _ ≤ (Real.exp (t / 2 * ((n + 1 : ℕ) : ℝ)) * (Nat.factorial j : ℝ)) * (2 : ℝ) ^ j := by gcongr
        _ = (Nat.factorial j : ℝ) * 2 ^ j * Real.exp (t / 2 * ((n + 1 : ℕ) : ℝ)) := by ring
    have hexp : Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ)) * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ j)
    have h2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(t / 2) * ((n + 1 : ℕ) : ℝ))).le
    linarith [h1, h2, show ((n + 1 : ℕ) : ℝ) ^ j * (Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ)) *
      Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ))) =
      (((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ))) * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ)) by ring]
  have hsm := hgeo.mul_left ((Nat.factorial j : ℝ) * 2 ^ j / t ^ j)
  have hle := (Summable.of_nonneg_of_le (fun _ => by positivity) hb hsm).tsum_le_tsum hb hsm
  rw [tsum_mul_left] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [pow_succ, pow_succ]; ring))

theorem besselKernelF0_scale_abs_le {k z₀ : ℝ} (hk : 1 ≤ k) (hz : 0 < z₀) :
    |besselKernelF0 (k * z₀)| ≤
      k ^ 2 * Real.exp (-(k - 1) * z₀) * (z₀ ^ 2 * besselK0 z₀ + z₀ * (-besselK0Deriv1 z₀)) := by
  have hkz : 0 < k * z₀ := by positivity
  have hpos := besselK0_pos_and_derivs hkz
  have hK0_bd : besselK0 (k * z₀) ≤ Real.exp (-(k - 1) * z₀) * besselK0 z₀ :=
    (besselK0_scale_ratio_bounds hk hz).1
  have hK1_bd : -besselK0Deriv1 (k * z₀) ≤ Real.exp (-(k - 1) * z₀) * (-besselK0Deriv1 z₀) := by
    unfold besselK0Deriv1
    rw [neg_neg, neg_neg, ← integral_const_mul]
    have h1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-(k * z₀) * Real.cosh t)) (Set.Ioi 0) volume := by
      simpa only [pow_one] using besselK0_cosh_pow_integrableOn 1 hkz
    have h2 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-z₀ * Real.cosh t)) (Set.Ioi 0) volume := by
      simpa only [pow_one] using besselK0_cosh_pow_integrableOn 1 hz
    refine setIntegral_mono_on h1 (h2.const_mul _) measurableSet_Ioi fun t _ => ?_
    have hch : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hm := mul_le_mul_of_nonneg_left hch (by nlinarith : 0 ≤ (k - 1) * z₀)
    have hexp : Real.exp (-(k * z₀) * Real.cosh t) ≤ Real.exp (-(k - 1) * z₀) * Real.exp (-z₀ * Real.cosh t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.cosh t * Real.exp (-(k * z₀) * Real.cosh t)
        ≤ Real.cosh t * (Real.exp (-(k - 1) * z₀) * Real.exp (-z₀ * Real.cosh t)) :=
          mul_le_mul_of_nonneg_left hexp (Real.cosh_pos t).le
      _ = Real.exp (-(k - 1) * z₀) * (Real.cosh t * Real.exp (-z₀ * Real.cosh t)) := by ring
  unfold besselKernelF0
  have htri : |(k * z₀) ^ 2 * besselK0 (k * z₀) + (k * z₀) * besselK0Deriv1 (k * z₀)| ≤
      (k * z₀) ^ 2 * besselK0 (k * z₀) + (k * z₀) * (-besselK0Deriv1 (k * z₀)) := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hpos.1.le), abs_mul, abs_of_pos hkz, abs_of_neg hpos.2.1]
  refine htri.trans ?_
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hm1 : (k * z₀) ^ 2 * besselK0 (k * z₀) ≤ k ^ 2 * z₀ ^ 2 * (Real.exp (-(k - 1) * z₀) * besselK0 z₀) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hK0_bd (by positivity)
  have hm2 : (k * z₀) * (-besselK0Deriv1 (k * z₀)) ≤ k ^ 2 * (z₀ * (-besselK0Deriv1 (k * z₀))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hk2 (by linarith [hpos.2.1, mul_nonneg hz.le (neg_nonneg.mpr hpos.2.1.le)])
  have hm3 : k ^ 2 * (z₀ * (-besselK0Deriv1 (k * z₀))) ≤
      k ^ 2 * (z₀ * (Real.exp (-(k - 1) * z₀) * (-besselK0Deriv1 z₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1_bd hz.le) (sq_nonneg k)
  linarith

theorem pow_mul_exp_neg_le_const (j : ℕ) {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    y ^ j * Real.exp (-a * y) ≤ (Nat.factorial j : ℝ) / a ^ j := by
  have hp := Real.pow_div_factorial_le_exp (a * y) (by positivity) j
  rw [show -a * y = -(a * y) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at hp
  linarith [hp]

end

#print axioms realQuadSeamW1_ge_one
#print axioms besselKernelF0_derivs_and_pos_bounds
#print axioms single_even_dedekind_conv
#print axioms charPolyaKernel_even_integrable_and_even

end ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers
