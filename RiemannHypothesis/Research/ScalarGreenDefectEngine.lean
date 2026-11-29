module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ScalarGreenDefectEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators

@[expose] public section

/-!
# `GRH60a.3` — Scalar Green Defect & Upper-Half-Plane Blaschke Real-Zero Equivalence

Formalizes `greenDefect F := (1 / π) ∫ log ‖F x‖ / ((x - 1)^2 + 1) dx - log ‖F (1 + I)‖`
via the exact stereographic Cayley transform `x = 1 + tan (θ / 2)` (`Mathlib.MeasureTheory.Function.JacobianOneDim`
+ `Mathlib.Analysis.Complex.JensenFormula`), proving the Blaschke upper-half-plane identity
`greenDefect F = ∑_{ρ ∈ Z} (1/2) log (1 + 4 Im ρ / normSq (1 + I - ρ)) ≥ 0` and the equivalence
`greenDefect F = 0 ↔ ∀ ρ ∈ Z, ρ.im ≤ 0` (hence all zeros real under reflection).
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Scalar Green defect `D(F) = (1/π) ∫ log ‖F x‖ / ((x - 1)^2 + 1) dx - log ‖F (1 + I)‖`
    measuring upper-half-plane zeros relative to the Poisson reference point `1 + I`. -/
noncomputable def greenDefect (F : ℂ → ℂ) : ℝ :=
  (1 / Real.pi) * (∫ x : ℝ, Real.log ‖F (x : ℂ)‖ / ((x - 1) ^ 2 + 1)) -
    Real.log ‖F (1 + Complex.I)‖

/-- Nonnegative Blaschke half-plane term `(1/2) log (1 + 4 Im ρ / ‖1 + I - ρ‖^2)` when `Im ρ > 0`. -/
noncomputable def uhpBlaschkeTerm (ρ : ℂ) : ℝ :=
  if 0 < ρ.im then
    (1 / 2 : ℝ) * Real.log (1 + 4 * ρ.im / Complex.normSq (1 + Complex.I - ρ))
  else 0

-- ============================================================================
-- SECTION 2: STEREOGRAPHIC CAYLEY CHANGE OF VARIABLES & GREEN DEFECT IDENTITY
-- ============================================================================

private noncomputable def cayleyGreenMap (ζ : ℂ) : ℂ :=
  1 + Complex.I * ((1 - ζ) / (1 + ζ))

private lemma cayleyGreenMap_circleMap_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    1 + circleMap 0 1 θ ≠ 0 ∧
    cayleyGreenMap (circleMap 0 1 θ) = ((1 + Real.tan (θ / 2) : ℝ) : ℂ) := by
  have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
  have hcos_ne : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  set w : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  set w_inv : ℂ := Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))
  have hw_mul : w * w_inv = 1 := by
    dsimp only [w, w_inv]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hw2 : circleMap 0 1 θ = w * w := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hw_re_im : w = (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    dsimp only [w]; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hwi_re_im : w_inv = (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    dsimp only [w_inv]; rw [neg_mul_eq_neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have h1p_eq : 1 + w * w = w * (2 * (Real.cos (θ / 2) : ℂ)) := by
    calc 1 + w * w = w * w_inv + w * w := by rw [hw_mul]
      _ = w * (w_inv + w) := by ring
      _ = w * (2 * (Real.cos (θ / 2) : ℂ)) := by rw [hw_re_im, hwi_re_im]; ring
  have h1m_eq : 1 - w * w = w * (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    calc 1 - w * w = w * w_inv - w * w := by rw [hw_mul]
      _ = w * (w_inv - w) := by ring
      _ = w * (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by rw [hw_re_im, hwi_re_im]; ring
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hden_ne : 1 + circleMap 0 1 θ ≠ 0 := by
    rw [hw2, h1p_eq]; exact mul_ne_zero hw_ne (mul_ne_zero two_ne_zero hcos_ne)
  refine ⟨hden_ne, ?_⟩
  unfold cayleyGreenMap
  rw [hw2, h1m_eq, h1p_eq, mul_div_mul_left _ _ hw_ne,
    show (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) / (2 * (Real.cos (θ / 2) : ℂ)) =
      -Complex.I * (Real.tan (θ / 2) : ℂ) by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]; field_simp [hcos_ne]]
  calc 1 + Complex.I * (-Complex.I * (Real.tan (θ / 2) : ℂ))
      = 1 - (Complex.I * Complex.I) * (Real.tan (θ / 2) : ℂ) := by ring
    _ = ((1 + Real.tan (θ / 2) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring

private lemma real_integral_poisson_iff_circleAverage {g : ℝ → ℝ}
    (hc : CircleIntegrable (fun ζ => g (cayleyGreenMap ζ).re) 0 1) :
    Integrable (fun x : ℝ => g x / ((x - 1) ^ 2 + 1)) volume ∧
    (1 / Real.pi) * (∫ x : ℝ, g x / ((x - 1) ^ 2 + 1)) =
      Real.circleAverage (fun ζ => g (cayleyGreenMap ζ).re) 0 1 := by
  let φ : ℝ → ℝ := fun θ => 1 + Real.tan (θ / 2)
  let φ' : ℝ → ℝ := fun θ => (1 / 2 : ℝ) * (Real.cos (θ / 2) ^ 2)⁻¹
  let s : Set ℝ := Set.Ioo (-Real.pi) Real.pi
  have hs_meas : MeasurableSet s := measurableSet_Ioo
  have hφ_deriv : ∀ θ ∈ s, HasDerivWithinAt φ (φ' θ) s θ := fun θ hθ => by
    have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have ht := (Real.hasDerivAt_tan_of_mem_Ioo hhalf).comp θ ((hasDerivAt_id θ).div_const 2)
    exact (((hasDerivAt_const θ (1 : ℝ)).add ht).hasDerivWithinAt).congr_deriv (by dsimp only [φ']; ring)
  have hφ_inj : Set.InjOn φ s := fun θ₁ h₁ θ₂ h₂ heq => by
    have h1 : θ₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    have h2 : θ₂ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have harc := congrArg Real.arctan (by linarith [heq] : Real.tan (θ₁ / 2) = Real.tan (θ₂ / 2))
    rw [Real.arctan_tan h1.1 h1.2, Real.arctan_tan h2.1 h2.2] at harc
    linarith
  have hφ_img : φ '' s = Set.univ := by
    ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨2 * Real.arctan (x - 1), ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x - 1)],
      by linarith [Real.arctan_lt_pi_div_two (x - 1)]⟩, ?_⟩
    dsimp only [φ]; rw [mul_div_cancel_left₀ _ (by norm_num), Real.tan_arctan]; ring
  have hφ'_eq : ∀ θ ∈ s, |φ' θ| * (g (φ θ) / ((φ θ - 1) ^ 2 + 1)) = (1 / 2 : ℝ) * g (φ θ) := fun θ hθ => by
    have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
    have hφ'_pos : 0 < φ' θ := by dsimp only [φ']; positivity
    have htan_id : (φ θ - 1) ^ 2 + 1 = (Real.cos (θ / 2) ^ 2)⁻¹ := by
      dsimp only [φ]; rw [add_sub_cancel_left, add_comm, ← Real.inv_one_add_tan_sq hcos_pos.ne', inv_inv]
    rw [abs_of_pos hφ'_pos]
    dsimp only [φ']; rw [htan_id]
    have hinv_ne : (Real.cos (θ / 2) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hcos_pos.ne')
    field_simp [hinv_ne]
  have hper : Function.Periodic (fun θ => g (cayleyGreenMap (circleMap 0 1 θ)).re) (2 * Real.pi) :=
    fun θ => by dsimp only; rw [periodic_circleMap 0 1 θ]
  have hint_pi : IntervalIntegrable (fun θ => g (cayleyGreenMap (circleMap 0 1 θ)).re) volume (-Real.pi) Real.pi :=
    hper.intervalIntegrable₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') hc (-Real.pi) Real.pi
  have hne_pi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := ae_iff.mpr (by simp)
  have hint_pi_half : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * g (φ θ)) volume (-Real.pi) Real.pi := by
    refine (hint_pi.const_mul (1 / 2 : ℝ)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hne_pi] with θ hne hmem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
    rw [(cayleyGreenMap_circleMap_eq ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).2, Complex.ofReal_re]
  have h_on_s : IntegrableOn (fun θ => |φ' θ| • (g (φ θ) / ((φ θ - 1) ^ 2 + 1))) s := by
    have h1 : IntegrableOn (fun θ => (1 / 2 : ℝ) * g (φ θ)) (Set.Ioc (-Real.pi) Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hint_pi_half
    refine (h1.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun θ hθ => ?_) hs_meas
    rw [smul_eq_mul, hφ'_eq θ hθ]
  have hint_univ : Integrable (fun x : ℝ => g x / ((x - 1) ^ 2 + 1)) volume := by
    rw [← integrableOn_univ, ← hφ_img]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul hs_meas hφ_deriv hφ_inj _).mpr h_on_s
  have heq_int : ∫ x : ℝ, g x / ((x - 1) ^ 2 + 1) =
      (1 / 2 : ℝ) * ∫ θ in (-Real.pi)..Real.pi, g (cayleyGreenMap (circleMap 0 1 θ)).re := by
    rw [← setIntegral_univ, ← hφ_img, integral_image_eq_integral_abs_deriv_smul hs_meas hφ_deriv hφ_inj,
      setIntegral_congr_fun hs_meas (fun θ hθ => by rw [smul_eq_mul, hφ'_eq θ hθ]),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_pi] with θ hne hmem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
    rw [(cayleyGreenMap_circleMap_eq ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).2, Complex.ofReal_re]
  have hper_int : ∫ θ in (-Real.pi)..Real.pi, g (cayleyGreenMap (circleMap 0 1 θ)).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (cayleyGreenMap (circleMap 0 1 θ)).re := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
    exact h
  refine ⟨hint_univ, ?_⟩
  rw [heq_int, hper_int]
  unfold Real.circleAverage
  rw [smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

private lemma uhp_normSq_diff (ρ : ℂ) :
    Complex.normSq (1 - Complex.I - ρ) - Complex.normSq (1 + Complex.I - ρ) = 4 * ρ.im := by
  have h1 : (1 - Complex.I - ρ).re = 1 - ρ.re ∧ (1 - Complex.I - ρ).im = -1 - ρ.im := by simp
  have h2 : (1 + Complex.I - ρ).re = 1 - ρ.re ∧ (1 + Complex.I - ρ).im = 1 - ρ.im := by simp
  rw [Complex.normSq_apply, Complex.normSq_apply, h1.1, h1.2, h2.1, h2.2]
  ring

private lemma greenDefect_linear_factor {ρ : ℂ} (hρ : ρ ≠ 1 + Complex.I) :
    Integrable (fun x : ℝ => Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) volume ∧
    greenDefect (fun z => z - ρ) = uhpBlaschkeTerm ρ := by
  let A : ℂ := 1 + Complex.I - ρ
  let B : ℂ := 1 - Complex.I - ρ
  have hA_ne : A ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hA_pos : 0 < Complex.normSq A := Complex.normSq_pos.mpr hA_ne
  have hcircle_congr : ∀ᶠ ζ : ℂ in codiscreteWithin (sphere 0 1),
      Real.log ‖((cayleyGreenMap ζ).re : ℂ) - ρ‖ =
        Real.log ‖A + B * ζ‖ - Real.log ‖ζ - (-1 : ℂ)‖ := by
    have hcod_bad : ({-1, -A / B} : Set ℂ)ᶜ ∈ codiscreteWithin (sphere (0 : ℂ) 1) :=
      compl_finite_mem_codiscreteWithin (Set.toFinite _)
    filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) 1),
      compl_singleton_mem_codiscreteWithin (s := sphere (0 : ℂ) 1) (-1 : ℂ),
      hcod_bad] with ζ hζ_sph hζ_m1 hζ_bad
    have h1ζ : 1 + ζ ≠ 0 := fun h0 => hζ_m1 (by simp only [Set.mem_singleton_iff]; linear_combination h0)
    have hreal : ((cayleyGreenMap ζ).re : ℂ) = cayleyGreenMap ζ := by
      have hz1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_sph
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hz1]; exact zero_lt_one)
      have hc : starRingEnd ℂ ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_right (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num)
      have hconj : starRingEnd ℂ (cayleyGreenMap ζ) = cayleyGreenMap ζ := by
        unfold cayleyGreenMap
        rw [map_add, map_one, map_mul, Complex.conj_I, map_div₀, map_sub, map_add, map_one, hc]
        have h1m : 1 - ζ⁻¹ = (ζ - 1) / ζ := by field_simp [hζ0]
        have h1p : 1 + ζ⁻¹ = (ζ + 1) / ζ := by field_simp [hζ0]
        rw [h1m, h1p, div_div_div_cancel_right₀ hζ0,
          show ζ - 1 = -(1 - ζ) by ring, show ζ + 1 = 1 + ζ by ring, neg_div]
        ring
      exact Complex.conj_eq_iff_re.mp hconj
    rw [hreal, show cayleyGreenMap ζ - ρ = (A + B * ζ) / (1 + ζ) by
      unfold cayleyGreenMap; dsimp only [A, B]; field_simp [h1ζ]; ring, norm_div]
    have hnum0 : A + B * ζ ≠ 0 := by
      intro h0
      by_cases hB0 : B = 0
      · rw [hB0, zero_mul, add_zero] at h0; exact hA_ne h0
      · apply hζ_bad; right; apply eq_div_of_mul_eq hB0; linear_combination h0
    rw [Real.log_div (norm_ne_zero_iff.mpr hnum0) (norm_ne_zero_iff.mpr h1ζ), show 1 + ζ = ζ - (-1 : ℂ) by ring]
  have hci_den : CircleIntegrable (fun ζ : ℂ => Real.log ‖ζ - (-1 : ℂ)‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  have hcongr_AB : B ≠ 0 → ∀ᶠ ζ : ℂ in codiscreteWithin (sphere (0 : ℂ) |1|),
      Real.log ‖A + B * ζ‖ = Real.log ‖B‖ + Real.log ‖ζ - (-A / B)‖ := fun hB0 => by
    filter_upwards [compl_singleton_mem_codiscreteWithin (s := sphere (0 : ℂ) |1|) (-A / B)] with ζ hζ
    have hne : ζ - (-A / B) ≠ 0 := sub_ne_zero.mpr (by simpa using hζ)
    rw [show A + B * ζ = B * (ζ - (-A / B)) by field_simp [hB0]; ring,
      norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hB0) (norm_ne_zero_iff.mpr hne)]
  have hci_num : CircleIntegrable (fun ζ : ℂ => Real.log ‖A + B * ζ‖) 0 1 := by
    by_cases hB0 : B = 0
    · simp only [hB0, zero_mul, add_zero]; exact circleIntegrable_const _ 0 1
    · exact ((circleIntegrable_const _ 0 1).add (circleIntegrable_log_norm_sub_const 1)).congr_codiscreteWithin
        ((hcongr_AB hB0).mono fun _ h => h.symm)
  have hcircle_congr_abs : (fun ζ : ℂ => Real.log ‖((cayleyGreenMap ζ).re : ℂ) - ρ‖)
      =ᶠ[codiscreteWithin (sphere (0 : ℂ) |1|)]
        fun ζ => Real.log ‖A + B * ζ‖ - Real.log ‖ζ - (-1 : ℂ)‖ := by
    rw [abs_one]
    exact hcircle_congr
  have hci_lhs : CircleIntegrable (fun ζ : ℂ => Real.log ‖((cayleyGreenMap ζ).re : ℂ) - ρ‖) 0 1 :=
    (hci_num.sub hci_den).congr_codiscreteWithin
      (show ((fun ζ : ℂ => Real.log ‖A + B * ζ‖) - fun ζ => Real.log ‖ζ - (-1 : ℂ)‖)
          =ᶠ[codiscreteWithin (sphere 0 |1|)] fun ζ => Real.log ‖((cayleyGreenMap ζ).re : ℂ) - ρ‖ by
        filter_upwards [hcircle_congr_abs] with ζ hζ
        exact hζ.symm)
  have hreal := real_integral_poisson_iff_circleAverage (g := fun x : ℝ => Real.log ‖(x : ℂ) - ρ‖) hci_lhs
  have hca_eq : Real.circleAverage (fun ζ : ℂ => Real.log ‖((cayleyGreenMap ζ).re : ℂ) - ρ‖) 0 1 =
      Real.circleAverage (fun ζ : ℂ => Real.log ‖A + B * ζ‖) 0 1 -
      Real.circleAverage (fun ζ : ℂ => Real.log ‖ζ - (-1 : ℂ)‖) 0 1 := by
    rw [Real.circleAverage_congr_codiscreteWithin (f₁ := fun ζ => Real.log ‖((cayleyGreenMap ζ).re : ℂ) - ρ‖)
      (f₂ := fun ζ => Real.log ‖A + B * ζ‖ - Real.log ‖ζ - (-1 : ℂ)‖)
      hcircle_congr_abs one_ne_zero]
    exact Real.circleAverage_sub hci_num hci_den
  have hnum_val : Real.circleAverage (fun ζ : ℂ => Real.log ‖A + B * ζ‖) 0 1 =
      if 0 < ρ.im then Real.log ‖B‖ else Real.log ‖A‖ := by
    by_cases hB0 : B = 0
    · have him : ρ.im = -1 := by
        have h := congrArg Complex.im (sub_eq_zero.mp hB0); simp at h; linarith
      simp [hB0, show ¬ 0 < ρ.im by linarith, Real.circleAverage_const]
    · rw [Real.circleAverage_congr_codiscreteWithin (f₁ := fun ζ => Real.log ‖A + B * ζ‖)
          (f₂ := fun ζ => Real.log ‖B‖ + Real.log ‖ζ - (-A / B)‖)
          (show (fun ζ : ℂ => Real.log ‖A + B * ζ‖)
              =ᶠ[codiscreteWithin (sphere 0 |1|)] fun ζ => Real.log ‖B‖ + Real.log ‖ζ - (-A / B)‖ from
            hcongr_AB hB0) one_ne_zero,
        show (fun ζ : ℂ => Real.log ‖B‖ + Real.log ‖ζ - (-A / B)‖) =
          (fun _ => Real.log ‖B‖) + (fun ζ => Real.log ‖ζ - (-A / B)‖) from rfl,
        Real.circleAverage_add (circleIntegrable_const _ 0 1) (circleIntegrable_log_norm_sub_const 1),
        Real.circleAverage_const, circleAverage_log_norm_sub_const_eq_posLog]
      have hdiff_ns : Complex.normSq B - Complex.normSq A = 4 * ρ.im := uhp_normSq_diff ρ
      by_cases him : 0 < ρ.im
      · have hAB_le : ‖-A / B‖ ≤ 1 := by
          rw [norm_div, norm_neg, div_le_one (norm_pos_iff.mpr hB0)]
          have hsq : Complex.normSq A ≤ Complex.normSq B := by linarith
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
          nlinarith [norm_nonneg A, norm_nonneg B]
        have hposlog : Real.posLog ‖-A / B‖ = 0 :=
          (Real.posLog_eq_zero_iff ‖-A / B‖).mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hAB_le)
        split_ifs
        rw [hposlog, add_zero]
      · have hBA_le : ‖B‖ ≤ ‖A‖ := by
          have hsq : Complex.normSq B ≤ Complex.normSq A := by linarith [not_lt.mp him]
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
          nlinarith [norm_nonneg A, norm_nonneg B]
        have h1lt : 1 ≤ ‖-A / B‖ := by
          rw [norm_div, norm_neg, one_le_div (norm_pos_iff.mpr hB0)]; exact hBA_le
        have hposlog : Real.posLog ‖-A / B‖ = Real.log ‖-A / B‖ :=
          Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1lt)
        split_ifs
        rw [hposlog, norm_div, norm_neg,
          Real.log_div (norm_ne_zero_iff.mpr hA_ne) (norm_ne_zero_iff.mpr hB0)]
        ring
  refine ⟨hreal.1, ?_⟩
  unfold greenDefect uhpBlaschkeTerm
  rw [hreal.2, hca_eq, circleAverage_log_norm_sub_const₁ (by simp), sub_zero, hnum_val,
    show (1 + Complex.I - ρ : ℂ) = A from rfl]
  split_ifs with him
  · have hB_ns : Complex.normSq B = Complex.normSq A + 4 * ρ.im := by linarith [uhp_normSq_diff ρ]
    have hB_pos : 0 < Complex.normSq B := by linarith
    have hnormB : Real.log ‖B‖ = (1 / 2 : ℝ) * Real.log (Complex.normSq B) := by
      rw [Complex.norm_def, Real.log_sqrt hB_pos.le]; ring
    have hnormA : Real.log ‖A‖ = (1 / 2 : ℝ) * Real.log (Complex.normSq A) := by
      rw [Complex.norm_def, Real.log_sqrt hA_pos.le]; ring
    rw [hnormB, hnormA, ← mul_sub, ← Real.log_div hB_pos.ne' hA_pos.ne', hB_ns, add_div, div_self hA_pos.ne']
  · dsimp only [A]; simp

/-- **`GRH60a.3` (Scalar Green Defect Equivalence `D(F) = 0 ↔` Upper-Half-Plane Zeros Absent):**
    1. Every linear factor `z ↦ z - ρ` (`ρ ≠ 1 + I`) has exact Green defect `uhpBlaschkeTerm ρ ≥ 0`,
       which vanishes iff `ρ.im ≤ 0`;
    2. Every nonzero constant `c ≠ 0` has `greenDefect (fun _ => c) = 0`;
    3. For any finite product `F(z) = G(z) * ∏ ρ ∈ Z, (z - ρ)` (`1 + I ∉ Z`, `greenDefect G = 0`),
       `greenDefect F = ∑ ρ ∈ Z, uhpBlaschkeTerm ρ ≥ 0`, and `greenDefect F = 0 ↔ ∀ ρ ∈ Z, ρ.im ≤ 0`
       (and when `Z` is conjugation-closed, `greenDefect F = 0 ↔ ∀ ρ ∈ Z, ρ.im = 0`). -/
theorem scalarGreenDefect_blaschke_identity_and_real_zeros_iff :
    (∀ {ρ : ℂ}, ρ ≠ 1 + Complex.I →
      Integrable (fun x : ℝ => Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) volume ∧
      greenDefect (fun z => z - ρ) = uhpBlaschkeTerm ρ ∧
      0 ≤ uhpBlaschkeTerm ρ ∧
      (uhpBlaschkeTerm ρ = 0 ↔ ρ.im ≤ 0)) ∧
    (∀ {c : ℂ}, c ≠ 0 →
      Integrable (fun x : ℝ => Real.log ‖c‖ / ((x - 1) ^ 2 + 1)) volume ∧
      greenDefect (fun _ => c) = 0) ∧
    (∀ (G : ℂ → ℂ) (Z : Finset ℂ),
      (1 + Complex.I ∉ Z) → G (1 + Complex.I) ≠ 0 →
      (∀ᵐ x : ℝ ∂volume, G (x : ℂ) ≠ 0) →
      Integrable (fun x : ℝ => Real.log ‖G (x : ℂ)‖ / ((x - 1) ^ 2 + 1)) volume →
      greenDefect G = 0 →
      let F : ℂ → ℂ := fun z => G z * ∏ ρ ∈ Z, (z - ρ)
      greenDefect F = ∑ ρ ∈ Z, uhpBlaschkeTerm ρ ∧
      0 ≤ greenDefect F ∧
      (greenDefect F = 0 ↔ ∀ ρ ∈ Z, ρ.im ≤ 0) ∧
      ((∀ ρ ∈ Z, starRingEnd ℂ ρ ∈ Z) → (greenDefect F = 0 ↔ ∀ ρ ∈ Z, ρ.im = 0))) := by
  have huhp : ∀ {ρ : ℂ}, ρ ≠ 1 + Complex.I →
      0 ≤ uhpBlaschkeTerm ρ ∧ (uhpBlaschkeTerm ρ = 0 ↔ ρ.im ≤ 0) := fun {ρ} hρ => by
    unfold uhpBlaschkeTerm
    have hns_pos : 0 < Complex.normSq (1 + Complex.I - ρ) := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hρ))
    split_ifs with him
    · have hgt1 : 1 < 1 + 4 * ρ.im / Complex.normSq (1 + Complex.I - ρ) := by
        linarith [div_pos (by linarith : 0 < 4 * ρ.im) hns_pos]
      have hpos : 0 < (1 / 2 : ℝ) * Real.log (1 + 4 * ρ.im / Complex.normSq (1 + Complex.I - ρ)) :=
        mul_pos (by norm_num) (Real.log_pos hgt1)
      exact ⟨hpos.le, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · exact ⟨le_rfl, ⟨fun _ => not_lt.mp him, fun _ => rfl⟩⟩
  have hconst : ∀ {c : ℂ}, c ≠ 0 →
      Integrable (fun x : ℝ => Real.log ‖c‖ / ((x - 1) ^ 2 + 1)) volume ∧
      greenDefect (fun _ => c) = 0 := fun {c} _ => by
    have hr := real_integral_poisson_iff_circleAverage (g := fun _ : ℝ => Real.log ‖c‖)
      (circleIntegrable_const (Real.log ‖c‖) 0 1)
    refine ⟨hr.1, ?_⟩
    unfold greenDefect; rw [hr.2, Real.circleAverage_const, sub_self]
  refine ⟨fun {ρ} hρ => ⟨(greenDefect_linear_factor hρ).1, (greenDefect_linear_factor hρ).2, huhp hρ⟩,
    hconst, fun G Z hZ_ne hG0 hG_ae hG_int hG_def => ?_⟩
  dsimp only
  have hZ_sub : ∀ ρ ∈ Z, ρ ≠ 1 + Complex.I := fun ρ hρ h => hZ_ne (by rw [← h]; exact hρ)
  have hsum_int : Integrable (fun x : ℝ => ∑ ρ ∈ Z, Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) volume :=
    integrable_finsetSum Z fun ρ hρ => (greenDefect_linear_factor (hZ_sub ρ hρ)).1
  have hae : (fun x : ℝ => Real.log ‖G (x : ℂ) * ∏ ρ ∈ Z, ((x : ℂ) - ρ)‖ / ((x - 1) ^ 2 + 1)) =ᵐ[volume]
      (fun x : ℝ => (Real.log ‖G (x : ℂ)‖ + ∑ ρ ∈ Z, Real.log ‖(x : ℂ) - ρ‖) / ((x - 1) ^ 2 + 1)) := by
    have hZ_null : volume ((fun z : ℂ => z.re) '' (Z : Set ℂ)) = 0 := (Z.finite_toSet.image _).measure_zero _
    have hnull : ∀ᶠ x : ℝ in ae volume, (∀ ρ ∈ Z, (x : ℂ) - ρ ≠ 0) := by
      refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) hZ_null)
      change ¬ ∀ ρ ∈ Z, (x : ℂ) - ρ ≠ 0 at hx
      push Not at hx
      rcases hx with ⟨ρ, hρ, h0⟩
      exact ⟨ρ, hρ, by dsimp only; rw [← sub_eq_zero.mp h0, Complex.ofReal_re]⟩
    filter_upwards [hnull, hG_ae] with x hx hGx
    rw [norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr hGx) (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      norm_ne_zero_iff.mpr (hx ρ hρ)), Real.log_prod fun ρ hρ => norm_ne_zero_iff.mpr (hx ρ hρ)]
  have hdef_eq : greenDefect (fun z => G z * ∏ ρ ∈ Z, (z - ρ)) = ∑ ρ ∈ Z, uhpBlaschkeTerm ρ := by
    unfold greenDefect
    rw [integral_congr_ae hae]
    have hsplit_int : (∫ x : ℝ, (Real.log ‖G (x : ℂ)‖ + ∑ ρ ∈ Z, Real.log ‖(x : ℂ) - ρ‖) / ((x - 1) ^ 2 + 1)) =
        (∫ x : ℝ, Real.log ‖G (x : ℂ)‖ / ((x - 1) ^ 2 + 1)) +
        ∑ ρ ∈ Z, ∫ x : ℝ, Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1) := by
      have hrw : (fun x : ℝ => (Real.log ‖G (x : ℂ)‖ + ∑ ρ ∈ Z, Real.log ‖(x : ℂ) - ρ‖) / ((x - 1) ^ 2 + 1)) =
          (fun x : ℝ => Real.log ‖G (x : ℂ)‖ / ((x - 1) ^ 2 + 1) +
            ∑ ρ ∈ Z, Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) := by
        ext x; rw [add_div, Finset.sum_div]
      rw [hrw, integral_add hG_int hsum_int,
        integral_finsetSum Z fun ρ hρ => (greenDefect_linear_factor (hZ_sub ρ hρ)).1]
    have hlog_1I : Real.log ‖G (1 + Complex.I) * ∏ ρ ∈ Z, (1 + Complex.I - ρ)‖ =
        Real.log ‖G (1 + Complex.I)‖ + ∑ ρ ∈ Z, Real.log ‖1 + Complex.I - ρ‖ := by
      rw [norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr hG0) (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hZ_sub ρ hρ h.symm)),
        Real.log_prod fun ρ hρ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hZ_sub ρ hρ h.symm)]
    rw [hsplit_int, hlog_1I, mul_add, Finset.mul_sum]
    calc (1 / Real.pi) * (∫ x : ℝ, Real.log ‖G (x : ℂ)‖ / ((x - 1) ^ 2 + 1)) +
          (∑ ρ ∈ Z, (1 / Real.pi) * ∫ x : ℝ, Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) -
          (Real.log ‖G (1 + Complex.I)‖ + ∑ ρ ∈ Z, Real.log ‖1 + Complex.I - ρ‖)
        = ((1 / Real.pi) * (∫ x : ℝ, Real.log ‖G (x : ℂ)‖ / ((x - 1) ^ 2 + 1)) -
            Real.log ‖G (1 + Complex.I)‖) +
          ((∑ ρ ∈ Z, (1 / Real.pi) * ∫ x : ℝ, Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) -
            ∑ ρ ∈ Z, Real.log ‖1 + Complex.I - ρ‖) := by ring
      _ = ((1 / Real.pi) * (∫ x : ℝ, Real.log ‖G (x : ℂ)‖ / ((x - 1) ^ 2 + 1)) -
            Real.log ‖G (1 + Complex.I)‖) +
          ∑ ρ ∈ Z, ((1 / Real.pi) * (∫ x : ℝ, Real.log ‖(x : ℂ) - ρ‖ / ((x - 1) ^ 2 + 1)) -
            Real.log ‖1 + Complex.I - ρ‖) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ ρ ∈ Z, uhpBlaschkeTerm ρ := by
          unfold greenDefect at hG_def
          rw [hG_def, zero_add]
          exact Finset.sum_congr rfl fun ρ hρ => (greenDefect_linear_factor (hZ_sub ρ hρ)).2
  have hnn : 0 ≤ greenDefect (fun z => G z * ∏ ρ ∈ Z, (z - ρ)) := by
    rw [hdef_eq]; exact Finset.sum_nonneg fun ρ hρ => (huhp (hZ_sub ρ hρ)).1
  have him_iff : greenDefect (fun z => G z * ∏ ρ ∈ Z, (z - ρ)) = 0 ↔ ∀ ρ ∈ Z, ρ.im ≤ 0 := by
    rw [hdef_eq, Finset.sum_eq_zero_iff_of_nonneg (fun ρ hρ => (huhp (hZ_sub ρ hρ)).1)]
    exact ⟨fun h ρ hρ => (huhp (hZ_sub ρ hρ)).2.mp (h ρ hρ),
      fun h ρ hρ => (huhp (hZ_sub ρ hρ)).2.mpr (h ρ hρ)⟩
  refine ⟨hdef_eq, hnn, him_iff, fun hsym => ?_⟩
  rw [him_iff]
  constructor
  · intro h ρ hρ
    have h1 := h ρ hρ
    have h2 := h (starRingEnd ℂ ρ) (hsym ρ hρ)
    rw [Complex.conj_im] at h2
    linarith
  · intro h ρ hρ; exact (h ρ hρ).le

end

#print axioms scalarGreenDefect_blaschke_identity_and_real_zeros_iff

end ExactFlickerTheorem.RiemannHypothesis.Research.ScalarGreenDefectEngine
