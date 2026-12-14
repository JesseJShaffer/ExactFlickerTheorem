module

public import RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ClockToThetaComplexAnchorBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine

/-!
# `#122` Complex-`A` Absorber Lift (`0 < Re(A)`, `CGA-GUARD-A4`) & Odd-Character Mellin Lift

1. **`thetaZeroWave` & `complexAnchorXiAbsorber` (`0 < A.re`):**
   Lifts `#122`'s fixed-`A = 1` Riemann absorber `completedXiAbsorber` across `{A : ℂ | 0 < A.re}`
   with exact `(s, A) ↔ (1 - s, 1 / A)` duality, `complexAnchorXiAbsorber s 1 = completedXiAbsorber (s*(1-s))`,
   `#085` disk coupling `-Λ_s / 4 = s(s - 1)/4` (`CGA-GUARD-A4`), Analytic-Identity-Theorem lift of
   real-ray invariance to all complex `0 < A.re`, `∂_A ≡ 0`, and global entirety in `s`.
2. **`complexParityThetaOdd` & `complexAnchorCharOddAbsorber` (`q ≥ 1`):**
   Complex-`A` generalization of `#122`'s odd parity theta kernel & Mellin absorber
   `completedCharAbsorber q χZ .odd1`, with `(s, A) ↔ (1 - s, 1 / A)` duality and `A = 1` match.
-/

/-- Weight-`1/2` Jacobi theta wave `θ₀(A) = jacobiTheta (I * A) - 1` (`0 < A.re`). -/
noncomputable def thetaZeroWave (A : ℂ) : ℂ :=
  jacobiTheta (Complex.I * A) - 1

/-- Complex-`A` `#122` cleared Riemann Xi absorber (`complexAnchorXiAbsorber s 1 = completedXiAbsorber (s*(1-s))`). -/
noncomputable def complexAnchorXiAbsorber (s A : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((1 - s) * A ^ (s / 2) + s * A ^ ((s - 1) / 2)) +
    (1 / 4 : ℂ) * s * (s - 1) *
      (A ^ (s / 2) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s / 2 - 1) * thetaZeroWave (A * (y : ℂ))) +
       A ^ ((s - 1) / 2) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((y : ℂ) / A)))

/-- Exact `(s, A) ↔ (1 - s, 1 / A)` duality for `complexAnchorXiAbsorber` (`0 < A.re`). -/
theorem complexAnchorXiAbsorber_duality (s : ℂ) {A : ℂ} (hA : 0 < A.re) :
    complexAnchorXiAbsorber (1 - s) (1 / A) = complexAnchorXiAbsorber s A := by
  unfold complexAnchorXiAbsorber
  have hAne : A ≠ 0 := rightHalfPlane_ne_zero hA
  rw [rightHalfPlane_inv_cpow hA ((1 - s) / 2), show -((1 - s) / 2) = (s - 1) / 2 by ring,
    show ((1 - s) - 1) / 2 = -s / 2 by ring, rightHalfPlane_inv_cpow hA (-s / 2),
    show -(-s / 2) = s / 2 by ring, sub_sub_cancel]
  have hmul : ∀ y : ℝ, (1 / A) * (y : ℂ) = (y : ℂ) / A := fun y => by rw [one_div_mul_eq_div]
  have hdiv : ∀ y : ℝ, (y : ℂ) / (1 / A) = A * (y : ℂ) := fun y => by field_simp [hAne]
  have hexp1 : (1 - s) / 2 - 1 = -s / 2 - 1 / 2 := by ring
  have hexp2 : -(1 - s) / 2 - 1 / 2 = s / 2 - 1 := by ring
  simp_rw [hmul, hdiv, hexp1, hexp2]; ring

/-- **`CGA-GUARD-A4`:** exact `#085` disk-`u` coupling with sign `-Λ_s / 4 = s(s - 1)/4`. -/
theorem complexAnchorXiAbsorber_disk_u_coupling (s : ℂ) :
    spectralAbsorberA (s - (1 / 2 : ℂ)) = s * (1 - s) ∧
    -spectralAbsorberA (s - (1 / 2 : ℂ)) / 4 = s * (s - 1) / 4 ∧
    (s ≠ 0 → 1 - mobiusUnitDiskU s = 1 / s ∧
      s * (s - 1) / 4 = mobiusUnitDiskU s / (4 * (1 - mobiusUnitDiskU s) ^ 2)) := by
  refine ⟨(spectralAbsorberA_critical_line_and_siegel_window s 0 0).1, ?_, fun hs => ?_⟩
  · rw [(spectralAbsorberA_critical_line_and_siegel_window s 0 0).1]; ring
  · have h1mu : 1 - mobiusUnitDiskU s = 1 / s := by
      unfold mobiusUnitDiskU; field_simp [hs]; ring
    refine ⟨h1mu, ?_⟩
    rw [h1mu]; unfold mobiusUnitDiskU; field_simp [hs]

private noncomputable def thetaHalfSeriesU (A : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)

private noncomputable def thetaHalfSeriesDerivU (A : ℂ) : ℂ :=
  ∑' n : ℕ, -((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
    Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)

theorem thetaZeroWave_hol_and_decay :
    ∃ W' : ℂ → ℂ,
      (∀ A : ℂ, 0 < A.re → HasDerivAt thetaZeroWave (W' A) A) ∧
      (∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
        ∀ A : ℂ, δ ≤ A.re → ‖thetaZeroWave A‖ ≤ M * Real.exp (-α * A.re) ∧
          ‖W' A‖ ≤ M * Real.exp (-α * A.re)) := by
  let W' : ℂ → ℂ := fun A => 2 * thetaHalfSeriesDerivU A
  have hW_eq : ∀ {A : ℂ}, 0 < A.re → thetaZeroWave A = 2 * thetaHalfSeriesU A := fun {A} hA => by
    unfold thetaZeroWave
    rw [jacobiTheta_eq_tsum_nat (by simp [hA]), add_sub_cancel_left]
    unfold thetaHalfSeriesU; congr 1
    refine tsum_congr fun n => congrArg Complex.exp ?_
    push_cast
    linear_combination ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * A) * Complex.I_sq
  have hterm_norm : ∀ (n : ℕ) {A : ℂ}, 0 < A.re →
      ‖Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)‖ =
        Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re)) := fun n A _ => by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]; ring_nf
  have hexp_split : ∀ (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {A : ℂ} (hA : δ ≤ A.re),
      Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re)) ≤
        Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ))) := fun n δ hδ A hA => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hA0 : 0 ≤ A.re := le_trans hδ.le hA
    have hm1_sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hm2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have h1 : (Real.pi / 2) * A.re ≤ (Real.pi / 2) * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re := by
      have ht := mul_le_mul_of_nonneg_right hm1_sq hA0; rw [one_mul] at ht
      calc (Real.pi / 2) * A.re ≤ (Real.pi / 2) * (((n + 1 : ℕ) : ℝ) ^ 2 * A.re) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by ring
    have h2 : (Real.pi / 2) * δ * ((n + 1 : ℕ) : ℝ) ≤ (Real.pi / 2) * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re := by
      have ht := mul_le_mul hA hm2 (by positivity) hA0
      calc (Real.pi / 2) * δ * ((n + 1 : ℕ) : ℝ) = (Real.pi / 2) * (δ * ((n + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (Real.pi / 2) * (A.re * ((n + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by ring
    linarith
  have hdecay_aux : ∀ (d : ℕ) {r : ℝ} (hr : 0 < r),
      Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * Real.exp (-(Real.pi / 2 * r * ((n + 1 : ℕ) : ℝ)))) := by
    intro d r hr
    have hs := summable_nat_pow_exp_neg_lin_engine d (z₀ := Real.pi / 2 * r) (by positivity)
    exact (hs.comp_injective Nat.succ_injective).congr fun n => by
      dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one]; ring_nf
  have hhol : ∀ A₀ : ℂ, 0 < A₀.re → HasDerivAt thetaZeroWave (W' A₀) A₀ := fun A₀ hA₀ => by
    set r : ℝ := A₀.re / 2
    have hr : 0 < r := half_pos hA₀
    have hball_re : ∀ A ∈ Metric.ball A₀ r, r ≤ A.re := fun A hA => by
      have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (A - A₀))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hA))
      rw [Complex.sub_re] at hd; dsimp only [r] at hd ⊢; linarith
    let u : ℕ → ℝ := fun n => Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-(Real.pi / 2 * r * ((n + 1 : ℕ) : ℝ)))
    have hu : Summable u := (hdecay_aux 2 hr).mul_left Real.pi |>.congr fun n => by dsimp only [u]; ring
    have hmaj0 : Summable (fun n : ℕ =>
        Real.exp (-(Real.pi / 2) * A₀.re) * Real.exp (-(Real.pi / 2 * A₀.re * ((n + 1 : ℕ) : ℝ)))) :=
      ((hdecay_aux 0 hA₀).mul_left (Real.exp (-(Real.pi / 2) * A₀.re))).congr fun n => by
        simp [pow_zero, one_mul]
    have hS0 : Summable (fun n : ℕ => Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A₀)) :=
      Summable.of_norm_bounded hmaj0 fun n => by
        rw [hterm_norm n hA₀]; exact hexp_split n hA₀ le_rfl
    have hd_S : HasDerivAt thetaHalfSeriesU (thetaHalfSeriesDerivU A₀) A₀ := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n A => Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A))
        (g' := fun n A => -((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A))
        hu Metric.isOpen_ball (convex_ball A₀ r).isPreconnected
        (fun n A _ => (((hasDerivAt_id' A).const_mul
          (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ))).cexp).congr_deriv (by simp [mul_comm]))
        (fun n A hA => by
          have hA_le := hball_re A hA
          have hA_pos : 0 < A.re := lt_of_lt_of_le hr hA_le
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            hterm_norm n hA_pos]
          have hle := hexp_split n hr hA_le
          have he1 : Real.exp (-(Real.pi / 2) * A.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
          calc Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re))
              ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 * Real.exp (-(Real.pi / 2 * r * ((n + 1 : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le)) (by positivity)
            _ = u n := by dsimp only [u]; ring)
        (Metric.mem_ball_self hr) hS0 (Metric.mem_ball_self hr)
    exact (hd_S.const_mul 2).congr_of_eventuallyEq ((isOpen_re_pos.eventually_mem hA₀).mono fun z hz => hW_eq hz)
  refine ⟨W', hhol, fun δ hδ => ?_⟩
  set C₀ : ℝ := 2 * ∑' n : ℕ, Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))
  set C₂ : ℝ := 2 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨max C₀ C₂, Real.pi / 2, by positivity, by positivity, fun A hA => ?_⟩
  have hA_pos : 0 < A.re := lt_of_lt_of_le hδ hA
  have hS_norm : ‖thetaHalfSeriesU A‖ ≤
      (∑' n : ℕ, Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) * Real.exp (-(Real.pi / 2) * A.re) := by
    have hmaj : Summable (fun n : ℕ =>
        Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) :=
      ((hdecay_aux 0 hδ).mul_left (Real.exp (-(Real.pi / 2) * A.re))).congr fun n => by simp [pow_zero, one_mul]
    have hle : ∀ n : ℕ, ‖Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)‖ ≤
        Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ))) := fun n => by
      rw [hterm_norm n hA_pos]; exact hexp_split n hδ hA
    have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle hsm hmaj).trans_eq ?_)
    rw [tsum_mul_left, mul_comm]
  have hS'_norm : ‖thetaHalfSeriesDerivU A‖ ≤
      (Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) *
        Real.exp (-(Real.pi / 2) * A.re) := by
    have hmaj : Summable (fun n : ℕ => (Real.pi * Real.exp (-(Real.pi / 2) * A.re)) *
        (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ))))) :=
      (hdecay_aux 2 hδ).mul_left _
    have hle : ∀ n : ℕ, ‖-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)‖ ≤
        (Real.pi * Real.exp (-(Real.pi / 2) * A.re)) *
          (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) := fun n => by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        hterm_norm n hA_pos]
      calc Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re))
          ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 *
              (Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hexp_split n hδ hA) (by positivity)
        _ = _ := by ring
    have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle hsm hmaj).trans_eq ?_)
    rw [tsum_mul_left]; ring
  refine ⟨?_, ?_⟩
  · rw [hW_eq hA_pos, norm_mul, Complex.norm_two]
    calc 2 * ‖thetaHalfSeriesU A‖
        ≤ C₀ * Real.exp (-(Real.pi / 2) * A.re) := by dsimp only [C₀]; linarith
      _ ≤ max C₀ C₂ * Real.exp (-(Real.pi / 2) * A.re) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · dsimp only [W']; rw [norm_mul, Complex.norm_two]
    calc 2 * ‖thetaHalfSeriesDerivU A‖
        ≤ C₂ * Real.exp (-(Real.pi / 2) * A.re) := by dsimp only [C₂]; linarith
      _ ≤ max C₀ C₂ * Real.exp (-(Real.pi / 2) * A.re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Exact agreement of `complexAnchorXiAbsorber s 1` with `#122` `completedXiAbsorber (s * (1 - s))`. -/
theorem complexAnchorXiAbsorber_one_eq_completedXi (s : ℂ) :
    complexAnchorXiAbsorber s 1 = completedXiAbsorber (s * (1 - s)) := by
  obtain ⟨W', hhol, hdec⟩ := thetaZeroWave_hol_and_decay
  have hint1 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((1 : ℂ) * (y : ℂ))) (Set.Ioi 1) :=
    integrable_W_branch hhol hdec (by norm_num : 0 < (1 : ℂ).re) (s / 2 - 1)
  have hint2 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((1 : ℂ) * (y : ℂ))) (Set.Ioi 1) :=
    integrable_W_branch hhol hdec (by norm_num : 0 < (1 : ℂ).re) (-s / 2 - 1 / 2)
  have hadd : (∫ y in Set.Ioi (1 : ℝ), ((y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((1 : ℂ) * (y : ℂ)) +
      (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((1 : ℂ) * (y : ℂ)))) =
      (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((1 : ℂ) * (y : ℂ))) +
      (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((1 : ℂ) * (y : ℂ))) :=
    integral_add hint1 hint2
  have hcongr : (∫ y in Set.Ioi (1 : ℝ),
      (parityThetaKernel 1 (fun _ => 1) .even0 y - 1) * ((y : ℂ) ^ (-(3 / 4 : ℂ))) *
        absorberCoshKernel (s * (1 - s)) ((1 / 2 : ℂ) * (Real.log y : ℂ))) =
      (1 / 2 : ℂ) * (∫ y in Set.Ioi (1 : ℝ),
        ((y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((1 : ℂ) * (y : ℂ)) +
         (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((1 : ℂ) * (y : ℂ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy1 : 1 < y := Set.mem_Ioi.mp hy
    have hy0 : 0 < y := by linarith
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    rw [parityThetaKernel_principal_eq_jacobiTheta hy0,
      show jacobiTheta (Complex.I * (y : ℂ)) - 1 = thetaZeroWave ((1 : ℂ) * (y : ℂ)) by
        unfold thetaZeroWave; simp only [one_mul],
      ← (spectralAbsorberA_critical_line_and_siegel_window s 0 0).1, absorberCoshKernel_eq_cosh,
      Complex.cosh]
    have hexp_pos : Complex.exp ((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log y : ℂ))) =
        (y : ℂ) ^ (s / 2 - 1 / 4) := by
      rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy0.le]; congr 1; ring
    have hexp_neg : Complex.exp (-((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log y : ℂ)))) =
        (y : ℂ) ^ (-s / 2 + 1 / 4) := by
      rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy0.le]; congr 1; ring
    rw [hexp_pos, hexp_neg]
    have hpow1 : (y : ℂ) ^ (-(3 / 4 : ℂ)) * (y : ℂ) ^ (s / 2 - 1 / 4) = (y : ℂ) ^ (s / 2 - 1) := by
      rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
    have hpow2 : (y : ℂ) ^ (-(3 / 4 : ℂ)) * (y : ℂ) ^ (-s / 2 + 1 / 4) = (y : ℂ) ^ (-s / 2 - 1 / 2) := by
      rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
    calc thetaZeroWave ((1 : ℂ) * (y : ℂ)) * (y : ℂ) ^ (-(3 / 4 : ℂ)) *
          (((y : ℂ) ^ (s / 2 - 1 / 4) + (y : ℂ) ^ (-s / 2 + 1 / 4)) / 2)
        = (1 / 2 : ℂ) * (((y : ℂ) ^ (-(3 / 4 : ℂ)) * (y : ℂ) ^ (s / 2 - 1 / 4) +
            (y : ℂ) ^ (-(3 / 4 : ℂ)) * (y : ℂ) ^ (-s / 2 + 1 / 4)) * thetaZeroWave ((1 : ℂ) * (y : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * ((y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((1 : ℂ) * (y : ℂ)) +
            (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((1 : ℂ) * (y : ℂ))) := by rw [hpow1, hpow2]; ring
  unfold complexAnchorXiAbsorber completedXiAbsorber
  simp only [Complex.one_cpow, one_mul, div_one]
  rw [hcongr, hadd]
  ring

private lemma thetaZeroWave_real_ray_involution {t : ℝ} (ht : 0 < t) :
    thetaZeroWave (1 / (t : ℂ)) = (t : ℂ) ^ (1 / 2 : ℂ) * thetaZeroWave (t : ℂ) +
      ((t : ℂ) ^ (1 / 2 : ℂ) - 1) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  let τ : UpperHalfPlane := ⟨Complex.I * (t : ℂ), him⟩
  have hS := jacobiTheta_S_smul τ
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hS_arg : (↑(ModularGroup.S • τ) : ℂ) = Complex.I * (1 / (t : ℂ)) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    have hτ : (τ : ℂ) = Complex.I * (t : ℂ) := rfl
    rw [hτ]; field_simp [htc, Complex.I_ne_zero]; rw [Complex.I_sq]
  have hfac : (-Complex.I * (τ : ℂ)) = (t : ℂ) := by
    change -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ)
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  unfold thetaZeroWave
  rw [← hS_arg, hS, hfac]; ring

/-- **`#122` Complex-`A` Anchor Theorem (`0 < A.re`):** global holomorphy on `{0 < A.re}`,
    `complexAnchorXiAbsorber s A = complexAnchorXiAbsorber s 1`, `∂_A ≡ 0`, and entirety in `s`. -/
theorem complexAnchorXiAbsorber_invariance_and_deriv_zero :
    (∀ s : ℂ, DifferentiableOn ℂ (complexAnchorXiAbsorber s) {A : ℂ | 0 < A.re}) ∧
    (∀ s A : ℂ, 0 < A.re → complexAnchorXiAbsorber s A = complexAnchorXiAbsorber s 1) ∧
    (∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => complexAnchorXiAbsorber s A') 0 A) ∧
    Differentiable ℂ (fun s : ℂ => complexAnchorXiAbsorber s 1) := by
  obtain ⟨W', hhol, hdec⟩ := thetaZeroWave_hol_and_decay
  have hdiff_A : ∀ s : ℂ, DifferentiableOn ℂ (complexAnchorXiAbsorber s) {A : ℂ | 0 < A.re} := by
    intro s A hA
    refine DifferentiableAt.differentiableWithinAt ?_
    have hAs := rightHalfPlane_mem_slitPlane hA
    have hAne := rightHalfPlane_ne_zero hA
    have hA1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (s / 2)) A := differentiableAt_id.cpow_const hAs
    have hA2 : DifferentiableAt ℂ (fun z : ℂ => z ^ ((s - 1) / 2)) A := differentiableAt_id.cpow_const hAs
    have hup := differentiableAt_int_W_mul thetaZeroWave W' hhol hdec (s / 2 - 1) hA
    have hlow_comp := (differentiableAt_int_W_mul thetaZeroWave W' hhol hdec (-s / 2 - 1 / 2)
      (rightHalfPlane_inv_re_pos hA)).comp A ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hAne)
    have hlow : DifferentiableAt ℂ
        (fun z : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((y : ℂ) / z)) A := by
      refine hlow_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [one_div_mul_eq_div]
    unfold complexAnchorXiAbsorber
    exact ((differentiableAt_const _).mul (((differentiableAt_const _).mul hA1).add
      ((differentiableAt_const _).mul hA2))).add
      ((differentiableAt_const _).mul ((hA1.mul hup).add (hA2.mul hlow)))
  have hreal_ray : ∀ s : ℂ, ∀ a : ℝ, 1 < a → complexAnchorXiAbsorber s (a : ℂ) = complexAnchorXiAbsorber s 1 := by
    intro s a ha
    have ha0 : 0 < a := by linarith
    have hainv0 : 0 < a⁻¹ := inv_pos.mpr ha0
    set v : ℝ := Real.log a
    have hv_pos : 0 < v := Real.log_pos ha
    have hbranch : ∀ {r : ℝ} (hr : 0 < r) (w : ℂ),
        (r : ℂ) ^ (w + 1) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ w * thetaZeroWave ((r : ℂ) * (y : ℂ))) =
        ∫ t in Set.Ioi (Real.log r), Complex.exp ((w + 1) * (t : ℂ)) * thetaZeroWave (Real.exp t) := fun {r} hr w => by
      obtain ⟨_, hEq_u⟩ := subst_Ioi_exp_eq_and_int (fun y : ℝ => (y : ℂ) ^ w * thetaZeroWave ((r : ℂ) * (y : ℂ)))
      rw [hEq_u, ← integral_const_mul]
      have hcongr_u : (∫ u in Set.Ioi (0 : ℝ), (r : ℂ) ^ (w + 1) * (Real.exp u •
          ((Real.exp u : ℂ) ^ w * thetaZeroWave ((r : ℂ) * (Real.exp u : ℂ))))) =
          ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) *
            thetaZeroWave (Real.exp (Real.log r + u)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hcp_r : (r : ℂ) ^ (w + 1) = Complex.exp ((w + 1) * (Real.log r : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hrc, ← Complex.ofReal_log hr.le, mul_comm]
        have hcp_u : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w = Complex.exp ((w + 1) * (u : ℂ)) := by
          have heu : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
          rw [Complex.cpow_def_of_ne_zero heu, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
            Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
        have hre_arg : (r : ℂ) * (Real.exp u : ℂ) = (Real.exp (Real.log r + u) : ℂ) := by
          rw [Real.exp_add, Real.exp_log hr]; push_cast; rfl
        calc (r : ℂ) ^ (w + 1) * (Real.exp u • ((Real.exp u : ℂ) ^ w * thetaZeroWave ((r : ℂ) * (Real.exp u : ℂ))))
            = (r : ℂ) ^ (w + 1) * ((Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w) * thetaZeroWave ((r : ℂ) * (Real.exp u : ℂ)) := by
                rw [Complex.real_smul]; ring
          _ = Complex.exp ((w + 1) * (Real.log r : ℂ)) * Complex.exp ((w + 1) * (u : ℂ)) *
                thetaZeroWave (Real.exp (Real.log r + u)) := by rw [hcp_r, hcp_u, hre_arg]
          _ = Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) * thetaZeroWave (Real.exp (Real.log r + u)) := by
                rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [hcongr_u, (subst_Ioi_shift_real (Real.log r) (fun t => Complex.exp ((w + 1) * (t : ℂ)) * thetaZeroWave (Real.exp t))).2]
    have hF_cont : ∀ z : ℂ, Continuous (fun t : ℝ => Complex.exp (z * (t : ℂ)) * thetaZeroWave (Real.exp t)) := fun z =>
      Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        (continuous_iff_continuousAt.mpr fun t =>
          ((hhol _ (by simpa only [Complex.ofReal_re] using Real.exp_pos t)).continuousAt).comp
            (g := thetaZeroWave) (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt)
    have hF_int : ∀ (w : ℂ) {r : ℝ} (hr : 0 < r),
        IntegrableOn (fun t : ℝ => Complex.exp ((w + 1) * (t : ℂ)) * thetaZeroWave (Real.exp t)) (Set.Ioi (Real.log r)) := by
      intro w r hr
      have hI := integrable_W_branch hhol hdec (by simp [hr] : 0 < ((r : ℂ)).re) w
      obtain ⟨hInt_u, _⟩ := subst_Ioi_exp_eq_and_int (fun y : ℝ => (y : ℂ) ^ w * thetaZeroWave ((r : ℂ) * (y : ℂ)))
      have hInt_sh : IntegrableOn (fun u : ℝ => Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) *
          thetaZeroWave (Real.exp (Real.log r + u))) (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun ((hInt_u.mp hI).const_mul ((r : ℂ) ^ (w + 1))) (fun u _ => ?_) measurableSet_Ioi
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hcp_r : (r : ℂ) ^ (w + 1) = Complex.exp ((w + 1) * (Real.log r : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hrc, ← Complex.ofReal_log hr.le, mul_comm]
        have hcp_u : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w = Complex.exp ((w + 1) * (u : ℂ)) := by
          have heu : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
          rw [Complex.cpow_def_of_ne_zero heu, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
            Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
        have hre_arg : (r : ℂ) * (Real.exp u : ℂ) = (Real.exp (Real.log r + u) : ℂ) := by
          rw [Real.exp_add, Real.exp_log hr]; push_cast; rfl
        calc (r : ℂ) ^ (w + 1) * (Real.exp u • ((Real.exp u : ℂ) ^ w * thetaZeroWave ((r : ℂ) * (Real.exp u : ℂ))))
            = (r : ℂ) ^ (w + 1) * ((Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w) * thetaZeroWave ((r : ℂ) * (Real.exp u : ℂ)) := by
                rw [Complex.real_smul]; ring
          _ = Complex.exp ((w + 1) * (Real.log r : ℂ)) * Complex.exp ((w + 1) * (u : ℂ)) *
                thetaZeroWave (Real.exp (Real.log r + u)) := by rw [hcp_r, hcp_u, hre_arg]
          _ = Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) * thetaZeroWave (Real.exp (Real.log r + u)) := by
                rw [← Complex.exp_add]; congr 2; push_cast; ring
      exact (subst_Ioi_shift_real (Real.log r) _).1.mp hInt_sh
    have h1_eq : (a : ℂ) ^ (s / 2) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((a : ℂ) * (y : ℂ))) =
        ∫ t in Set.Ioi v, Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t) := by
      have hb := hbranch ha0 (s / 2 - 1)
      rw [show s / 2 - 1 + 1 = s / 2 by ring] at hb
      exact hb
    have h2_eq : (a : ℂ) ^ ((s - 1) / 2) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((y : ℂ) / (a : ℂ))) =
        ∫ t in Set.Ioi (-v), Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t) := by
      have hcp : (a : ℂ) ^ ((s - 1) / 2) = ((a⁻¹ : ℝ) : ℂ) ^ ((1 - s) / 2) := by
        rw [show (a⁻¹ : ℝ) = (1 / a : ℝ) from by rw [one_div], Complex.ofReal_div, Complex.ofReal_one,
          rightHalfPlane_inv_cpow (by simp [ha0])]; congr 1; ring
      have hlog : Real.log (a⁻¹) = -v := Real.log_inv a
      have hdiv_mul : ∀ y : ℝ, (y : ℂ) / (a : ℂ) = ((a⁻¹ : ℝ) : ℂ) * (y : ℂ) := fun y => by
        rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
      simp_rw [hcp, hdiv_mul]
      have hb := hbranch hainv0 (-s / 2 - 1 / 2)
      rw [show (-s / 2 - 1 / 2 + 1 : ℂ) = (1 - s) / 2 by ring, hlog] at hb
      exact hb
    have h1_one : ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s / 2 - 1) * thetaZeroWave ((y : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t) := by
      have hb := hbranch zero_lt_one (s / 2 - 1)
      rw [show s / 2 - 1 + 1 = s / 2 by ring, Real.log_one] at hb
      simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul] using hb
    have h2_one : ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((y : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t) := by
      have hb := hbranch zero_lt_one (-s / 2 - 1 / 2)
      rw [show (-s / 2 - 1 / 2 + 1 : ℂ) = (1 - s) / 2 by ring, Real.log_one] at hb
      simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul] using hb
    have hint_pos_1ms : IntegrableOn (fun t : ℝ => Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) (Set.Ioi 0) := by
      have hi := hF_int (-s / 2 - 1 / 2) zero_lt_one
      rw [show (-s / 2 - 1 / 2 + 1 : ℂ) = (1 - s) / 2 by ring, Real.log_one] at hi
      exact hi
    have hsplit_top : (∫ t in Set.Ioi (0 : ℝ), Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) =
        (∫ t in (0 : ℝ)..v, Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) +
        (∫ t in Set.Ioi v, Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) := by
      have hIoc : IntegrableOn (fun t : ℝ => Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) (Set.Ioc 0 v) :=
        (hF_cont (s / 2)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hIoi : IntegrableOn (fun t : ℝ => Complex.exp ((s / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) (Set.Ioi v) := by
        have hi := hF_int (s / 2 - 1) ha0
        rw [show s / 2 - 1 + 1 = s / 2 by ring] at hi
        exact hi
      rw [← (Set.Ioc_union_Ioi_eq_Ioi hv_pos.le),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi,
        intervalIntegral.integral_of_le hv_pos.le]
    have hsplit_bot : (∫ t in Set.Ioi (-v), Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) =
        (∫ t in (-v)..(0 : ℝ), Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) +
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) := by
      have hIoc : IntegrableOn (fun t : ℝ => Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) (Set.Ioc (-v) 0) :=
        (hF_cont ((1 - s) / 2)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← (Set.Ioc_union_Ioi_eq_Ioi (by linarith : -v ≤ 0)),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hint_pos_1ms,
        intervalIntegral.integral_of_le (by linarith : -v ≤ 0)]
    have hflip : (∫ t in (-v)..(0 : ℝ), Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t)) =
        (∫ u in (0 : ℝ)..v, Complex.exp ((s / 2) * (u : ℂ)) * thetaZeroWave (Real.exp u)) +
        ∫ u in (0 : ℝ)..v, (Complex.exp ((s / 2) * (u : ℂ)) - Complex.exp (((s - 1) / 2) * (u : ℂ))) := by
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v)
        (fun t : ℝ => Complex.exp (((1 - s) / 2) * (t : ℂ)) * thetaZeroWave (Real.exp t))
      rw [neg_zero] at hneg; rw [← hneg]
      have hinv_congr : ∀ u : ℝ, Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ)) * thetaZeroWave (Real.exp (-u)) =
          Complex.exp ((s / 2) * (u : ℂ)) * thetaZeroWave (Real.exp u) +
            (Complex.exp ((s / 2) * (u : ℂ)) - Complex.exp (((s - 1) / 2) * (u : ℂ))) := fun u => by
        have ht := thetaZeroWave_real_ray_involution (Real.exp_pos u)
        have hexp_inv : (Real.exp (-u) : ℂ) = 1 / (Real.exp u : ℂ) := by
          rw [Real.exp_neg, one_div]; push_cast; rfl
        have hhalf : (Real.exp u : ℂ) ^ (1 / 2 : ℂ) = Complex.exp ((u : ℂ) / 2) := by
          have heu : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
          rw [Complex.cpow_def_of_ne_zero heu, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]; congr 1; ring
        rw [hexp_inv, ht, hhalf]
        have h1 : Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ)) * Complex.exp ((u : ℂ) / 2) =
            Complex.exp ((s / 2) * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ)) = Complex.exp (((s - 1) / 2) * (u : ℂ)) := by
          congr 1; push_cast; ring
        calc Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ)) *
              (Complex.exp ((u : ℂ) / 2) * thetaZeroWave (Real.exp u) + (Complex.exp ((u : ℂ) / 2) - 1))
            = (Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ)) * Complex.exp ((u : ℂ) / 2)) * thetaZeroWave (Real.exp u) +
                (Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ)) * Complex.exp ((u : ℂ) / 2) -
                  Complex.exp (((1 - s) / 2) * ((-u : ℝ) : ℂ))) := by ring
          _ = Complex.exp ((s / 2) * (u : ℂ)) * thetaZeroWave (Real.exp u) +
                (Complex.exp ((s / 2) * (u : ℂ)) - Complex.exp (((s - 1) / 2) * (u : ℂ))) := by rw [h1, h2]
      simp_rw [hinv_congr]
      exact intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := v)
        (f := fun u : ℝ => Complex.exp ((s / 2) * (u : ℂ)) * thetaZeroWave (Real.exp u))
        (g := fun u : ℝ => Complex.exp ((s / 2) * (u : ℂ)) - Complex.exp (((s - 1) / 2) * (u : ℂ)))
        ((hF_cont (s / 2)).intervalIntegrable _ _)
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)
    have hftc_pole : (1 / 4 : ℂ) * s * (s - 1) *
        ∫ u in (0 : ℝ)..v, (Complex.exp ((s / 2) * (u : ℂ)) - Complex.exp (((s - 1) / 2) * (u : ℂ))) =
        (1 / 2 : ℂ) * ((s - 1) * ((a : ℂ) ^ (s / 2) - 1) - s * ((a : ℂ) ^ ((s - 1) / 2) - 1)) := by
      by_cases hs0 : s = 0
      · subst hs0; simp
      · by_cases hs1 : s = 1
        · subst hs1; simp
        · have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) v,
              HasDerivAt (fun t : ℝ => Complex.exp ((s / 2) * (t : ℂ)) / (s / 2) -
                  Complex.exp (((s - 1) / 2) * (t : ℂ)) / ((s - 1) / 2))
                (Complex.exp ((s / 2) * (u : ℂ)) - Complex.exp (((s - 1) / 2) * (u : ℂ))) u := fun u _ => by
            have d1 : HasDerivAt (fun t : ℝ => Complex.exp ((s / 2) * (t : ℂ)) / (s / 2))
                (Complex.exp ((s / 2) * (u : ℂ))) u :=
              ((((hasDerivAt_id' u).ofReal_comp.const_mul (s / 2)).cexp).div_const (s / 2)).congr_deriv
                (by simp [hs0])
            have d2 : HasDerivAt (fun t : ℝ => Complex.exp (((s - 1) / 2) * (t : ℂ)) / ((s - 1) / 2))
                (Complex.exp (((s - 1) / 2) * (u : ℂ))) u :=
              ((((hasDerivAt_id' u).ofReal_comp.const_mul ((s - 1) / 2)).cexp).div_const ((s - 1) / 2)).congr_deriv
                (by simp [hs1_ne])
            exact d1.sub d2
          have hint : IntervalIntegrable (fun u : ℝ => Complex.exp ((s / 2) * (u : ℂ)) -
              Complex.exp (((s - 1) / 2) * (u : ℂ))) volume 0 v :=
            ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
          have ha_s : Complex.exp ((s / 2) * (v : ℂ)) = (a : ℂ) ^ (s / 2) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
              ← Complex.ofReal_log ha0.le, mul_comm]
          have ha_s1 : Complex.exp (((s - 1) / 2) * (v : ℂ)) = (a : ℂ) ^ ((s - 1) / 2) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
              ← Complex.ofReal_log ha0.le, mul_comm]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ha_s, ha_s1]
          field_simp [hs0, hs1_ne]; ring
    unfold complexAnchorXiAbsorber
    simp only [Complex.one_cpow, one_mul, div_one]
    rw [h1_eq, h2_eq, h1_one, h2_one, hsplit_top, hsplit_bot, hflip]
    linear_combination hftc_pole
  have heq_const : ∀ s A : ℂ, 0 < A.re → complexAnchorXiAbsorber s A = complexAnchorXiAbsorber s 1 := by
    intro s A hA
    have han : AnalyticOnNhd ℂ (complexAnchorXiAbsorber s) {z : ℂ | 0 < z.re} :=
      (hdiff_A s).analyticOnNhd isOpen_re_pos
    have han_c : AnalyticOnNhd ℂ (fun _ : ℂ => complexAnchorXiAbsorber s 1) {z : ℂ | 0 < z.re} :=
      analyticOnNhd_const
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), complexAnchorXiAbsorber s z = complexAnchorXiAbsorber s 1 :=
      frequently_real_gt_one_nhdsWithin_one.mono fun z ⟨a, ha1, heq⟩ => heq ▸ hreal_ray s a ha1
    exact han.eqOn_of_preconnected_of_frequently_eq han_c isPreconnected_re_pos
      (by norm_num : (0 : ℝ) < (1 : ℂ).re) hfreq hA
  have hderiv0 : ∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => complexAnchorXiAbsorber s A') 0 A := fun s A hA =>
    (hasDerivAt_const A (complexAnchorXiAbsorber s 1)).congr_of_eventuallyEq
      ((isOpen_re_pos.eventually_mem hA).mono fun A' hA' => heq_const s A' hA')
  have hent_s : Differentiable ℂ (fun s : ℂ => complexAnchorXiAbsorber s 1) := by
    have hgen := differentiable_int_cpow_mul_W_one thetaZeroWave W' hhol hdec
    have hd1 : Differentiable ℂ (fun s : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s / 2 - 1) * thetaZeroWave (1 * (y : ℂ))) :=
      hgen.comp ((differentiable_id.div_const 2).sub (differentiable_const 1))
    have hd2 : Differentiable ℂ (fun s : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2 - 1 / 2) * thetaZeroWave ((y : ℂ) / 1)) := by
      have hdiv1 : ∀ y : ℝ, (y : ℂ) / 1 = (1 : ℂ) * (y : ℂ) := fun y => by simp
      simp_rw [hdiv1]
      exact hgen.comp ((differentiable_neg.div_const 2).sub (differentiable_const (1 / 2 : ℂ)))
    unfold complexAnchorXiAbsorber
    intro s
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) ^ (z / 2)) s := by
      simp only [Complex.one_cpow]; exact differentiableAt_const 1
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) ^ ((z - 1) / 2)) s := by
      simp only [Complex.one_cpow]; exact differentiableAt_const 1
    have hlin : DifferentiableAt ℂ (fun z : ℂ => (1 / 4 : ℂ) * z * (z - 1)) s :=
      ((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_id.sub (differentiableAt_const 1))
    refine (((differentiableAt_const _).mul ((((differentiableAt_const 1).sub differentiableAt_id).mul h1).add
      (differentiableAt_id.mul h2))).add ?_)
    exact hlin.mul ((h1.mul (hd1 s)).add (h2.mul (hd2 s)))
  exact ⟨hdiff_A, heq_const, hderiv0, hent_s⟩

/-- Complex-`A` odd parity theta kernel `Θ_{χ,1}(A) = ∑_{n ∈ ℤ} χ(n) n exp(-π n^2 A / q)`. -/
noncomputable def complexParityThetaOdd (q : ℕ) (χZ : ℤ → ℤ) (A : ℂ) : ℂ :=
  ∑' n : ℤ, (χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * A / (q : ℂ)))

/-- Complex-`A` odd-character Mellin absorber (`completedCharAbsorber q χZ .odd1`). -/
noncomputable def complexAnchorCharOddAbsorber (q : ℕ) (χZ : ℤ → ℤ) (s A : ℂ) : ℂ :=
  A ^ ((s + 1) / 2) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ ((s - 1) / 2) * complexParityThetaOdd q χZ (A * (y : ℂ))) +
  A ^ ((s - 2) / 2) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s / 2) * complexParityThetaOdd q χZ ((y : ℂ) / A))

/-- Exact `(s, A) ↔ (1 - s, 1 / A)` duality + `A = 1` specialization for `complexAnchorCharOddAbsorber`. -/
theorem complexAnchorCharOddAbsorber_duality_and_one_eq
    {q : ℕ} (hq : 1 ≤ q) {χZ : ℤ → ℤ} (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) (s : ℂ) :
    (∀ A : ℂ, 0 < A.re →
      complexAnchorCharOddAbsorber q χZ (1 - s) (1 / A) = complexAnchorCharOddAbsorber q χZ s A) ∧
    (1 / 2 : ℂ) * complexAnchorCharOddAbsorber q χZ s 1 = completedCharAbsorber q χZ .odd1 (s * (1 - s)) := by
  refine ⟨fun A hA => ?_, ?_⟩
  · unfold complexAnchorCharOddAbsorber
    have hAne : A ≠ 0 := rightHalfPlane_ne_zero hA
    rw [rightHalfPlane_inv_cpow hA (((1 - s) + 1) / 2), show -(((1 - s) + 1) / 2) = (s - 2) / 2 by ring,
      show ((1 - s) - 2) / 2 = -((s + 1) / 2) by ring, rightHalfPlane_inv_cpow hA (-((s + 1) / 2)), neg_neg]
    have hmul : ∀ y : ℝ, (1 / A) * (y : ℂ) = (y : ℂ) / A := fun y => by rw [one_div_mul_eq_div]
    have hdiv : ∀ y : ℝ, (y : ℂ) / (1 / A) = A * (y : ℂ) := fun y => by field_simp [hAne]
    have hexp1 : ((1 - s) - 1) / 2 = -s / 2 := by ring
    have hexp2 : -(1 - s) / 2 = (s - 1) / 2 := by ring
    simp_rw [hmul, hdiv, hexp1, hexp2]; ring
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hint_odd : ∀ w : ℂ, IntegrableOn (fun y : ℝ => (y : ℂ) ^ w * complexParityThetaOdd q χZ (y : ℂ)) (Set.Ioi 1) := by
      intro w
      have hα : 0 < Real.pi / (2 * (q : ℝ)) := div_pos Real.pi_pos (by positivity)
      have hdec_nat : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ)))) := by
        have hs := summable_nat_pow_exp_neg_lin_engine 1 hα
        exact (hs.comp_injective Nat.succ_injective).congr fun m => by
          dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one, pow_one]; ring_nf
      set Cq : ℝ := 2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ)))
      have hCq : 0 ≤ Cq := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
      have hdom : IntegrableOn (fun y : ℝ => Cq * (y ^ w.re * Real.exp (-(Real.pi / (2 * (q : ℝ))) * y))) (Set.Ioi 1) :=
        (integrableOn_rpow_exp_neg_Ioi w.re hα).const_mul Cq
      have hterm_re : ∀ (n : ℤ) {y : ℝ}, 0 < y →
          ‖(χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (y : ℂ) / (q : ℂ)))‖ ≤
            (n.natAbs : ℝ) * Real.exp (-(Real.pi * (n.natAbs : ℝ) ^ 2 * y / (q : ℝ))) := fun n {y} hy => by
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_intCast, Complex.norm_intCast]
        have heq_re : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (y : ℂ) / (q : ℂ))).re =
            -(Real.pi * (n.natAbs : ℝ) ^ 2 * y / (q : ℝ)) := by
          have hsq : ((n : ℝ) ^ 2 : ℝ) = (n.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [show -((Real.pi : ℂ) * (n : ℂ) ^ 2 * (y : ℂ) / (q : ℂ)) =
              ((-(Real.pi * (n : ℝ) ^ 2 * y / (q : ℝ)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re, hsq]
        have habs_n : |(n : ℝ)| = (n.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [heq_re, habs_n]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (habs n)) (Real.exp_pos _).le
      have hmaj_bd : ∀ {y : ℝ}, 1 ≤ y → ‖complexParityThetaOdd q χZ (y : ℂ)‖ ≤ Cq * Real.exp (-(Real.pi / (2 * (q : ℝ))) * y) := by
        intro y hy1
        have hy0 : 0 < y := by linarith
        have hpos_split : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ))) ≤
            Real.exp (-(Real.pi / (2 * (q : ℝ))) * y) *
              (((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ)))) := fun m => by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hex : -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ)) ≤
              -(Real.pi / (2 * (q : ℝ))) * y + -(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
            have hA : Real.pi / (2 * (q : ℝ)) * y ≤ Real.pi / (2 * (q : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * y) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy0.le (by nlinarith)) hα.le
            have hm2y : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * y := by
              have ht := mul_le_mul hm2 hy1 (by positivity) (by positivity)
              simpa only [mul_one] using ht
            have hB : Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * (q : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * y) :=
              mul_le_mul_of_nonneg_left hm2y hα.le
            linarith [show Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ) =
              2 * (Real.pi / (2 * (q : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * y)) by ring]
          calc ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ)))
              ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ))) * y + -(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (Nat.cast_nonneg _)
            _ = Real.exp (-(Real.pi / (2 * (q : ℝ))) * y) *
                  (((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ)))) := by
                rw [Real.exp_add]; ring
        have hpos_sum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ)))) :=
          (hdec_nat.mul_left (Real.exp (-(Real.pi / (2 * (q : ℝ))) * y))).of_nonneg_of_le
            (fun _ => by positivity) hpos_split
        have hsumZ : Summable (fun n : ℤ => (n.natAbs : ℝ) * Real.exp (-(Real.pi * (n.natAbs : ℝ) ^ 2 * y / (q : ℝ)))) := by
          rw [summable_int_iff_summable_nat_and_neg]
          refine ⟨?_, ?_⟩
          · rw [← summable_nat_add_iff 1]
            exact hpos_sum.congr fun m => by rw [Int.natAbs_natCast]
          · rw [← summable_nat_add_iff 1]
            exact hpos_sum.congr fun m => by
              rw [show -((m + 1 : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ)) by rfl, Int.natAbs_neg, Int.natAbs_natCast]
        have hsum_term : Summable (fun n : ℤ =>
            (χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (y : ℂ) / (q : ℂ)))) :=
          Summable.of_norm_bounded hsumZ fun n => hterm_re n hy0
        have htsum_eq : (∑' n : ℤ, (n.natAbs : ℝ) * Real.exp (-(Real.pi * (n.natAbs : ℝ) ^ 2 * y / (q : ℝ)))) ≤
            Cq * Real.exp (-(Real.pi / (2 * (q : ℝ))) * y) := by
          rw [tsum_int_eq_zero_add_tsum_pnat hsumZ]
          simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul, zero_add]
          have hneg_simp : (∑' n : ℕ+, ((-(n : ℤ)).natAbs : ℝ) *
              Real.exp (-(Real.pi * ((-(n : ℤ)).natAbs : ℝ) ^ 2 * y / (q : ℝ)))) =
              ∑' n : ℕ+, ((n : ℕ) : ℝ) * Real.exp (-(Real.pi * ((n : ℕ) : ℝ) ^ 2 * y / (q : ℝ))) :=
            tsum_congr fun n => by rw [Int.natAbs_neg]; rfl
          have hpos_simp : (∑' n : ℕ+, ((n : ℤ).natAbs : ℝ) *
              Real.exp (-(Real.pi * ((n : ℤ).natAbs : ℝ) ^ 2 * y / (q : ℝ)))) =
              ∑' n : ℕ+, ((n : ℕ) : ℝ) * Real.exp (-(Real.pi * ((n : ℕ) : ℝ) ^ 2 * y / (q : ℝ))) :=
            tsum_congr fun n => by rfl
          have hpos_s : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ)))) ≤
              Real.exp (-(Real.pi / (2 * (q : ℝ))) * y) *
                ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ)) * ((m + 1 : ℕ) : ℝ))) :=
            (Summable.tsum_le_tsum hpos_split hpos_sum (hdec_nat.mul_left _)).trans_eq tsum_mul_left
          have hpnat_eq : (∑' n : ℕ+, ((n : ℕ) : ℝ) * Real.exp (-(Real.pi * ((n : ℕ) : ℝ) ^ 2 * y / (q : ℝ)))) =
              ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / (q : ℝ))) :=
            (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ =>
              ((n : ℕ) : ℝ) * Real.exp (-(Real.pi * ((n : ℕ) : ℝ) ^ 2 * y / (q : ℝ))))).symm
          rw [hneg_simp, hpos_simp, hpnat_eq]; dsimp only [Cq]; linarith
        exact (norm_tsum_le_tsum_norm hsum_term.norm).trans
          ((Summable.tsum_le_tsum (fun n => hterm_re n hy0) hsum_term.norm hsumZ).trans htsum_eq)
      have hcont : ContinuousOn (fun y : ℝ => complexParityThetaOdd q χZ (y : ℂ)) (Set.Ici 1) := by
        refine continuousOn_tsum (u := fun n : ℤ => (n.natAbs : ℝ) * Real.exp (-(Real.pi / (2 * (q : ℝ)) * (n.natAbs : ℝ)))) ?_ ?_ ?_
        · intro n; exact Continuous.continuousOn (by fun_prop)
        · rw [summable_int_iff_summable_nat_and_neg]
          refine ⟨(summable_nat_add_iff 1).mp ?_, (summable_nat_add_iff 1).mp ?_⟩
          · exact hdec_nat.congr fun m => by rw [Int.natAbs_natCast]
          · exact hdec_nat.congr fun m => by
              rw [show -((m + 1 : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ)) by rfl, Int.natAbs_neg, Int.natAbs_natCast]
        · intro n y hy
          have hy1 : 1 ≤ y := Set.mem_Ici.mp hy
          have hbd := hterm_re n (by linarith : 0 < y)
          refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
          have hnn : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 * y := by
            rcases Nat.eq_zero_or_pos n.natAbs with h0 | hpos
            · simp [h0]
            · have hn1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hpos
              calc (n.natAbs : ℝ) = (n.natAbs : ℝ) * 1 := (mul_one _).symm
                _ ≤ (n.natAbs : ℝ) * ((n.natAbs : ℝ) * y) :=
                  mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hn1 hy1) (by positivity)
                _ = (n.natAbs : ℝ) ^ 2 * y := by ring
          have hle := mul_le_mul_of_nonneg_left hnn hα.le
          have hnonneg : 0 ≤ Real.pi / (2 * (q : ℝ)) * ((n.natAbs : ℝ) ^ 2 * y) := by positivity
          linarith [show Real.pi * (n.natAbs : ℝ) ^ 2 * y / (q : ℝ) =
            2 * (Real.pi / (2 * (q : ℝ)) * ((n.natAbs : ℝ) ^ 2 * y)) by ring]
      have hcont_prod : ContinuousOn (fun y : ℝ => (y : ℂ) ^ w * complexParityThetaOdd q χZ (y : ℂ)) (Set.Ioi 1) :=
        (continuousOn_of_forall_continuousAt fun y hy =>
          Complex.continuousAt_ofReal_cpow_const y w (Or.inr (ne_of_gt (by linarith [Set.mem_Ioi.mp hy])))).mul
          (hcont.mono Set.Ioi_subset_Ici_self)
      refine hdom.mono' (hcont_prod.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy1 : 1 < y := Set.mem_Ioi.mp hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < y)]
      calc y ^ w.re * ‖complexParityThetaOdd q χZ (y : ℂ)‖
          ≤ y ^ w.re * (Cq * Real.exp (-(Real.pi / (2 * (q : ℝ))) * y)) :=
            mul_le_mul_of_nonneg_left (hmaj_bd hy1.le) (by positivity)
        _ = Cq * (y ^ w.re * Real.exp (-(Real.pi / (2 * (q : ℝ))) * y)) := by ring
    unfold complexAnchorCharOddAbsorber completedCharAbsorber
    simp only [Complex.one_cpow, one_mul, div_one]
    rw [← integral_add (hint_odd ((s - 1) / 2)) (hint_odd (-s / 2)), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hpar_eq : parityThetaKernel q χZ .odd1 y = complexParityThetaOdd q χZ (y : ℂ) := by
      unfold parityThetaKernel complexParityThetaOdd; rfl
    rw [hpar_eq, ← (spectralAbsorberA_critical_line_and_siegel_window s 0 0).1,
      absorberCoshKernel_eq_cosh, Complex.cosh]
    have hexp_pos : Complex.exp ((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log y : ℂ))) =
        (y : ℂ) ^ (s / 2 - 1 / 4) := by
      rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy0.le]; congr 1; ring
    have hexp_neg : Complex.exp (-((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log y : ℂ)))) =
        (y : ℂ) ^ (-s / 2 + 1 / 4) := by
      rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy0.le]; congr 1; ring
    rw [hexp_pos, hexp_neg]
    have hpow1 : (y : ℂ) ^ (-(1 / 4 : ℂ)) * (y : ℂ) ^ (s / 2 - 1 / 4) = (y : ℂ) ^ ((s - 1) / 2) := by
      rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
    have hpow2 : (y : ℂ) ^ (-(1 / 4 : ℂ)) * (y : ℂ) ^ (-s / 2 + 1 / 4) = (y : ℂ) ^ (-s / 2) := by
      rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
    calc (1 / 2 : ℂ) * ((y : ℂ) ^ ((s - 1) / 2) * complexParityThetaOdd q χZ (y : ℂ) +
          (y : ℂ) ^ (-s / 2) * complexParityThetaOdd q χZ (y : ℂ))
        = complexParityThetaOdd q χZ (y : ℂ) *
            (((y : ℂ) ^ (-(1 / 4 : ℂ)) * (y : ℂ) ^ (s / 2 - 1 / 4) +
              (y : ℂ) ^ (-(1 / 4 : ℂ)) * (y : ℂ) ^ (-s / 2 + 1 / 4)) / 2) := by rw [hpow1, hpow2]; ring
      _ = complexParityThetaOdd q χZ (y : ℂ) * ((y : ℂ) ^ (-(1 / 4 : ℂ))) *
            (((y : ℂ) ^ (s / 2 - 1 / 4) + (y : ℂ) ^ (-s / 2 + 1 / 4)) / 2) := by ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ClockToThetaComplexAnchorBridge
