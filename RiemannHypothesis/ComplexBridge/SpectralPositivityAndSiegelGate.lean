module

public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import Operations.OvercomingSelbergParity
public import Mathlib.NumberTheory.LSeries.ZetaZeros

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

/-! ## 1. Honest Open-Frontier Contracts (`GUARD-38`, `GUARD-42`, `RH-GUARD-04`, `RH-GUARD-06`) -/

/-- Classical Riemann Hypothesis predicate over Mathlib's `riemannZeta`. -/
def RiemannHypothesisTarget : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Real-window absorber positivity contract on the Siegel window `A ∈ (0, 1/4)`. -/
def NoSiegelZeroPositivityContract (F : ℂ → ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → A < 1 / 4 → 0 < (F (A : ℂ)).re

/-- Pólya–Jensen polynomial `J^{d,n}(X) = ∑_{j = 0}^d (d choose j) γ(n + j) X^j`. -/
noncomputable def jensenPoly (γ : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.choose d j : ℝ) * γ (n + j)) * (Polynomial.X : Polynomial ℝ) ^ j

/-- Real-rootedness (hyperbolicity) predicate for real polynomials. -/
def IsHyperbolicRealPoly (P : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0

/-- Pólya–Jensen hyperbolicity open-frontier contract. -/
def AllJensenHyperbolicContract (γ : ℕ → ℝ) : Prop :=
  ∀ d n : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ d n)

/-- Weil explicit-formula positivity contract wired directly to `#119`'s single-source flicker `Λ(n)`. -/
def WeilExplicitPositivityContract (Q_weil : (ℕ → ℂ) → ℝ) : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → 0 ≤ Q_weil f

/-- Inverted Siegel-zero split-prime effectivity contract (`RH-GUARD-04`), sharing `#119`'s discrete `splitPrimeCountUpTo`. -/
def EffectiveSplitPrimeDensityContract (χ : ℕ → ℤ) (X minSplit : ℕ) : Prop :=
  minSplit ≤ splitPrimeCountUpTo χ X

/-- Heath-Brown Siegel-zero / parity-barrier dichotomy interface linked to Stage 7 `#097`. -/
structure SiegelZeroParityInterface (q : ℕ) (χ : ℕ → ℤ) where
  betaLower : ℝ
  h_window : 1 / 2 < betaLower ∧ betaLower < 1
  noExceptionalZero : Prop
  parityBypassWitness : Prop
  h_dichotomy : noExceptionalZero ∨ parityBypassWitness

/-! ## 2. Exported Theorems (`#123`) -/

/-- **Unconditional Kernel Positivity on the Real Siegel Window `A ∈ (0, 1/4)`:** -/
theorem absorberCoshKernel_pos_on_siegel_window {A u : ℝ} (_hA_pos : 0 < A) (hA_lt : A < 1 / 4) :
    (absorberCoshKernel (A : ℂ) (u : ℂ)).im = 0 ∧
    (1 : ℝ) ≤ (absorberCoshKernel (A : ℂ) (u : ℂ)).re := by
  let r : ℝ := Real.sqrt (1 / 4 - A)
  have hr_sq : r ^ 2 = 1 / 4 - A := Real.sq_sqrt (by linarith)
  have hA_eq : (A : ℂ) = spectralAbsorberA (r : ℂ) := by
    unfold spectralAbsorberA
    have h1 : ((r : ℂ)) ^ 2 = ((1 / 4 - A : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hr_sq]
    rw [h1]; push_cast; ring
  rw [hA_eq, absorberCoshKernel_eq_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Real.one_le_cosh (r * u)⟩

/-- **Conditional Exclusion of Real Siegel Zeros from Absorber Positivity:** -/
theorem conditional_no_siegel_zero_of_absorber_positivity
    {F : ℂ → ℂ} (h_pos : NoSiegelZeroPositivityContract F)
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
    F ((σ * (1 - σ) : ℝ) : ℂ) ≠ 0 := by
  have hA_pos : 0 < σ * (1 - σ) := by nlinarith
  have hA_lt : σ * (1 - σ) < 1 / 4 := by nlinarith
  have hre_pos : 0 < (F ((σ * (1 - σ) : ℝ) : ℂ)).re := h_pos (σ * (1 - σ)) hA_pos hA_lt
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  linarith

/-- **Truly Unconditional Positivity of `completedXiAbsorber` on `A ∈ (0, 1/4)` (Elementary Bound `< 1/12 < 1/2`):** -/
theorem completedXiAbsorber_noSiegelZero :
    NoSiegelZeroPositivityContract completedXiAbsorber := by
  intro A hA_pos hA_lt
  let r : ℝ := Real.sqrt (1 / 4 - A)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 / 4 - A := Real.sq_sqrt (by linarith)
  have hr_le : r ≤ 1 / 2 := by
    have : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith
  have hA_eq : (A : ℂ) = spectralAbsorberA (r : ℂ) := by
    unfold spectralAbsorberA
    rw [← Complex.ofReal_pow, hr_sq]; push_cast; ring
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) := by
    have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    linarith
  let K_const : ℝ := 2 / (1 - Real.exp (-Real.pi))
  have hK_pos : 0 ≤ K_const := div_nonneg (by norm_num) hden_pos.le
  -- Bound integrand norm by `K_const * exp(-π t)` on `Ioi 1`:
  let g : ℝ → ℂ := fun t =>
    (parityThetaKernel 1 (fun _ => 1) .even0 t - 1) *
      ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
      absorberCoshKernel (A : ℂ) ((1 / 2 : ℂ) * (Real.log t : ℂ))
  have hg_le : ∀ t ∈ Set.Ioi (1 : ℝ), ‖g t‖ ≤ K_const * Real.exp (-Real.pi * t) := by
    intro t ht
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hth : ‖parityThetaKernel 1 (fun _ => 1) .even0 t - 1‖ ≤ K_const * Real.exp (-Real.pi * t) := by
      rw [parityThetaKernel_principal_eq_jacobiTheta ht0]
      have him : (Complex.I * (t : ℂ)).im = t := by simp
      have h1 := norm_jacobiTheta_sub_one_le (τ := Complex.I * (t : ℂ)) (by rw [him]; exact ht0)
      rw [him] at h1
      refine h1.trans ?_
      have hmono : Real.exp (-Real.pi * t) ≤ Real.exp (-Real.pi) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)) (Real.exp_pos _).le
    have hcosh_le : t ^ (-(3 / 4 : ℝ)) * ‖absorberCoshKernel (A : ℂ) ((1 / 2 : ℂ) * (Real.log t : ℂ))‖ ≤ 1 := by
      have harg_eq : ((1 / 2 : ℂ) * (Real.log t : ℂ)) = (((1 / 2 : ℝ) * Real.log t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hA_eq, harg_eq, absorberCoshKernel_eq_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_cosh,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      have hmono : Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ Real.cosh ((1 / 4 : ℝ) * Real.log t) := by
        rw [Real.cosh_eq, Real.cosh_eq]
        have hu1 : r * ((1 / 2 : ℝ) * Real.log t) ≤ (1 / 4 : ℝ) * Real.log t := by nlinarith
        have hsum_le : Real.exp (r * ((1 / 2 : ℝ) * Real.log t)) +
              Real.exp (-(r * ((1 / 2 : ℝ) * Real.log t))) ≤
            Real.exp ((1 / 4 : ℝ) * Real.log t) + Real.exp (-((1 / 4 : ℝ) * Real.log t)) := by
          have ha : 0 ≤ r * ((1 / 2 : ℝ) * Real.log t) := by positivity
          have hx : Real.exp (r * ((1 / 2 : ℝ) * Real.log t)) ≤ Real.exp ((1 / 4 : ℝ) * Real.log t) :=
            Real.exp_le_exp.mpr hu1
          have h1_le : (1 : ℝ) ≤ Real.exp (r * ((1 / 2 : ℝ) * Real.log t)) := Real.one_le_exp ha
          have hprod_le : 1 ≤ Real.exp (r * ((1 / 2 : ℝ) * Real.log t)) * Real.exp ((1 / 4 : ℝ) * Real.log t) := by
            have : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * Real.log t) := Real.one_le_exp (by positivity)
            nlinarith
          have hexp_neg1 : Real.exp (-(r * ((1 / 2 : ℝ) * Real.log t))) =
              (Real.exp (r * ((1 / 2 : ℝ) * Real.log t)))⁻¹ := Real.exp_neg _
          have hexp_neg2 : Real.exp (-((1 / 4 : ℝ) * Real.log t)) =
              (Real.exp ((1 / 4 : ℝ) * Real.log t))⁻¹ := Real.exp_neg _
          rw [hexp_neg1, hexp_neg2]
          set X := Real.exp (r * ((1 / 2 : ℝ) * Real.log t))
          set Y := Real.exp ((1 / 4 : ℝ) * Real.log t)
          have hXpos : 0 < X := Real.exp_pos _
          have hYpos : 0 < Y := Real.exp_pos _
          have hdiff : (Y + Y⁻¹) - (X + X⁻¹) = (Y - X) * (X * Y - 1) / (X * Y) := by
            field_simp [hXpos.ne', hYpos.ne']; ring
          have hnn : 0 ≤ (Y - X) * (X * Y - 1) / (X * Y) :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hXpos hYpos).le
          linarith
        linarith
      refine (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg ht0.le _)).trans ?_
      rw [Real.cosh_eq]
      have hpow_p : Real.exp ((1 / 4 : ℝ) * Real.log t) = t ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos ht0, mul_comm]
      have hpow_m : Real.exp (-((1 / 4 : ℝ) * Real.log t)) = t ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_def_of_pos ht0]; congr 1; ring
      rw [hpow_p, hpow_m]
      have hcomb : t ^ (-(3 / 4 : ℝ)) * ((t ^ (1 / 4 : ℝ) + t ^ (-(1 / 4 : ℝ))) / 2) =
          (t ^ (-(1 / 2 : ℝ)) + t ^ (-(1 : ℝ))) / 2 := by
        rw [← mul_div_assoc, mul_add, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        norm_num
      rw [hcomb]
      have h1 : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
      have h2 : t ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
      linarith
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre34 : (-(3 / 4 : ℂ)).re = -(3 / 4 : ℝ) := by norm_num
    rw [hre34, mul_assoc]
    calc ‖parityThetaKernel 1 (fun _ => 1) .even0 t - 1‖ *
            (t ^ (-(3 / 4 : ℝ)) * ‖absorberCoshKernel (A : ℂ) ((1 / 2 : ℂ) * (Real.log t : ℂ))‖)
        ≤ (K_const * Real.exp (-Real.pi * t)) * 1 :=
          mul_le_mul hth hcosh_le (by positivity) (by positivity)
      _ = K_const * Real.exp (-Real.pi * t) := mul_one _
  have hint_exp_val : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * t)) = Real.exp (-Real.pi) / Real.pi := by
    let F : ℝ → ℝ := fun t => -Real.exp (-Real.pi * t) / Real.pi
    have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt F (Real.exp (-Real.pi * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -Real.pi * x) (-Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (-Real.pi)
      have h2 := (h1.exp.neg).div_const Real.pi
      convert h2 using 1
      field_simp [Real.pi_ne_zero]
    have hlim : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -Real.pi * t) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
      have h2 := ((Real.tendsto_exp_atBot.comp h1).neg).div_const Real.pi
      simpa [F] using h2
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1) hlim
    simpa [F, neg_div, neg_neg] using hval
  have hnorm_int : ‖∫ t in Set.Ioi (1 : ℝ), g t‖ ≤ K_const * (Real.exp (-Real.pi) / Real.pi) := by
    have hmaj_int : Integrable (fun t : ℝ => K_const * Real.exp (-Real.pi * t))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1).const_mul K_const
    have h1 : ‖∫ t in Set.Ioi (1 : ℝ), g t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), K_const * Real.exp (-Real.pi * t) := by
      refine (norm_integral_le_integral_norm g).trans ?_
      -- Use `integral_mono_of_nonneg` via integrability of `g`:
      have hg_int : Integrable (fun t => ‖g t‖) (volume.restrict (Set.Ioi (1 : ℝ))) := by
        -- `g` is continuous on `Ioi 1` (since `parityThetaKernel 1 1 even0 = jacobiTheta (I*t)`):
        have hcont : ContinuousOn g (Set.Ioi (1 : ℝ)) := by
          have h_eq : Set.EqOn g (fun t : ℝ =>
              (jacobiTheta (Complex.I * (t : ℂ)) - 1) * ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
                Complex.cosh ((r : ℂ) * ((1 / 2 : ℂ) * (Real.log t : ℂ)))) (Set.Ioi (1 : ℝ)) := by
            intro t ht
            dsimp only [g]
            rw [parityThetaKernel_principal_eq_jacobiTheta (by linarith [Set.mem_Ioi.mp ht]),
              hA_eq, absorberCoshKernel_eq_cosh]
          refine ContinuousOn.congr ?_ h_eq
          refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
          · refine ContinuousOn.sub (continuousOn_of_forall_continuousAt fun t ht => ?_) continuousOn_const
            exact (continuousAt_jacobiTheta (by simp; linarith [Set.mem_Ioi.mp ht])).comp
              (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
          · exact continuousOn_of_forall_continuousAt fun t ht =>
              Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [Set.mem_Ioi.mp ht])))
          · refine ContinuousOn.comp Complex.continuous_cosh.continuousOn ?_ (Set.mapsTo_univ _ _)
            refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
            exact Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [Set.mem_Ioi.mp ht]))
        exact (hmaj_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono hg_le)).norm
      exact integral_mono_ae hg_int hmaj_int ((ae_restrict_mem measurableSet_Ioi).mono hg_le)
    rw [integral_const_mul, hint_exp_val] at h1
    exact h1
  -- Elementary numeric closure from `2 ≤ π` and `e^1 > 2`: `e^{-π} < 1/4`, `K < 3`, `‖∫‖ < 3/8`, `(1/2)*A*‖∫‖ < 3/64 < 1/2`!
  have hexp_lt_quarter : Real.exp (-Real.pi) < 1 / 4 := by
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hepi : (4 : ℝ) < Real.exp Real.pi := he2.trans_le (Real.exp_le_exp.mpr hpi2)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  have hK_lt3 : K_const < 3 := by
    dsimp only [K_const]
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hfrac_lt : Real.exp (-Real.pi) / Real.pi < 1 / 8 := by
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have hsub_lt : (1 / 2 : ℝ) * A * ‖∫ t in Set.Ioi (1 : ℝ), g t‖ < 1 / 2 := by
    have hI_lt : ‖∫ t in Set.Ioi (1 : ℝ), g t‖ < 3 / 8 := by
      calc ‖∫ t in Set.Ioi (1 : ℝ), g t‖
          ≤ K_const * (Real.exp (-Real.pi) / Real.pi) := hnorm_int
        _ < 3 * (1 / 8) :=
            mul_lt_mul'' hK_lt3 hfrac_lt hK_pos (div_nonneg (Real.exp_pos _).le Real.pi_pos.le)
        _ = 3 / 8 := by norm_num
    nlinarith [norm_nonneg (∫ t in Set.Ioi (1 : ℝ), g t)]
  have hre_sub : (((1 / 2 : ℂ) * (A : ℂ) * ∫ t in Set.Ioi (1 : ℝ), g t)).re ≤
      (1 / 2 : ℝ) * A * ‖∫ t in Set.Ioi (1 : ℝ), g t‖ := by
    calc (((1 / 2 : ℂ) * (A : ℂ) * ∫ t in Set.Ioi (1 : ℝ), g t)).re
        ≤ ‖(1 / 2 : ℂ) * (A : ℂ) * ∫ t in Set.Ioi (1 : ℝ), g t‖ := Complex.re_le_norm _
      _ = (1 / 2 : ℝ) * A * ‖∫ t in Set.Ioi (1 : ℝ), g t‖ := by
          rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hA_pos]
  unfold completedXiAbsorber
  change 0 < ((1 / 2 : ℂ) - (1 / 2 : ℂ) * (A : ℂ) * ∫ t in Set.Ioi (1 : ℝ), g t).re
  rw [Complex.sub_re]
  have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  rw [hhalf_re]
  linarith

/-- **Truly Unconditional Absence of Real Zeros of `riemannZeta` on `(1/2, 1)` (Zero Extra Hypotheses!):** -/
theorem completedXiAbsorber_nonzero_on_real_critical_interval
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hσ1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hxi_ne : completedXiAbsorber ((σ : ℂ) * (1 - (σ : ℂ))) ≠ 0 := by
    have hcast : (σ : ℂ) * (1 - (σ : ℂ)) = ((σ * (1 - σ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact conditional_no_siegel_zero_of_absorber_positivity completedXiAbsorber_noSiegelZero hσ_lo hσ_hi
  rw [completedXiAbsorber_eq_completedRiemannZeta hσ0 hσ1] at hxi_ne
  intro hz
  rw [riemannZeta_def_of_ne_zero hσ0] at hz
  have hgam_ne : Complex.Gammaℝ (σ : ℂ) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hcomp0 : completedRiemannZeta (σ : ℂ) = 0 := (div_eq_zero_iff.mp hz).resolve_right hgam_ne
  rw [hcomp0, mul_zero] at hxi_ne
  exact hxi_ne rfl

/-- **Conditional RH Consumer Theorem (Pólya–Jensen Hyperbolicity Bridge — Honest Open Gate):** -/
theorem conditional_rh_of_jensen_hyperbolicity_bridge
    {γ : ℕ → ℝ}
    (h_polya_jensen : AllJensenHyperbolicContract γ → RiemannHypothesisTarget)
    (h_hyp : AllJensenHyperbolicContract γ) :
    RiemannHypothesisTarget :=
  h_polya_jensen h_hyp

/-- **Conditional Siegel-Zero Exclusion via Inverted Split-Prime Effectivity (`RH-GUARD-04`):** -/
theorem conditional_no_siegel_zero_of_split_prime_supply
    {χ : ℕ → ℤ} {X minSplit : ℕ} {L_at_beta : ℂ}
    (h_inert_pileup : L_at_beta = 0 → splitPrimeCountUpTo χ X < minSplit)
    (h_supply : EffectiveSplitPrimeDensityContract χ X minSplit) :
    L_at_beta ≠ 0 := by
  intro h0
  exact not_lt_of_ge h_supply (h_inert_pileup h0)

/-- **Stage 7 `#097` Parity-Bypass Independence Lemma (One-Way Discrete-to-Analytic Interface):** -/
theorem discrete_parity_bypass_independent_of_siegel_gate
    (cert : Operations.OvercomingSelbergParity.ParityBypassCertificate) :
    1 ≤ cert.N_winners := by
  have h1 := cert.h_conservation
  have h2 := cert.h_asym_dom
  have h3 := cert.h_strict_margin
  linarith

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
