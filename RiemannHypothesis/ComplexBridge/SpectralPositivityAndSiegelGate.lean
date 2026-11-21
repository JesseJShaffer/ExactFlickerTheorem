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
open scoped Classical
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

/-! ## 1. Honest Open-Frontier Contracts (`GUARD-38`, `GUARD-42`, `RH-GUARD-04`, `RH-GUARD-06`) -/

/-- Classical Riemann Hypothesis predicate over Mathlib's `riemannZeta`. -/
def RiemannHypothesisTarget : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Full multi-character Generalized Riemann Hypothesis (`GRH`) predicate over Mathlib's `DirichletCharacter.LFunction`. -/
def GeneralizedRiemannHypothesisTarget : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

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

/-! ## 3. Formalized Classical Bridges, Character Absorber Identity & Concrete Interface Instances -/

/-- **`GRH` Specializes Immediately to `RiemannHypothesisTarget` (`N = 1`, Principal Character):** -/
theorem grh_implies_riemannHypothesisTarget
    (h_grh : GeneralizedRiemannHypothesisTarget) :
    RiemannHypothesisTarget := by
  intro s hz h0 h1
  have hz' : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
    rwa [DirichletCharacter.LFunction_modOne_eq]
  exact h_grh 1 1 s hz' h0 h1

/-- **Unconditional Classical Zero-Free Half-Plane `Re(s) ≥ 1` for All `DirichletCharacter.LFunction`:** -/
theorem dirichlet_LFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs

/-- **Unconditional Non-Vanishing of the Global Root Number of Any Primitive Dirichlet Character:** -/
theorem primitive_dirichlet_rootNumber_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
    χ.rootNumber ≠ 0 := by
  have hg_ne : gaussSum χ ZMod.stdAddChar ≠ 0 := by
    intro hg0
    have hdft0 : ZMod.dft χ = 0 := by
      ext k
      rw [h_prim.fourierTransform_eq_inv_mul_gaussSum, hg0, mul_zero]
      rfl
    have hinv := congr_fun (ZMod.dft_dft χ) (-1)
    rw [hdft0, map_zero, Pi.zero_apply, neg_neg, map_one, smul_eq_mul, mul_one] at hinv
    exact (Nat.cast_ne_zero.mpr (NeZero.ne N)) hinv.symm
  unfold DirichletCharacter.rootNumber
  refine div_ne_zero (div_ne_zero hg_ne (pow_ne_zero _ Complex.I_ne_zero)) ?_
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- **Critical-Strip Functional-Equation Zero Symmetry (`s ↔ 1 - s`) for Primitive Dirichlet Characters:** -/
theorem primitive_dirichlet_LFunction_zero_symm_one_sub {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    DirichletCharacter.LFunction χ s = 0 ↔ DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
  have h1s_re : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1s0 : 1 - s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1s_re; exact lt_irrefl 0 h1s_re
  have hgam_ne : ∀ (ψ : DirichletCharacter ℂ N) (w : ℂ), 0 < w.re → ψ.gammaFactor w ≠ 0 := by
    intro ψ w hw
    rcases ψ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hw
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0),
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s0),
    div_eq_zero_iff, div_eq_zero_iff]
  have hg1 := hgam_ne χ s h0
  have hg2 := hgam_ne χ⁻¹ (1 - s) h1s_re
  have hfe := h_prim.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfe
  have hN_pow_ne : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hc_ne : (N : ℂ) ^ ((1 - s) - 1 / 2) * χ.rootNumber ≠ 0 :=
    mul_ne_zero hN_pow_ne (primitive_dirichlet_rootNumber_ne_zero h_prim)
  constructor
  · rintro (hc0 | hfalse)
    · rw [hfe] at hc0
      exact Or.inl ((mul_eq_zero.mp hc0).resolve_left hc_ne)
    · exact (hg1 hfalse).elim
  · rintro (hc0 | hfalse)
    · rw [hfe, hc0, mul_zero]; exact Or.inl rfl
    · exact (hg2 hfalse).elim

/-! ### Exact `completedCharAbsorber` $\leftrightarrow$ `DirichletCharacter.completedLFunction` Bridge (`HYP-RH-03a`) -/

private def intResidueEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + (N : ℤ) * p.2
  invFun n := ((n : ZMod N), n / (N : ℤ))
  left_inv := by
    rintro ⟨j, m⟩
    have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Nat.cast_nonneg j.val
    have hjN : (j.val : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.val_lt
    ext
    · dsimp only
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
    · dsimp only
      rw [Int.add_mul_ediv_left _ _ hN_pos.ne', Int.ediv_eq_zero_of_lt hj0 hjN, zero_add]
  right_inv n := by
    dsimp only
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]

private theorem int_sumByResidueClasses {N : ℕ} [NeZero N] {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ j : ZMod N, ∑' m : ℤ, f ((j.val : ℤ) + (N : ℤ) * m) := by
  rw [← (intResidueEquiv N).tsum_eq f, Summable.tsum_prod, tsum_fintype]
  · rfl
  · exact hf.comp_injective (intResidueEquiv N).injective

private theorem parityThetaKernel_even_eq_hurwitz_sum {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .even0 t =
      ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmaj := (HurwitzZeta.hasSum_int_evenKernel 0 (div_pos ht hN_pos)).summable
  have hsum : Summable (fun n : ℤ =>
      (χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
    refine Summable.of_norm_bounded hmaj fun n => ?_
    rw [hχZ n, norm_mul, Complex.norm_exp]
    have hre : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))).re =
        -Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) := by
      have hc : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
          ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (χ.norm_le_one _)
  unfold parityThetaKernel
  rw [int_sumByResidueClasses (N := N) hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_inner := (Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_evenKernel ((j.val : ℝ) / (N : ℝ)) (mul_pos hN_pos ht))).mul_left (χ j)
  rw [← ZMod.toAddCircle_apply j] at h_inner
  rw [← h_inner.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [hχZ ((j.val : ℤ) + (N : ℤ) * m)]
  have hj_mod : (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ZMod N) = j := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  rw [hj_mod, Complex.ofReal_exp]
  congr 1
  congr 1
  push_cast
  field_simp [hN_c0]
  ring

private theorem parityThetaKernel_odd_eq_hurwitz_sum {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .odd1 t =
      (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmaj := (HurwitzZeta.hasSum_int_oddKernel 0 (div_pos ht hN_pos)).summable.norm
  have hsum : Summable (fun n : ℤ =>
      (χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
    refine Summable.of_norm_bounded hmaj fun n => ?_
    rw [hχZ n, norm_mul, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hre : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))).re =
        -Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) := by
      have hc : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
          ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre, add_zero]
    have hn_abs : ‖(n : ℂ)‖ = |(n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hn_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)) (Real.exp_pos _).le
  unfold parityThetaKernel
  rw [int_sumByResidueClasses (N := N) hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_inner := (Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_oddKernel ((j.val : ℝ) / (N : ℝ)) (mul_pos hN_pos ht))).mul_left
      ((N : ℂ) * χ j)
  rw [← ZMod.toAddCircle_apply j] at h_inner
  rw [← mul_assoc, ← h_inner.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [hχZ ((j.val : ℤ) + (N : ℤ) * m)]
  have hj_mod : (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ZMod N) = j := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  rw [hj_mod, Complex.ofReal_mul, Complex.ofReal_exp]
  have hexp_eq :
      Complex.exp (-((Real.pi : ℂ) * (((j.val : ℤ) + (N : ℤ) * m : ℤ) : ℂ) ^ 2 * (t : ℂ) / (N : ℂ))) =
      Complex.exp (((-Real.pi * ((m : ℝ) + (j.val : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) * t) : ℝ) : ℂ)) := by
    congr 1; push_cast; field_simp [hN_c0]; ring
  rw [hexp_eq]
  push_cast
  field_simp [hN_c0]
  ring

private theorem parityThetaKernel_even_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_even : χ.Even) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .even0 (1 / t) =
      ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * parityThetaKernel N χZ .even0 t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_half_ne : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hc_pow : (N : ℂ) ^ (1 / 2 : ℂ) = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hN_pos.le]
  have hg_val : gaussSum χ ZMod.stdAddChar = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr := h_root; unfold DirichletCharacter.rootNumber at hr
    simp only [h_even, ↓reduceIte, pow_zero, div_one, hc_pow] at hr
    exact (div_eq_one_iff_eq hN_half_ne).mp hr
  rw [parityThetaKernel_even_eq_hurwitz_sum hχZ (one_div_pos.mpr ht)]
  have h_cos_sum : ∀ j : ZMod N, HasSum (fun n : ℤ => χ j * (ZMod.stdAddChar (-(j * (-(n : ZMod N)))) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := fun j => by
    have hc := (HurwitzZeta.hasSum_int_cosKernel ((j.val : ℝ) / (N : ℝ)) (div_pos ht hN_pos)).mul_left (χ j)
    rw [← ZMod.toAddCircle_apply j] at hc
    refine hc.congr_fun fun n => ?_; congr 2
    have hstd := ZMod.stdAddChar_coe (N := N) ((j.val : ℤ) * n)
    have hmod : (((j.val : ℤ) * n : ℤ) : ZMod N) = -(j * (-(n : ZMod N))) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_neg]
    rw [hmod] at hstd; rw [hstd]; congr 1; push_cast; ring
  have h_tot_eq : HasSum (fun n : ℤ => (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))))
      (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine (hasSum_sum (s := Finset.univ) fun j _ => h_cos_sum j).congr_fun fun n => (?_ : _ = _).symm
    have hdft : (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) =
        (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ) := by
      rw [show (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) = ZMod.dft χ (-(n : ZMod N)) by
        rw [ZMod.dft_apply]; refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm],
        h_prim.fourierTransform_eq_inv_mul_gaussSum, neg_neg, h_inv, hg_val, hχZ n, mul_comm]
    calc (∑ i : ZMod N, χ i * (ZMod.stdAddChar (-(i * -(n : ZMod N))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
        = (∑ i : ZMod N, χ i * ZMod.stdAddChar (-(i * -(n : ZMod N)))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
          rw [hdft, Complex.ofReal_exp, mul_assoc]; congr 3; push_cast; ring
  have h_fe_sum : (∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [HurwitzZeta.evenKernel_functional_equation]
    have hdiv1 : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [ht.ne', hN_pos.ne']
    have hrpow : (1 / (((N : ℝ) * (1 / t)) ^ (1 / 2 : ℝ)) : ℝ) = t ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.inv_rpow (mul_pos hN_pos (one_div_pos.mpr ht)).le, ← one_div, hdiv1, Real.div_rpow ht.le hN_pos.le]
    rw [hdiv1, hrpow, Complex.ofReal_mul, Complex.ofReal_div]; ring
  rw [h_fe_sum, ← h_tot_eq.tsum_eq, tsum_mul_left]; unfold parityThetaKernel
  calc (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _)
      = ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _) := by ring
    _ = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _ := by rw [div_self hN_half_ne, one_mul]

private theorem parityThetaKernel_odd_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) {t : ℝ} (ht : 0 < t) :
    parityThetaKernel N χZ .odd1 (1 / t) =
      ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * parityThetaKernel N χZ .odd1 t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_half_ne : (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hN_32_ne : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hc_pow : (N : ℂ) ^ (1 / 2 : ℂ) = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hN_pos.le]
  have hg_val : gaussSum χ ZMod.stdAddChar = Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr := h_root; unfold DirichletCharacter.rootNumber at hr
    simp only [h_odd.not_even, ↓reduceIte, pow_one, hc_pow] at hr
    have h1 := (div_eq_one_iff_eq hN_half_ne).mp hr
    linear_combination (div_eq_iff Complex.I_ne_zero).mp h1
  rw [parityThetaKernel_odd_eq_hurwitz_sum hχZ (one_div_pos.mpr ht)]
  have h_sin_sum : ∀ j : ZMod N, HasSum (fun n : ℤ => χ j * (-Complex.I * (n : ℂ) * ZMod.stdAddChar (-(j * (-(n : ZMod N)))) *
      (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
      (χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := fun j => by
    have hs := (HurwitzZeta.hasSum_int_sinKernel ((j.val : ℝ) / (N : ℝ)) (div_pos ht hN_pos)).mul_left (χ j)
    rw [← ZMod.toAddCircle_apply j] at hs
    refine hs.congr_fun fun n => ?_; congr 1; congr 1; congr 1
    have hstd := ZMod.stdAddChar_coe (N := N) ((j.val : ℤ) * n)
    have hmod : (((j.val : ℤ) * n : ℤ) : ZMod N) = -(j * (-(n : ZMod N))) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_neg]
    rw [hmod] at hstd; rw [hstd]; congr 1; push_cast; ring
  have h_tot_eq : HasSum (fun n : ℤ => (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))))
      (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    refine (hasSum_sum (s := Finset.univ) fun j _ => h_sin_sum j).congr_fun fun n => (?_ : _ = _).symm
    have hdft : (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) =
        Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ) := by
      rw [show (∑ j : ZMod N, χ j * ZMod.stdAddChar (-(j * (-(n : ZMod N))))) = ZMod.dft χ (-(n : ZMod N)) by
        rw [ZMod.dft_apply]; refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm],
        h_prim.fourierTransform_eq_inv_mul_gaussSum, neg_neg, h_inv, hg_val, hχZ n]; ring
    calc (∑ i : ZMod N, χ i * (-Complex.I * (n : ℂ) * ZMod.stdAddChar (-(i * -(n : ZMod N))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ)))
        = (-Complex.I * (n : ℂ)) * (∑ i : ZMod N, χ i * ZMod.stdAddChar (-(i * -(n : ZMod N)))) *
            (Real.exp (-Real.pi * (n : ℝ) ^ 2 * (t / (N : ℝ))) : ℂ) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (N : ℂ)))) := by
          rw [hdft, Complex.ofReal_exp]
          have hI : (-Complex.I * (n : ℂ)) * (Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ)) =
              (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((χZ n : ℂ) * (n : ℂ)) := by
            calc (-Complex.I * (n : ℂ)) * (Complex.I * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (χZ n : ℂ))
                = -(Complex.I * Complex.I) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((χZ n : ℂ) * (n : ℂ)) := by ring
              _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((χZ n : ℂ) * (n : ℂ)) := by rw [Complex.I_mul_I]; ring
          rw [hI, mul_assoc]; congr 3; push_cast; ring
  have h_fe_sum : (∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * (1 / t)) : ℂ)) =
      (((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
        (∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / (N : ℝ)) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [HurwitzZeta.oddKernel_functional_equation]
    have hdiv1 : 1 / ((N : ℝ) * (1 / t)) = t / (N : ℝ) := by field_simp [ht.ne', hN_pos.ne']
    have hrpow : (1 / (((N : ℝ) * (1 / t)) ^ (3 / 2 : ℝ)) : ℝ) = t ^ (3 / 2 : ℝ) / (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [one_div, ← Real.inv_rpow (mul_pos hN_pos (one_div_pos.mpr ht)).le, ← one_div, hdiv1, Real.div_rpow ht.le hN_pos.le]
    rw [hdiv1, hrpow, Complex.ofReal_mul, Complex.ofReal_div]; ring
  have hN_pow_id : (N : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    have hr : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    exact_mod_cast hr
  rw [h_fe_sum, ← h_tot_eq.tsum_eq, tsum_mul_left]; unfold parityThetaKernel
  calc (N : ℂ) * ((((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          ((((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _))
      = (((N : ℂ) * (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          (((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _) := by ring
    _ = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∑' n : ℤ, _ := by rw [hN_pow_id, div_self hN_32_ne, one_mul]

private theorem strongFEPair_mellin_eq_two_mul_cosh_Ioi1
    (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (hg : P.g = P.f) (hε : P.ε = 1) (s : ℂ) :
    let w : ℂ := (s + ((P.k : ℂ) - 1 / 2)) / 2
    let expPow : ℂ := (P.k : ℂ) / 2 - 1
    mellin P.f w =
      2 * ∫ t in Set.Ioi (1 : ℝ),
        P.f t * ((t : ℂ) ^ expPow) *
          absorberCoshKernel (s * (1 - s)) ((1 / 2 : ℂ) * (Real.log t : ℂ)) := by
  intro w expPow
  let h_top : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator P.f
  have hf_Ioo : ∀ t : ℝ, 0 < t → t < 1 → P.f t = (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹ := by
    intro t ht0 ht1
    have hinv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
    have hfe := P.h_feq t⁻¹ (Set.mem_Ioi.mpr (inv_pos.mpr ht0))
    rw [one_div, inv_inv, hε, one_mul, hg, smul_eq_mul] at hfe
    have hcp : (((t⁻¹ : ℝ) ^ P.k : ℝ) : ℂ) = (t : ℂ) ^ (-(P.k : ℂ)) := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, Complex.ofReal_cpow ht0.le, Complex.ofReal_neg]
    rw [hfe, hcp]
    simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hinv_gt1)]
  have hmellin_top : ∀ z : ℂ, MellinConvergent h_top z ∧
      mellin h_top z = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * P.f t := by
    intro z
    have hint1 := ((hP.hasMellin z).1).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint_htop : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) • h_top t) (Set.Ioi (0 : ℝ)) := by
      rw [show (fun t : ℝ => (t : ℂ) ^ (z - 1) • h_top t) =
          (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (z - 1) • P.f t) by
        ext t; by_cases ht : 1 < t
        · simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        · simp [h_top, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))],
        IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
      exact hint1
    refine ⟨hint_htop, ?_⟩
    unfold mellin
    rw [show (fun t : ℝ => (t : ℂ) ^ (z - 1) • h_top t) =
        (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (z - 1) * P.f t) by
      ext t; by_cases ht : 1 < t
      · simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · simp [h_top, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))],
      setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  have hmellin_bot : mellin (fun t : ℝ => (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) w =
      mellin h_top ((P.k : ℂ) - w) := by
    have hshift : mellin (fun t : ℝ => (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) w =
        mellin (fun t : ℝ => h_top t⁻¹) (w - (P.k : ℂ)) := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
      simp only [smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ htc]; congr 2; ring
    rw [hshift, mellin_comp_inv]; congr 1; ring
  have hmc_bot : MellinConvergent (fun t : ℝ => (t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) w := by
    have hint_oo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f t) (Set.Ioo (0 : ℝ) 1) :=
      ((hP.hasMellin w).1).mono_set Set.Ioo_subset_Ioi_self
    change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • ((t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹)) (Set.Ioi (0 : ℝ))
    rw [show (fun t : ℝ => (t : ℂ) ^ (w - 1) • ((t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f t) by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem ht, hf_Ioo t ht.1 ht.2]
      · rw [Set.indicator_of_notMem ht]
        have hnot : t⁻¹ ∉ Set.Ioi (1 : ℝ) := fun hgt => by
          have ht0 : 0 < t := inv_pos.mp (by linarith [Set.mem_Ioi.mp hgt])
          exact ht ⟨ht0, (one_lt_inv₀ ht0).mp (Set.mem_Ioi.mp hgt)⟩
        simp [h_top, Set.indicator_of_notMem hnot],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hint_oo
  have hf_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (t : ℂ) ^ (w - 1) • P.f t =
        (t : ℂ) ^ (w - 1) • h_top t +
          (t : ℂ) ^ (w - 1) • ((t : ℂ) ^ (-(P.k : ℂ)) * h_top t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with t ht ht1
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have h1 : h_top t = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le) _
      rw [hf_Ioo t (Set.mem_Ioi.mp ht) hlt, h1, smul_zero, zero_add]
    · have h2 : h_top t⁻¹ = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.mpr (inv_lt_one_of_one_lt₀ hgt).le) _
      rw [h2, mul_zero, smul_zero, add_zero]
      simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  have hsplit : mellin P.f w = mellin h_top w + mellin h_top ((P.k : ℂ) - w) := by
    rw [← hmellin_bot]; unfold mellin
    rw [integral_congr_ae hf_ae, integral_add (hmellin_top w).1 hmc_bot]
  rw [hsplit, (hmellin_top w).2, (hmellin_top ((P.k : ℂ) - w)).2]
  have hint_mk : ∀ z : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * P.f t) (Set.Ioi (1 : ℝ)) := fun z =>
    ((hmellin_top z).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht => by simp [h_top, Set.indicator_of_mem ht]) measurableSet_Ioi
  rw [← integral_add (hint_mk w) (hint_mk ((P.k : ℂ) - w)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [(spectralAbsorberA_critical_line_and_siegel_window s 0 0).1.symm, absorberCoshKernel_eq_cosh, Complex.cosh]
  have hlog_c : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
  have hexp_p : Complex.exp ((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log t : ℂ))) = (t : ℂ) ^ ((s - 1 / 2) / 2) := by
    rw [Complex.cpow_def_of_ne_zero htc, hlog_c]; congr 1; ring
  have hexp_m : Complex.exp (-((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log t : ℂ)))) = (t : ℂ) ^ (-((s - 1 / 2) / 2)) := by
    rw [Complex.cpow_def_of_ne_zero htc, hlog_c]; congr 1; ring
  have hpow1 : (t : ℂ) ^ expPow * (t : ℂ) ^ ((s - 1 / 2) / 2) = (t : ℂ) ^ (w - 1) := by
    rw [← Complex.cpow_add _ _ htc]; congr 1; dsimp only [expPow, w]; ring
  have hpow2 : (t : ℂ) ^ expPow * (t : ℂ) ^ (-((s - 1 / 2) / 2)) = (t : ℂ) ^ ((P.k : ℂ) - w - 1) := by
    rw [← Complex.cpow_add _ _ htc]; congr 1; dsimp only [expPow, w]; ring
  rw [hexp_p, hexp_m]
  calc (t : ℂ) ^ (w - 1) * P.f t + (t : ℂ) ^ ((P.k : ℂ) - w - 1) * P.f t
      = P.f t * ((t : ℂ) ^ expPow * (t : ℂ) ^ ((s - 1 / 2) / 2) +
          (t : ℂ) ^ expPow * (t : ℂ) ^ (-((s - 1 / 2) / 2))) := by
        rw [hpow1, hpow2]; ring
    _ = 2 * (P.f t * (t : ℂ) ^ expPow *
          (((t : ℂ) ^ ((s - 1 / 2) / 2) + (t : ℂ) ^ (-((s - 1 / 2) / 2))) / 2)) := by ring


private theorem continuousOn_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {U : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) : ContinuousOn (fun t => ∑ i ∈ s, f i t) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))).congr fun _ _ => Finset.sum_insert ha

private theorem integrable_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Integrable (fun u => ∑ i ∈ s, f i u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun u => ∑ i ∈ insert a s, f i u) = (f a + fun u => ∑ i ∈ s, f i u) :=
      funext fun _ => Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem integral_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (∫ u in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Set.Ioi (0 : ℝ), f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum_local s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [show (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u from
        funext fun _ => Finset.sum_insert ha,
      integral_add h1 h2, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem isBigO_comp_pos_mul {f : ℝ → ℂ} {N : ℝ} (hN : 0 < N) {r : ℝ}
    (hf : f =O[atTop] fun x : ℝ => x ^ r) :
    (fun t : ℝ => f (N * t)) =O[atTop] fun t : ℝ => t ^ r := by
  refine (hf.comp_tendsto (Filter.Tendsto.const_mul_atTop hN tendsto_id)).trans
    (Asymptotics.IsBigO.of_bound (N ^ r) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hN ht) r),
    abs_of_pos (Real.rpow_pos_of_pos ht r), Real.mul_rpow hN.le ht.le]

/-- **`HYP-RH-03a` Closed (Even Parity): Global Exact Identity Linking `completedCharAbsorber` to Mathlib `DirichletCharacter.completedLFunction`:** -/
theorem completedCharAbsorber_even_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_even : χ.Even) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
    completedCharAbsorber N χZ .even0 (s * (1 - s)) =
      (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hχ_ne1 : χ ≠ 1 := fun h => by
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have hχ0 : χ 0 = 0 := χ.map_zero' (by linarith)
  let K : ℝ → ℂ := fun u => ∑ j : ZMod N, χ j *
    ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
      (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)
  have hK_eq_theta : ∀ t : ℝ, 0 < t → K ((N : ℝ) * t) = parityThetaKernel N χZ .even0 t := fun t ht => by
    rw [parityThetaKernel_even_eq_hurwitz_sum hχZ ht]
    dsimp only [K, HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hzero : (∑ x : ZMod N, χ x * (if ZMod.toAddCircle x = 0 then (1 : ℂ) else 0)) = 0 := by
      simp only [ZMod.toAddCircle_eq_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hχ0]
    rw [hzero, sub_zero]
  have hcont_theta : ContinuousOn (parityThetaKernel N χZ .even0) (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.congr (f := fun t => ∑ j : ZMod N,
        χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)) ?_
      (fun t ht => parityThetaKernel_even_eq_hurwitz_sum hχZ (Set.mem_Ioi.mp ht))
    refine continuousOn_sum_local Finset.univ fun j _ => ContinuousOn.mul continuousOn_const ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      ((HurwitzZeta.continuousOn_evenKernel (ZMod.toAddCircle j)).comp
        (continuous_const.mul continuous_id).continuousOn
        (fun t ht => Set.mem_Ioi.mpr (mul_pos hN_pos (Set.mem_Ioi.mp ht))))
  have htop_theta : ∀ r : ℝ, (fun t : ℝ => parityThetaKernel N χZ .even0 t - 0) =O[atTop] (· ^ r) := fun r => by
    have hsum_o := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (ZMod N))) fun j _ =>
      ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hf_top r).const_mul_left (χ j)
    have hK_top : K =O[atTop] (· ^ r) :=
      hsum_o.congr' (Eventually.of_forall fun u => Finset.sum_apply u Finset.univ _) .rfl
    refine (isBigO_comp_pos_mul (f := K) hN_pos hK_top).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hK_eq_theta t ht).trans (sub_zero _).symm
  let PΘ : WeakFEPair ℂ := {
    f := parityThetaKernel N χZ .even0, g := parityThetaKernel N χZ .even0,
    k := 1 / 2, ε := 1, f₀ := 0, g₀ := 0,
    hf_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hg_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hk := by norm_num, hε := one_ne_zero,
    h_feq := fun x hx => by
      rw [one_mul, smul_eq_mul]
      exact parityThetaKernel_even_feq h_prim h_even h_inv h_root hχZ (Set.mem_Ioi.mp hx),
    hf_top := htop_theta, hg_top := htop_theta }
  have hStrong : IsStrongFEPair PΘ := ⟨rfl, rfl⟩
  let LHS : ℂ → ℂ := fun z => completedCharAbsorber N χZ .even0 (z * (1 - z))
  let RHS : ℂ → ℂ := fun z => (N : ℂ) ^ (z / 2) * DirichletCharacter.completedLFunction χ z
  have hχZ0 : χZ 0 = 0 := by have h1 := hχZ 0; rw [Int.cast_zero, hχ0] at h1; exact_mod_cast h1
  have hB : ∃ C : ℝ, ∀ n : ℤ, |(χZ n : ℝ)| ≤ C := ⟨1, fun n => by
    have h1 : ‖(χZ n : ℂ)‖ ≤ 1 := by rw [hχZ n]; exact χ.norm_le_one _
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at h1⟩
  have hLHS_diff : Differentiable ℂ LHS :=
    ((completedAbsorbers_entire (by linarith : 1 ≤ N) .even0 hχZ0 hB).2).comp
      (differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id))
  have hRHS_diff : Differentiable ℂ RHS :=
    ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hN_c0)).mul
      (DirichletCharacter.differentiable_completedLFunction hχ_ne1)
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → LHS z = RHS z := fun z hz => by
    have hsplit := strongFEPair_mellin_eq_two_mul_cosh_Ioi1 PΘ hStrong rfl rfl z
    dsimp only [PΘ] at hsplit
    rw [show (z + ((1 / 2 : ℝ) - 1 / 2)) / 2 = z / 2 by push_cast; ring,
      show ((1 / 2 : ℝ) : ℂ) / 2 - 1 = -(3 / 4 : ℂ) by push_cast; ring] at hsplit
    have hm_resc : mellin (parityThetaKernel N χZ .even0) (z / 2) = (N : ℂ) ^ (-(z / 2)) * mellin K (z / 2) := by
      have hcongr : mellin (parityThetaKernel N χZ .even0) (z / 2) = mellin (fun t => K ((N : ℝ) * t)) (z / 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          dsimp only; rw [← hK_eq_theta t (Set.mem_Ioi.mp ht)]
      rw [hcongr, mellin_comp_mul_left K (z / 2) hN_pos, Complex.ofReal_natCast, smul_eq_mul]
    have hz2 : (1 / 2 : ℝ) < (z / 2).re := by simp only [Complex.div_ofNat_re]; linarith
    have hmK : mellin K (z / 2) =
        2 * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) z := by
      unfold mellin K
      have hint_j : ∀ j ∈ (Finset.univ : Finset (ZMod N)), Integrable (fun u : ℝ =>
          (u : ℂ) ^ (z / 2 - 1) • (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀))) (volume.restrict (Set.Ioi (0 : ℝ))) := fun j _ => by
        have hm_j := ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hasMellin hz2).1
        change Integrable _ _ at hm_j
        exact (hm_j.const_mul (χ j)).congr
          (Eventually.of_forall fun _ => by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
      rw [show (fun u : ℝ => (u : ℂ) ^ (z / 2 - 1) • ∑ j : ZMod N,
          χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) =
          fun u : ℝ => ∑ j : ZMod N, (u : ℂ) ^ (z / 2 - 1) •
            (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
              (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀)) from funext fun _ => Finset.smul_sum,
        integral_sum_local Finset.univ hint_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm_j := ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).hasMellin hz2).2
      have hpull : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z / 2 - 1) •
          (χ j * ((HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀))) =
          χ j * mellin (fun u => (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f₀) (z / 2) := by
        unfold mellin; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [smul_eq_mul, mul_left_comm]
      rw [hpull, hm_j, HurwitzZeta.completedHurwitzZetaEven]; ring
    dsimp only [LHS, RHS]
    rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_even h_even.to_fun]
    have hpow_N : (N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ z = (N : ℂ) ^ (z / 2) := by
      rw [← Complex.cpow_add _ _ hN_c0]; congr 1; ring
    have hN_cancel : (N : ℂ) ^ z * (N : ℂ) ^ (-z) = 1 := by
      rw [← Complex.cpow_add _ _ hN_c0, add_neg_cancel, Complex.cpow_zero]
    refine mul_left_cancel₀ two_ne_zero ?_
    dsimp only [completedCharAbsorber]
    rw [← hsplit, hm_resc, hmK]
    set S := ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) z
    calc (N : ℂ) ^ (-(z / 2)) * (2 * S)
        = 2 * ((N : ℂ) ^ (-(z / 2)) * (((N : ℂ) ^ z * (N : ℂ) ^ (-z)) * S)) := by rw [hN_cancel]; ring
      _ = 2 * (((N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ z) * ((N : ℂ) ^ (-z) * S)) := by ring
      _ = 2 * ((N : ℂ) ^ (z / 2) * ((N : ℂ) ^ (-z) * S)) := by rw [hpow_N]
  rw [← analyticOnNhd_univ_iff_differentiable] at hLHS_diff hRHS_diff
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  exact congr_fun (hLHS_diff.eq_of_eventuallyEq hRHS_diff (eventually_of_mem hV heq_gt1)) s

/-- **`HYP-RH-03a` Closed (Odd Parity): Global Exact Identity Linking `completedCharAbsorber` to Mathlib `DirichletCharacter.completedLFunction`:** -/
theorem completedCharAbsorber_odd_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
    completedCharAbsorber N χZ .odd1 (s * (1 - s)) =
      (N : ℂ) ^ ((s + 1) / 2) * DirichletCharacter.completedLFunction χ s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  let K : ℝ → ℂ := fun u =>
    (N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u
  have hK_eq_theta : ∀ t : ℝ, 0 < t → K ((N : ℝ) * t) = parityThetaKernel N χZ .odd1 t := fun t ht => by
    rw [parityThetaKernel_odd_eq_hurwitz_sum hχZ ht]
    dsimp only [K, HurwitzZeta.hurwitzOddFEPair, Function.comp_apply]
  have hcont_theta : ContinuousOn (parityThetaKernel N χZ .odd1) (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.congr (f := fun t => (N : ℂ) * ∑ j : ZMod N,
        χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)) ?_
      (fun t ht => parityThetaKernel_odd_eq_hurwitz_sum hχZ (Set.mem_Ioi.mp ht))
    refine ContinuousOn.mul continuousOn_const
      (continuousOn_sum_local Finset.univ fun j _ => ContinuousOn.mul continuousOn_const ?_)
    exact Complex.continuous_ofReal.comp_continuousOn
      ((HurwitzZeta.continuousOn_oddKernel (ZMod.toAddCircle j)).comp
        (continuous_const.mul continuous_id).continuousOn
        (fun t ht => Set.mem_Ioi.mpr (mul_pos hN_pos (Set.mem_Ioi.mp ht))))
  have htop_theta : ∀ r : ℝ, (fun t : ℝ => parityThetaKernel N χZ .odd1 t - 0) =O[atTop] (· ^ r) := fun r => by
    have hsum_o := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (ZMod N))) fun j _ => by
      have hj := (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).hf_top r
      simp only [HurwitzZeta.hurwitzOddFEPair_f₀, sub_zero] at hj
      exact hj.const_mul_left (χ j)
    have hK_top : K =O[atTop] (· ^ r) :=
      (hsum_o.const_mul_left (N : ℂ)).congr'
        (Eventually.of_forall fun u => by dsimp only [K]; rw [Finset.sum_apply]) .rfl
    refine (isBigO_comp_pos_mul (f := K) hN_pos hK_top).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hK_eq_theta t ht).trans (sub_zero _).symm
  let PΘ : WeakFEPair ℂ := {
    f := parityThetaKernel N χZ .odd1, g := parityThetaKernel N χZ .odd1,
    k := 3 / 2, ε := 1, f₀ := 0, g₀ := 0,
    hf_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hg_int := hcont_theta.locallyIntegrableOn measurableSet_Ioi,
    hk := by norm_num, hε := one_ne_zero,
    h_feq := fun x hx => by
      rw [one_mul, smul_eq_mul]
      exact parityThetaKernel_odd_feq h_prim h_odd h_inv h_root hχZ (Set.mem_Ioi.mp hx),
    hf_top := htop_theta, hg_top := htop_theta }
  have hStrong : IsStrongFEPair PΘ := ⟨rfl, rfl⟩
  have hsplit := strongFEPair_mellin_eq_two_mul_cosh_Ioi1 PΘ hStrong rfl rfl s
  dsimp only [PΘ] at hsplit
  rw [show (s + ((3 / 2 : ℝ) - 1 / 2)) / 2 = (s + 1) / 2 by push_cast; ring,
    show ((3 / 2 : ℝ) : ℂ) / 2 - 1 = -(1 / 4 : ℂ) by push_cast; ring] at hsplit
  have hm_resc : mellin (parityThetaKernel N χZ .odd1) ((s + 1) / 2) =
      (N : ℂ) ^ (-((s + 1) / 2)) * mellin K ((s + 1) / 2) := by
    have hcongr : mellin (parityThetaKernel N χZ .odd1) ((s + 1) / 2) =
        mellin (fun t => K ((N : ℝ) * t)) ((s + 1) / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        dsimp only; rw [← hK_eq_theta t (Set.mem_Ioi.mp ht)]
    rw [hcongr, mellin_comp_mul_left K ((s + 1) / 2) hN_pos, Complex.ofReal_natCast, smul_eq_mul]
  have hmK : mellin K ((s + 1) / 2) =
      2 * (N : ℂ) * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s := by
    unfold mellin K
    have hint_j : ∀ j ∈ (Finset.univ : Finset (ZMod N)), Integrable (fun u : ℝ =>
        (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) (volume.restrict (Set.Ioi (0 : ℝ))) := fun j _ => by
      have hm_j := ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((s + 1) / 2)).1
      change Integrable _ _ at hm_j
      exact (hm_j.const_mul (χ j)).congr
        (Eventually.of_forall fun _ => by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
    have hsum_fn : (fun u : ℝ => (u : ℂ) ^ ((s + 1) / 2 - 1) •
        ((N : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
        fun u : ℝ => (N : ℂ) * ∑ j : ZMod N, (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u) := by
      ext u; simp only [smul_eq_mul]; rw [← mul_assoc, mul_comm ((u : ℂ) ^ _), mul_assoc, Finset.mul_sum]
    have hint_pull : (∫ u in Set.Ioi (0 : ℝ), (N : ℂ) * ∑ j : ZMod N, (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
        (N : ℂ) * ∫ u in Set.Ioi (0 : ℝ), ∑ j : ZMod N, (u : ℂ) ^ ((s + 1) / 2 - 1) •
          (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u) :=
      integral_const_mul (N : ℂ) _
    rw [hsum_fn, hint_pull, integral_sum_local Finset.univ hint_j,
      show 2 * (N : ℂ) * ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s =
        (N : ℂ) * ∑ j : ZMod N, 2 * (χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s) by
        rw [mul_comm (2 : ℂ) (N : ℂ), mul_assoc, Finset.mul_sum]]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hm_j := ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((s + 1) / 2)).2
    have hpull : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((s + 1) / 2 - 1) •
        (χ j * (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f u)) =
        χ j * mellin (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f ((s + 1) / 2) := by
      unfold mellin; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [smul_eq_mul, mul_left_comm]
    rw [hpull, hm_j, HurwitzZeta.completedHurwitzZetaOdd]; ring
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd h_odd.to_fun]
  have hpow_N : (N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ s = (N : ℂ) ^ ((s + 1) / 2) := by
    calc (N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ s
        = (N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) ^ (1 : ℂ) * (N : ℂ) ^ s := by rw [Complex.cpow_one]
      _ = (N : ℂ) ^ ((s + 1) / 2) := by
        rw [← Complex.cpow_add _ _ hN_c0, ← Complex.cpow_add _ _ hN_c0]; congr 1; ring
  have hN_cancel : (N : ℂ) ^ s * (N : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ hN_c0, add_neg_cancel, Complex.cpow_zero]
  refine mul_left_cancel₀ two_ne_zero ?_
  dsimp only [completedCharAbsorber]
  rw [← hsplit, hm_resc, hmK]
  set S := ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s
  calc (N : ℂ) ^ (-((s + 1) / 2)) * (2 * (N : ℂ) * S)
      = 2 * ((N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (((N : ℂ) ^ s * (N : ℂ) ^ (-s)) * S)) := by rw [hN_cancel]; ring
    _ = 2 * (((N : ℂ) ^ (-((s + 1) / 2)) * (N : ℂ) * (N : ℂ) ^ s) * ((N : ℂ) ^ (-s) * S)) := by ring
    _ = 2 * ((N : ℂ) ^ ((s + 1) / 2) * ((N : ℂ) ^ (-s) * S)) := by rw [hpow_N]

/-- **Direct Siegel-Zero Exclusion Consumer on `DirichletCharacter.LFunction χ` from `completedCharAbsorber` Positivity:** -/
theorem dirichlet_LFunction_nonzero_on_real_critical_interval_of_charAbsorber_positivity
    {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N))
    (h_pos : NoSiegelZeroPositivityContract
      (completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)))
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
    DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have habs_ne : completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)
      ((σ : ℂ) * (1 - (σ : ℂ))) ≠ 0 := by
    rw [show (σ : ℂ) * (1 - (σ : ℂ)) = ((σ * (1 - σ) : ℝ) : ℂ) by push_cast; rfl]
    exact conditional_no_siegel_zero_of_absorber_positivity h_pos hσ_lo hσ_hi
  intro hz
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (σ : ℂ) (Or.inl hσ0)] at hz
  rcases χ.even_or_odd with he | ho
  · simp only [he, ↓reduceIte] at habs_ne
    rw [completedCharAbsorber_even_eq_completedLFunction hN2 h_prim he h_inv h_root hχZ] at habs_ne
    rw [he.gammaFactor_def] at hz
    have hc0 := (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hc0, mul_zero] at habs_ne; exact habs_ne rfl
  · simp only [ho.not_even, ↓reduceIte] at habs_ne
    rw [completedCharAbsorber_odd_eq_completedLFunction hN2 h_prim ho h_inv h_root hχZ] at habs_ne
    rw [ho.gammaFactor_def] at hz
    have hc0 := (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hc0, mul_zero] at habs_ne; exact habs_ne rfl

/-! ### Concrete Non-Vacuous Instantiations of `SiegelZeroParityInterface` (`HYP-RH-05`) -/

/-- **Unconditional Principal-Modulus (`q = 1`) Heath-Brown Dichotomy Witness (`Or.inl` via `#123`):** -/
def principalSiegelZeroParityInterface {β₀ : ℝ} (h_lo : 1 / 2 < β₀) (h_hi : β₀ < 1) :
    SiegelZeroParityInterface 1 (fun _ => 1) where
  betaLower := β₀
  h_window := ⟨h_lo, h_hi⟩
  noExceptionalZero := ∀ σ : ℝ, β₀ ≤ σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0
  parityBypassWitness := True
  h_dichotomy := Or.inl fun _ hβ h1 =>
    completedXiAbsorber_nonzero_on_real_critical_interval (lt_of_lt_of_le h_lo hβ) h1

/-- **Unconditional Stage 7 `#097` `ParityBypassCertificate` Instantiation of `SiegelZeroParityInterface` (`Or.inr`):** -/
def siegelZeroParityInterface_of_parityBypass (q : ℕ) (χ : ℕ → ℤ)
    {β₀ : ℝ} (h_lo : 1 / 2 < β₀) (h_hi : β₀ < 1)
    (cert : Operations.OvercomingSelbergParity.ParityBypassCertificate) :
    SiegelZeroParityInterface q χ where
  betaLower := β₀
  h_window := ⟨h_lo, h_hi⟩
  noExceptionalZero := False
  parityBypassWitness := 1 ≤ cert.N_winners
  h_dichotomy := Or.inr (discrete_parity_bypass_independent_of_siegel_gate cert)

/-- **Character-Absorber Positivity Instantiation of `SiegelZeroParityInterface` (`Or.inl` for Real Primitive `χ`):** -/
def siegelZeroParityInterface_of_charAbsorber_positivity {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) (χZ : ℤ → ℤ)
    (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N))
    (h_pos : NoSiegelZeroPositivityContract
      (completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)))
    {β₀ : ℝ} (h_lo : 1 / 2 < β₀) (h_hi : β₀ < 1) :
    SiegelZeroParityInterface N (fun n => χZ n) where
  betaLower := β₀
  h_window := ⟨h_lo, h_hi⟩
  noExceptionalZero := ∀ σ : ℝ, β₀ ≤ σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0
  parityBypassWitness := False
  h_dichotomy := Or.inl fun _ hβ h1 =>
    dirichlet_LFunction_nonzero_on_real_critical_interval_of_charAbsorber_positivity
      hN2 h_prim h_inv h_root hχZ h_pos (lt_of_lt_of_le h_lo hβ) h1

/-! ### Exact Degree-1 & Degree-2 Turán–Jensen Hyperbolicity & Prime-Power Functional (`HYP-RH-01a`, `HYP-RH-02`) -/

/-- **Unconditional Hyperbolicity of Degree-1 Jensen Polynomials (`γ(n+1) ≠ 0`):** -/
theorem jensenPoly_deg1_hyperbolic {γ : ℕ → ℝ} {n : ℕ} (h_lead : γ (n + 1) ≠ 0) :
    IsHyperbolicRealPoly (jensenPoly γ 1 n) := by
  intro z hz; unfold jensenPoly at hz
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hz
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
    pow_zero, pow_one, mul_one, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, real_smul, mul_one] at hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add, Complex.zero_im] at him
  exact (mul_eq_zero.mp him).resolve_left h_lead

/-- **Exact Degree-2 Jensen Hyperbolicity $\iff$ Classical Turán–Jensen Log-Concavity `γ(n) γ(n+2) ≤ γ(n+1)^2`:** -/
theorem jensenPoly_deg2_hyperbolic_iff_turan {γ : ℕ → ℝ} {n : ℕ} (h_lead : γ (n + 2) ≠ 0) :
    IsHyperbolicRealPoly (jensenPoly γ 2 n) ↔ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 := by
  have heval : ∀ z : ℂ, Polynomial.aeval z (jensenPoly γ 2 n) =
      (γ n : ℂ) + 2 * (γ (n + 1) : ℂ) * z + (γ (n + 2) : ℂ) * z ^ 2 := fun z => by
    unfold jensenPoly
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero]
    have hc0 : (Nat.choose 2 0 : ℝ) = 1 := by norm_num
    have hc1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    have hc2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    simp only [hc0, hc1, hc2, pow_zero, pow_one, map_add, map_mul, map_pow, map_one,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, real_smul]
    push_cast; ring
  constructor
  · intro h_hyp
    by_contra h_neg
    let D : ℝ := γ n * γ (n + 2) - γ (n + 1) ^ 2
    have hD_pos : 0 < D := sub_pos.mpr (lt_of_not_ge h_neg)
    let z : ℂ := ((-γ (n + 1) / γ (n + 2) : ℝ) : ℂ) + ((Real.sqrt D / γ (n + 2) : ℝ) : ℂ) * Complex.I
    have hlead_c : (γ (n + 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_lead
    have hroot : Polynomial.aeval z (jensenPoly γ 2 n) = 0 := by
      rw [heval z]
      have hsq_D : ((Real.sqrt D : ℂ)) ^ 2 = (D : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hD_pos.le]
      have h_az : (γ (n + 2) : ℂ) * z = -(γ (n + 1) : ℂ) + (Real.sqrt D : ℂ) * Complex.I := by
        dsimp only [z]; push_cast; field_simp [hlead_c]
      have hmul0 : (γ (n + 2) : ℂ) * ((γ n : ℂ) + 2 * (γ (n + 1) : ℂ) * z + (γ (n + 2) : ℂ) * z ^ 2) = 0 := by
        calc (γ (n + 2) : ℂ) * ((γ n : ℂ) + 2 * (γ (n + 1) : ℂ) * z + (γ (n + 2) : ℂ) * z ^ 2)
            = (γ n : ℂ) * (γ (n + 2) : ℂ) + 2 * (γ (n + 1) : ℂ) * ((γ (n + 2) : ℂ) * z) +
                ((γ (n + 2) : ℂ) * z) ^ 2 := by ring
          _ = (γ n : ℂ) * (γ (n + 2) : ℂ) - (γ (n + 1) : ℂ) ^ 2 +
                ((Real.sqrt D : ℂ)) ^ 2 * (Complex.I * Complex.I) := by rw [h_az]; ring
          _ = 0 := by rw [hsq_D, Complex.I_mul_I]; dsimp only [D]; push_cast; ring
      exact (mul_eq_zero.mp hmul0).resolve_left hlead_c
    have him0 := h_hyp z hroot
    rw [show z.im = Real.sqrt D / γ (n + 2) by dsimp only [z]; simp] at him0
    exact (div_ne_zero (Real.sqrt_pos.mpr hD_pos).ne' h_lead) him0
  · intro h_turan z hz
    rw [heval z] at hz
    let w : ℂ := (γ (n + 2) : ℂ) * z + (γ (n + 1) : ℂ)
    have hw_sq : w ^ 2 = ((γ (n + 1) ^ 2 - γ n * γ (n + 2) : ℝ) : ℂ) := by
      dsimp only [w]; push_cast; linear_combination (γ (n + 2) : ℂ) * hz
    have h_im_sq : (w ^ 2).im = 0 := by rw [hw_sq, Complex.ofReal_im]
    have h_re_sq : 0 ≤ (w ^ 2).re := by rw [hw_sq, Complex.ofReal_re]; linarith
    rw [sq, Complex.mul_im] at h_im_sq; rw [sq, Complex.mul_re] at h_re_sq
    have hw_im0 : w.im = 0 := by
      by_contra h_ne
      have hw_re0 : w.re = 0 := by
        have := (mul_eq_zero.mp (show (2 * w.re) * w.im = 0 by linarith)).resolve_right h_ne; linarith
      rw [hw_re0] at h_re_sq; linarith [mul_self_pos.mpr h_ne]
    rw [show w.im = γ (n + 2) * z.im by dsimp only [w]; simp] at hw_im0
    exact (mul_eq_zero.mp hw_im0).resolve_left h_lead

/-- **`AllJensenHyperbolicContract` Unconditionally Implies All Degree-2 Turán Inequalities:** -/
theorem allJensenHyperbolic_imp_turan_inequality {γ : ℕ → ℝ}
    (h : AllJensenHyperbolicContract γ) (n : ℕ) (h_lead : γ (n + 2) ≠ 0) :
    γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 :=
  (jensenPoly_deg2_hyperbolic_iff_turan h_lead).mp (h 2 n (by norm_num))

/-- **Concrete Single-Source Prime-Power Hermitian Functional Inhabits `WeilExplicitPositivityContract` (`#120` → `#123`):** -/
theorem singleSourcePrimePowerEnergy_satisfies_weilPositivityContract (N_cut : ℕ) :
    WeilExplicitPositivityContract (singleSourcePrimePowerEnergy N_cut) :=
  fun f _ => (singleSourcePrimePowerEnergy_support_and_nonneg N_cut f).2

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
