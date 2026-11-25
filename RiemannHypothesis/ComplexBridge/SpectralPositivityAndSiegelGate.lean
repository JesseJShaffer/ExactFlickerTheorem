module

public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge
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

/-! ### Exact `completedCharAbsorber` $\leftrightarrow$ `DirichletCharacter.completedLFunction` Bridge (`HYP-RH-03a`, via `#152`) -/

/-- **`HYP-RH-03a` Closed (Even Parity): Global Exact Identity Linking `completedCharAbsorber` to Mathlib `DirichletCharacter.completedLFunction`:** -/
theorem completedCharAbsorber_even_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_even : χ.Even) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
    completedCharAbsorber N χZ .even0 (s * (1 - s)) =
      (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s :=
  DirichletMellinAbsorberBridge.completedCharAbsorber_even_eq_completedLFunction_bridge
    hN2 h_prim h_even h_inv h_root hχZ s

/-- **`HYP-RH-03a` Closed (Odd Parity): Global Exact Identity Linking `completedCharAbsorber` to Mathlib `DirichletCharacter.completedLFunction`:** -/
theorem completedCharAbsorber_odd_eq_completedLFunction {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_odd : χ.Odd) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) (s : ℂ) :
    completedCharAbsorber N χZ .odd1 (s * (1 - s)) =
      (N : ℂ) ^ ((s + 1) / 2) * DirichletCharacter.completedLFunction χ s :=
  DirichletMellinAbsorberBridge.completedCharAbsorber_odd_eq_completedLFunction_bridge
    hN2 h_prim h_odd h_inv h_root hχZ s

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
