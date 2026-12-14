module

public import RiemannHypothesis.Research.ClockToThetaComplexAnchorBridge
public import RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
public import RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine

/-!
# Universal Epstein Complex Gamma Anchor (All Odd Real Primitive `ℚ(√-D)`, `0 < Re(A)`)

Constructs `epsteinComplexWaveS D χZ A` across `{A : ℂ | 0 < A.re}` (`S_D(t) = t^{-1/2} g_D(log t)`),
proves `S_D(1 / t) = t S_D(t) + C_D (t - 1)`, instantiates `lambdaDedekindComplexAnchor` &
`xiDedekindComplexAnchor` via `WeightOneComplexGammaAnchorEngine`, proves `(s, A) ↔ (1 - s, 1 / A)`
duality + global `A`-invariance + `∂_A ≡ 0` + entirety in `s`, and lifts
`EpsteinThetaInvolutionAndMellinBridge.integral_dedekindQuadExpKernel_cosh_eq_zeta_L` via the
Analytic Identity Theorem to `s(s - 1) (√D / (2π))^s Γ(s) ζ(s) L(s, χ)` on `{0 < s.re ∧ s ≠ 1}`.
-/

/-- Complex weight-1 WaveSet–Lambert kernel `S_D(A) = ∑_{k ≥ 1} r_D(k) exp(-2π k A / √D)`. -/
noncomputable def epsteinComplexWaveS (D : ℕ) (χZ : ℤ → ℤ) (A : ℂ) : ℂ :=
  ∑' k : ℕ, ((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
    Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)

/-- Complex derivative `S_D'(A)` on `{A : ℂ | 0 < A.re}`. -/
noncomputable def epsteinComplexWaveSDeriv (D : ℕ) (χZ : ℤ → ℤ) (A : ℂ) : ℂ :=
  ∑' k : ℕ, -((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) *
    ((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
    Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)

/-- Un-multiplied universal Epstein Complex Gamma Anchor `Λ_D(s; A)` (`0 < A.re`). -/
noncomputable def lambdaDedekindComplexAnchor (D : ℕ) (χZ : ℤ → ℤ) (s A : ℂ) : ℂ :=
  weightOneLambdaAnchor (epsteinComplexWaveS D χZ) (epsteinClassConstantC D χZ : ℂ) s A

/-- Cleared entire universal Epstein Complex Gamma Anchor `Ξ_D(s; A)` (`0 < A.re`). -/
noncomputable def xiDedekindComplexAnchor (D : ℕ) (χZ : ℤ → ℤ) (s A : ℂ) : ℂ :=
  weightOneXiAnchor (epsteinComplexWaveS D χZ) (epsteinClassConstantC D χZ : ℂ) s A

theorem epsteinComplexWaveS_hol_and_decay {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) :
    (∀ A : ℂ, 0 < A.re → HasDerivAt (epsteinComplexWaveS D χZ) (epsteinComplexWaveSDeriv D χZ A) A) ∧
    (∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ A : ℂ, δ ≤ A.re → ‖epsteinComplexWaveS D χZ A‖ ≤ M * Real.exp (-α * A.re) ∧
        ‖epsteinComplexWaveSDeriv D χZ A‖ ≤ M * Real.exp (-α * A.re)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hsqD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set α₀ : ℝ := Real.pi / Real.sqrt (D : ℝ)
  have hα₀ : 0 < α₀ := div_pos Real.pi_pos hsqD
  have hqbd := (quadDivisorSum_props h1 habs).2
  have hterm_norm : ∀ (k : ℕ) {A : ℂ}, 0 < A.re →
      ‖((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.exp (-(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A.re)) := fun k {A} _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A).re =
        -(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A.re) := by
      rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im]
      dsimp only [α₀]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (by simpa using hqbd (k + 1)) (Real.exp_pos _).le
  have hexp_split : ∀ (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {A : ℂ} (hA : δ ≤ A.re),
      Real.exp (-(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A.re)) ≤
        Real.exp (-α₀ * A.re) * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ))) := fun k δ hδ A hA => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hA0 : 0 ≤ A.re := le_trans hδ.le hA
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h1 : α₀ * A.re ≤ α₀ * ((k + 1 : ℕ) : ℝ) * A.re := by
      have ht := mul_le_mul_of_nonneg_right hk1 hA0; rw [one_mul] at ht
      calc α₀ * A.re ≤ α₀ * (((k + 1 : ℕ) : ℝ) * A.re) := mul_le_mul_of_nonneg_left ht hα₀.le
        _ = _ := by ring
    have h2 : α₀ * δ * ((k + 1 : ℕ) : ℝ) ≤ α₀ * ((k + 1 : ℕ) : ℝ) * A.re := by
      have ht := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      calc α₀ * δ * ((k + 1 : ℕ) : ℝ) = α₀ * (((k + 1 : ℕ) : ℝ) * δ) := by ring
        _ ≤ α₀ * (((k + 1 : ℕ) : ℝ) * A.re) := mul_le_mul_of_nonneg_left ht hα₀.le
        _ = _ := by ring
    linarith
  have hdecay_aux : ∀ (d : ℕ) {r : ℝ} (hr : 0 < r),
      Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-(α₀ * r * ((k + 1 : ℕ) : ℝ)))) := by
    intro d r hr
    have hs := summable_nat_pow_exp_neg_lin_engine d (z₀ := α₀ * r) (mul_pos hα₀ hr)
    exact (hs.comp_injective Nat.succ_injective).congr fun k => by
      dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one]; ring_nf
  refine ⟨fun A₀ hA₀ => ?_, fun δ hδ => ?_⟩
  · set r : ℝ := A₀.re / 2
    have hr : 0 < r := half_pos hA₀
    have hball_re : ∀ A ∈ Metric.ball A₀ r, r ≤ A.re := fun A hA => by
      have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (A - A₀))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hA))
      rw [Complex.sub_re] at hd; dsimp only [r] at hd ⊢; linarith
    let u : ℕ → ℝ := fun k => (2 * α₀) * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(α₀ * r * ((k + 1 : ℕ) : ℝ))))
    have hu : Summable u := (hdecay_aux 2 hr).mul_left (2 * α₀)
    have hmaj0 : Summable (fun k : ℕ =>
        Real.exp (-α₀ * A₀.re) * (((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(α₀ * A₀.re * ((k + 1 : ℕ) : ℝ))))) :=
      (hdecay_aux 1 hA₀).mul_left (Real.exp (-α₀ * A₀.re))
    have hS0 : Summable (fun k : ℕ => ((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A₀)) :=
      Summable.of_norm_bounded hmaj0 fun k => by
        refine (hterm_norm k hA₀).trans ?_
        calc ((k + 1 : ℕ) : ℝ) * Real.exp (-(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A₀.re))
            ≤ ((k + 1 : ℕ) : ℝ) * (Real.exp (-α₀ * A₀.re) * Real.exp (-(α₀ * A₀.re * ((k + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hexp_split k hA₀ le_rfl) (Nat.cast_nonneg _)
          _ = _ := by rw [pow_one]; ring
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun k A => ((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A))
      (g' := fun k A => -((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) *
        ((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A))
      hu Metric.isOpen_ball (convex_ball A₀ r).isPreconnected
      (fun k A _ => ((((hasDerivAt_id' A).const_mul
        (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ))).cexp).const_mul _).congr_deriv
        (by ring))
      (fun k A hA => by
        have hA_le := hball_re A hA
        have hA_pos : 0 < A.re := lt_of_lt_of_le hr hA_le
        rw [mul_assoc, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have ht := hterm_norm k hA_pos
        have hex := hexp_split k hr hA_le
        have he1 : Real.exp (-α₀ * A.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) *
              ‖((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
                Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)‖
            ≤ (2 * α₀ * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) *
                Real.exp (-(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A.re))) := by
              refine mul_le_mul ?_ ht (norm_nonneg _) (by positivity)
              dsimp only [α₀]; apply le_of_eq; ring
          _ ≤ (2 * α₀ * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) *
                (1 * Real.exp (-(α₀ * r * ((k + 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hex.trans (mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le)) (Nat.cast_nonneg _)) (by positivity)
          _ = u k := by dsimp only [u]; ring)
      (Metric.mem_ball_self hr) hS0 (Metric.mem_ball_self hr)
  · set C₁ : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ)))
    set C₂ : ℝ := (2 * α₀) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ)))
    have hC₁ : 0 ≤ C₁ := tsum_nonneg fun _ => by positivity
    have hC₂ : 0 ≤ C₂ := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    refine ⟨max C₁ C₂, α₀, by positivity, hα₀, fun A hA => ?_⟩
    have hA_pos : 0 < A.re := lt_of_lt_of_le hδ hA
    refine ⟨?_, ?_⟩
    · have hmaj : Summable (fun k : ℕ => Real.exp (-α₀ * A.re) *
          (((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ))))) :=
        (hdecay_aux 1 hδ).mul_left _
      have hle : ∀ k : ℕ, ‖((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)‖ ≤
          Real.exp (-α₀ * A.re) * (((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ)))) := fun k => by
        refine (hterm_norm k hA_pos).trans ?_
        calc ((k + 1 : ℕ) : ℝ) * Real.exp (-(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A.re))
            ≤ ((k + 1 : ℕ) : ℝ) * (Real.exp (-α₀ * A.re) * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hexp_split k hδ hA) (Nat.cast_nonneg _)
          _ = _ := by rw [pow_one]; ring
      have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle hsm hmaj).trans ?_)
      rw [tsum_mul_left, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hmaj : Summable (fun k : ℕ => (2 * α₀ * Real.exp (-α₀ * A.re)) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ))))) :=
        (hdecay_aux 2 hδ).mul_left _
      have hle : ∀ k : ℕ, ‖-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) *
          ((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)‖ ≤
          (2 * α₀ * Real.exp (-α₀ * A.re)) *
            (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ)))) := fun k => by
        rw [mul_assoc, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) *
              ‖((quadDivisorSum χZ (k + 1) : ℝ) : ℂ) *
                Complex.exp (-((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * A)‖
            ≤ (2 * α₀ * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) *
                Real.exp (-(2 * α₀ * ((k + 1 : ℕ) : ℝ) * A.re))) := by
              refine mul_le_mul ?_ (hterm_norm k hA_pos) (norm_nonneg _) (by positivity)
              dsimp only [α₀]; apply le_of_eq; ring
          _ ≤ (2 * α₀ * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) *
                (Real.exp (-α₀ * A.re) * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_split k hδ hA) (Nat.cast_nonneg _)) (by positivity)
          _ = _ := by ring
      have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle hsm hmaj).trans ?_)
      rw [tsum_mul_left]
      calc (2 * α₀ * Real.exp (-α₀ * A.re)) *
            (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(α₀ * δ * ((k + 1 : ℕ) : ℝ))))
          = C₂ * Real.exp (-α₀ * A.re) := by dsimp only [C₂]; ring
        _ ≤ max C₁ C₂ * Real.exp (-α₀ * A.re) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem epsteinComplexWaveS_real_eq (D : ℕ) (χZ : ℤ → ℤ) {t : ℝ} (ht : 0 < t) :
    epsteinComplexWaveS D χZ (t : ℂ) =
      (((Real.exp (-(Real.log t / 2)) * epsteinWaveG D χZ (Real.log t)) : ℝ) : ℂ) := by
  rw [epsteinWaveG_eq_polySeries]
  unfold epsteinComplexWaveS epsteinPolySeries
  rw [← tsum_mul_left, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  rw [show -((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) : ℝ) : ℂ) * (t : ℂ) =
      ((-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * t) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1; simp only [mul_one]
  rw [show -(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * t) =
      -(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (Real.log t)) by rw [Real.exp_log ht]]
  have he : Real.exp (-(Real.log t / 2)) * Real.exp (Real.log t / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc quadDivisorSum χZ (k + 1) * Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (Real.log t)))
      = (Real.exp (-(Real.log t / 2)) * Real.exp (Real.log t / 2)) *
          (quadDivisorSum χZ (k + 1) * Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (Real.log t)))) := by
          rw [he, one_mul]
    _ = Real.exp (-(Real.log t / 2)) * (quadDivisorSum χZ (k + 1) * Real.exp (Real.log t / 2) *
          Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (Real.log t)))) := by ring

theorem epsteinComplexWaveS_involution {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {t : ℝ} (ht : 0 < t) :
    epsteinComplexWaveS D χZ (1 / (t : ℂ)) =
      (t : ℂ) * epsteinComplexWaveS D χZ (t : ℂ) +
        (epsteinClassConstantC D χZ : ℂ) * ((t : ℂ) - 1) := by
  have htinv0 : 0 < t⁻¹ := inv_pos.mpr ht
  rw [show (1 / (t : ℂ)) = ((t⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv, one_div],
    epsteinComplexWaveS_real_eq D χZ htinv0, epsteinComplexWaveS_real_eq D χZ ht, Real.log_inv]
  set u : ℝ := Real.log t
  have heu : Real.exp u = t := Real.exp_log ht
  have hw := epsteinWaveG_involution hD2 hprim hodd hinv hroot hlift u
  have hreal : Real.exp (-((-u) / 2)) * epsteinWaveG D χZ (-u) =
      t * (Real.exp (-(u / 2)) * epsteinWaveG D χZ u) + epsteinClassConstantC D χZ * (t - 1) := by
    have hG_neg : epsteinWaveG D χZ (-u) =
        epsteinWaveG D χZ u - epsteinClassConstantC D χZ * (Real.exp (-(u / 2)) - Real.exp (u / 2)) := by
      linarith
    have hex1 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hex2 : Real.exp (u / 2) * Real.exp (u / 2) = t := by rw [← Real.exp_add, add_halves, heu]
    have hmul : Real.exp (u / 2) = t * Real.exp (-(u / 2)) := by
      calc Real.exp (u / 2) = (Real.exp (u / 2) * Real.exp (u / 2)) * Real.exp (-(u / 2)) := by
            rw [mul_assoc, hex1, mul_one]
        _ = t * Real.exp (-(u / 2)) := by rw [hex2]
    rw [neg_div, neg_neg, hG_neg]
    calc Real.exp (u / 2) * (epsteinWaveG D χZ u - epsteinClassConstantC D χZ * (Real.exp (-(u / 2)) - Real.exp (u / 2)))
        = Real.exp (u / 2) * epsteinWaveG D χZ u -
            epsteinClassConstantC D χZ * (Real.exp (u / 2) * Real.exp (-(u / 2)) - Real.exp (u / 2) * Real.exp (u / 2)) := by ring
      _ = (t * Real.exp (-(u / 2))) * epsteinWaveG D χZ u - epsteinClassConstantC D χZ * (1 - t) := by
          rw [hex1, hex2, ← hmul]
      _ = t * (Real.exp (-(u / 2)) * epsteinWaveG D χZ u) + epsteinClassConstantC D χZ * (t - 1) := by ring
  rw [hreal]; push_cast; rfl

/-- **Universal Epstein Complex Gamma Anchor Theorem (`0 < A.re`):**
    Establishes `(s, A) ↔ (1 - s, 1/A)` duality, global invariance `Ξ_D(s; A) = Ξ_D(s; 1)`,
    `∂_A ≡ 0`, and entirety in `s` across ALL odd real primitive `ℚ(√-D)`. -/
theorem epsteinComplexAnchor_duality_invariance_and_deriv_zero {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    (∀ s A : ℂ, 0 < A.re → xiDedekindComplexAnchor D χZ (1 - s) (1 / A) = xiDedekindComplexAnchor D χZ s A) ∧
    (∀ s A : ℂ, 0 < A.re → xiDedekindComplexAnchor D χZ s A = xiDedekindComplexAnchor D χZ s 1) ∧
    (∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => xiDedekindComplexAnchor D χZ s A') 0 A) ∧
    (∀ s A : ℂ, s ≠ 0 → s ≠ 1 → 0 < A.re →
      lambdaDedekindComplexAnchor D χZ (1 - s) (1 / A) = lambdaDedekindComplexAnchor D χZ s A ∧
      lambdaDedekindComplexAnchor D χZ s A = lambdaDedekindComplexAnchor D χZ s 1 ∧
      HasDerivAt (fun A' => lambdaDedekindComplexAnchor D χZ s A') 0 A) ∧
    Differentiable ℂ (fun s : ℂ => xiDedekindComplexAnchor D χZ s 1) := by
  have hprops := isRealCharLift_props hD2 hlift
  obtain ⟨hhol, hdec⟩ := epsteinComplexWaveS_hol_and_decay hD2 hprops.2.1 hprops.2.2.1
  have hcore := weightOneXiAnchor_invariance_and_deriv_zero
    (epsteinComplexWaveS D χZ) (epsteinComplexWaveSDeriv D χZ) (epsteinClassConstantC D χZ : ℂ)
    hhol hdec (fun _ ht => epsteinComplexWaveS_involution hD2 hprim hodd hinv hroot hlift ht)
  refine ⟨fun s A hA => weightOneXiAnchor_duality _ _ s hA, hcore.2.1, hcore.2.2.1,
    fun s A hs0 hs1 hA => ⟨weightOneLambdaAnchor_duality _ _ s hA, hcore.2.2.2.1 s A hs0 hs1 hA⟩,
    hcore.2.2.2.2⟩

private lemma isPreconnected_re_pos_ne_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hc_strip : Convex ℝ {s : ℂ | 0 < s.re ∧ s.re < 1} := fun a ha b hb u v hu hv hab => by
    have ha1 : 0 < a.re := ha.1; have ha2 : a.re < 1 := ha.2
    have hb1 : 0 < b.re := hb.1; have hb2 : b.re < 1 := hb.2
    refine ⟨?_, ?_⟩
    · change 0 < (u • a + v • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hup
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · nlinarith
    · change (u • a + v • b).re < 1
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hup
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · nlinarith
  have hc_up : Convex ℝ {s : ℂ | 0 < s.re ∧ 0 < s.im} := fun a ha b hb u v hu hv hab => by
    have ha1 : 0 < a.re := ha.1; have ha2 : 0 < a.im := ha.2
    have hb1 : 0 < b.re := hb.1; have hb2 : 0 < b.im := hb.2
    refine ⟨?_, ?_⟩
    · change 0 < (u • a + v • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hup
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · nlinarith
    · change 0 < (u • a + v • b).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hu with rfl | hup
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · nlinarith
  have hc_dn : Convex ℝ {s : ℂ | 0 < s.re ∧ s.im < 0} := fun a ha b hb u v hu hv hab => by
    have ha1 : 0 < a.re := ha.1; have ha2 : a.im < 0 := ha.2
    have hb1 : 0 < b.re := hb.1; have hb2 : b.im < 0 := hb.2
    refine ⟨?_, ?_⟩
    · change 0 < (u • a + v • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hup
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · nlinarith
    · change (u • a + v • b).im < 0
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hu with rfl | hup
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · nlinarith
  have hc_rt : Convex ℝ {s : ℂ | 1 < s.re} := fun a ha b hb u v hu hv hab => by
    change 1 < a.re at ha; change 1 < b.re at hb
    change 1 < (u • a + v • b).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hu with rfl | hup
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · nlinarith
  have h12 : IsPreconnected ({s : ℂ | 0 < s.re ∧ s.re < 1} ∪ {s : ℂ | 0 < s.re ∧ 0 < s.im}) :=
    hc_strip.isPreconnected.union
      ((1 / 2 : ℂ) + Complex.I) ⟨by simp, by simp; norm_num⟩ ⟨by simp, by simp⟩
      hc_up.isPreconnected
  have h123 : IsPreconnected (({s : ℂ | 0 < s.re ∧ s.re < 1} ∪ {s : ℂ | 0 < s.re ∧ 0 < s.im}) ∪
      {s : ℂ | 0 < s.re ∧ s.im < 0}) :=
    h12.union
      ((1 / 2 : ℂ) - Complex.I) (Or.inl ⟨by simp, by simp; norm_num⟩) ⟨by simp, by simp⟩
      hc_dn.isPreconnected
  have h1234 : IsPreconnected ((({s : ℂ | 0 < s.re ∧ s.re < 1} ∪ {s : ℂ | 0 < s.re ∧ 0 < s.im}) ∪
      {s : ℂ | 0 < s.re ∧ s.im < 0}) ∪ {s : ℂ | 1 < s.re}) :=
    h123.union
      ((2 : ℂ) + Complex.I) (Or.inl (Or.inr ⟨by simp, by simp⟩)) (by simp)
      hc_rt.isPreconnected
  have heq : (({s : ℂ | 0 < s.re ∧ s.re < 1} ∪ {s : ℂ | 0 < s.re ∧ 0 < s.im}) ∪
      {s : ℂ | 0 < s.re ∧ s.im < 0}) ∪ {s : ℂ | 1 < s.re} = {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    ext s; simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro (((⟨h0, h1⟩ | ⟨h0, him⟩) | ⟨h0, him⟩) | h1)
      · exact ⟨h0, fun he => by rw [he] at h1; norm_num at h1⟩
      · exact ⟨h0, fun he => by rw [he] at him; norm_num at him⟩
      · exact ⟨h0, fun he => by rw [he] at him; norm_num at him⟩
      · exact ⟨by linarith, fun he => by rw [he] at h1; norm_num at h1⟩
    · rintro ⟨h0, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨h0, hlt⟩))
      · rcases lt_trichotomy s.im 0 with him_neg | him0 | him_pos
        · exact Or.inl (Or.inr ⟨h0, him_neg⟩)
        · exfalso; exact hne (Complex.ext heq1 him0)
        · exact Or.inl (Or.inl (Or.inr ⟨h0, him_pos⟩))
      · exact Or.inr hgt
  simpa only [heq] using h1234

/-- **Global Epstein-to-`ζ(s) L(s, χ)` Identity (`0 < Re(s), s ≠ 1`, `0 < Re(A)`):**
    unifies `xiDedekindComplexAnchor` & `lambdaDedekindComplexAnchor` with `ζ(s) L(s, χ)`
    across the critical strip and right half-plane via `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`. -/
theorem epsteinComplexAnchor_eq_zeta_L_strip_and_rightHalf {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    (∀ s A : ℂ, 0 < s.re → s ≠ 1 → 0 < A.re →
      xiDedekindComplexAnchor D χZ s A =
        s * (s - 1) * (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
          Complex.Gamma s * riemannZeta s * DirichletCharacter.LFunction χ s) ∧
    (∀ s A : ℂ, 0 < s.re → s ≠ 1 → 0 < A.re →
      lambdaDedekindComplexAnchor D χZ s A =
        (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
          Complex.Gamma s * riemannZeta s * DirichletCharacter.LFunction χ s) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hsqD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hprops := isRealCharLift_props hD2 hlift
  have hanchor := epsteinComplexAnchor_duality_invariance_and_deriv_zero hD2 hprim hodd hinv hroot hlift
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hv := congrArg (fun ψ : DirichletCharacter ℂ D => ψ (-1)) h1
    rw [hodd, MulChar.one_apply (isUnit_one.neg)] at hv
    exact (by norm_num : (-1 : ℂ) ≠ 1) hv
  have hχ_sq : χ ^ 2 = 1 := by
    calc χ ^ 2 = χ * χ := sq χ
      _ = χ⁻¹ * χ := by rw [hinv]
      _ = 1 := inv_mul_cancel χ
  have hreal_strip : ∀ σ : ℝ, (1 / 2 : ℝ) < σ → σ < 1 →
      xiDedekindComplexAnchor D χZ (σ : ℂ) 1 =
        (σ : ℂ) * ((σ : ℂ) - 1) * (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ (σ : ℂ)) *
          Complex.Gamma (σ : ℂ) * riemannZeta (σ : ℂ) * DirichletCharacter.LFunction χ (σ : ℂ) := by
    intro σ hσ_lo hσ_lt
    have hσ0 : (0 : ℝ) < σ := by linarith
    have hode := epsteinWaveG_hasDerivAt_ode_and_decay hD2 hprops.2.1 hprops.2.2.1
    obtain ⟨M, hM, hdec_G⟩ := hode.2.2.2
    have hE_int_eq := integral_dedekindQuadExpKernel_cosh_eq_zeta_L hD2 hprim hodd hinv hroot hlift hσ_lo.le hσ_lt
    set α : ℝ := σ - 1 / 2
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
    have hcosh_bd : ∀ u : ℝ, 0 ≤ u → |Real.cosh (α * u)| ≤ Real.exp (u / 2) ∧ |Real.sinh (α * u)| ≤ Real.exp (u / 2) := by
      intro u hu
      have h1 : Real.exp (α * u) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-(α * u)) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by nlinarith)
      refine ⟨?_, ?_⟩
      · rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
        linarith [Real.exp_pos (α * u), Real.exp_pos (-(α * u)), Real.exp_pos (u / 2)]
      · rw [abs_le, Real.sinh_eq]
        exact ⟨by linarith [Real.exp_pos (α * u), Real.exp_pos (-(α * u)), Real.exp_pos (u / 2)],
          by linarith [Real.exp_pos (α * u), Real.exp_pos (-(α * u)), Real.exp_pos (u / 2)]⟩
    have hg_cosh_int : IntegrableOn (fun u : ℝ => epsteinWaveG D χZ u * Real.cosh (α * u)) (Set.Ioi 0) := by
      have hdom := (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul M
      have hcont : ContinuousOn (fun u : ℝ => epsteinWaveG D χZ u * Real.cosh (α * u)) (Set.Ioi 0) :=
        Continuous.continuousOn ((continuous_iff_continuousAt.mpr fun u => (hode.1 u).continuousAt).mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_mul]
      calc |epsteinWaveG D χZ u| * |Real.cosh (α * u)|
          ≤ (M * Real.exp (-u)) * Real.exp (u / 2) :=
            mul_le_mul (hdec_G u hu0).1 (hcosh_bd u hu0).1 (abs_nonneg _) (by positivity)
        _ = M * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hg2_cosh_int : IntegrableOn (fun u : ℝ => epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u)) (Set.Ioi 0) := by
      have heq_f : (fun u : ℝ => epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u)) =
          (fun u : ℝ => (1 / (2 * Real.sqrt (D : ℝ))) * (dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) +
            (1 / 4 : ℝ) * (epsteinWaveG D χZ u * Real.cosh (α * u))) := funext fun u => by
        have h := hode.2.2.1 u; linear_combination Real.cosh (α * u) * h
      rw [heq_f]
      exact (hE_int_eq.2.2.1.const_mul _).add (hg_cosh_int.const_mul _)
    have hderiv_ibp : ∀ u : ℝ,
        HasDerivAt (fun t : ℝ => epsteinWaveGDeriv D χZ t * Real.cosh (α * t) -
            epsteinWaveG D χZ t * (α * Real.sinh (α * t)))
          (epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) - α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u))) u := fun u => by
      have dc : HasDerivAt (fun t : ℝ => Real.cosh (α * t)) (Real.sinh (α * u) * α) u :=
        (Real.hasDerivAt_cosh _).comp u (by simpa using (hasDerivAt_id' u).const_mul α)
      have ds : HasDerivAt (fun t : ℝ => α * Real.sinh (α * t)) (α * (Real.cosh (α * u) * α)) u :=
        ((Real.hasDerivAt_sinh _).comp u (by simpa using (hasDerivAt_id' u).const_mul α)).const_mul α
      exact (((hode.2.1 u).mul dc).sub ((hode.1 u).mul ds)).congr_deriv (by ring)
    have hT_eq : ∀ T : ℝ, 0 ≤ T →
        (∫ u in (0 : ℝ)..T, (epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
            α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u)))) =
          (epsteinWaveGDeriv D χZ T * Real.cosh (α * T) - epsteinWaveG D χZ T * (α * Real.sinh (α * T))) -
            epsteinWaveGDeriv D χZ 0 := fun T hT => by
      have hint_T : IntervalIntegrable (fun u : ℝ => epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
          α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u))) volume 0 T := by
        have hrel : (fun u : ℝ => epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
            α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u))) =
            (fun u : ℝ => (1 / (2 * Real.sqrt (D : ℝ))) * (dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) +
              ((1 / 4 : ℝ) - α ^ 2) * (epsteinWaveG D χZ u * Real.cosh (α * u))) := funext fun u => by
          have h := hode.2.2.1 u; linear_combination Real.cosh (α * u) * h
        rw [hrel]
        have hI : IntegrableOn (fun u : ℝ => (1 / (2 * Real.sqrt (D : ℝ))) *
            (dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) +
            ((1 / 4 : ℝ) - α ^ 2) * (epsteinWaveG D χZ u * Real.cosh (α * u))) (Set.Ioi 0) :=
          (hE_int_eq.2.2.1.const_mul _).add (hg_cosh_int.const_mul _)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          (hI.mono_set Set.Ioc_subset_Ioi_self)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_ibp u) hint_T]
      simp [Real.cosh_zero, Real.sinh_zero]
    have hlim_rhs : Tendsto (fun T : ℝ =>
        (epsteinWaveGDeriv D χZ T * Real.cosh (α * T) - epsteinWaveG D χZ T * (α * Real.sinh (α * T))) -
          epsteinWaveGDeriv D χZ 0) atTop (𝓝 (-epsteinWaveGDeriv D χZ 0)) := by
      have h0 : Tendsto (fun T : ℝ =>
          epsteinWaveGDeriv D χZ T * Real.cosh (α * T) - epsteinWaveG D χZ T * (α * Real.sinh (α * T)))
          atTop (𝓝 0) := by
        have hbound : Tendsto (fun T : ℝ => M * (1 + α) * Real.exp (-(1 / 2 : ℝ) * T)) atTop (𝓝 0) := by
          have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0))
          simpa using (tendsto_const_nhds (x := M * (1 + α))).mul hexp
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hbound (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
        rw [Real.norm_eq_abs]
        calc |epsteinWaveGDeriv D χZ T * Real.cosh (α * T) - epsteinWaveG D χZ T * (α * Real.sinh (α * T))|
            ≤ |epsteinWaveGDeriv D χZ T| * |Real.cosh (α * T)| + |epsteinWaveG D χZ T| * (α * |Real.sinh (α * T)|) := by
              calc _ ≤ |epsteinWaveGDeriv D χZ T * Real.cosh (α * T)| + |epsteinWaveG D χZ T * (α * Real.sinh (α * T))| :=
                      abs_sub _ _
                _ = |epsteinWaveGDeriv D χZ T| * |Real.cosh (α * T)| + |epsteinWaveG D χZ T| * |α * Real.sinh (α * T)| := by
                      rw [abs_mul, abs_mul]
                _ = _ := by rw [abs_mul, abs_of_pos hα_pos]
          _ ≤ (M * Real.exp (-T)) * Real.exp (T / 2) + (M * Real.exp (-T)) * (α * Real.exp (T / 2)) := by
              have hc := hcosh_bd T hT0; have hd := hdec_G T hT0
              exact add_le_add (mul_le_mul hd.2.1 hc.1 (abs_nonneg _) (by positivity))
                (mul_le_mul hd.1 (mul_le_mul_of_nonneg_left hc.2 hα_pos.le) (by positivity) (by positivity))
          _ = M * (1 + α) * Real.exp (-(1 / 2 : ℝ) * T) := by
              have hfactor : M * Real.exp (-T) * Real.exp (T / 2) + M * Real.exp (-T) * (α * Real.exp (T / 2)) =
                  M * (1 + α) * (Real.exp (-T) * Real.exp (T / 2)) := by ring
              rw [hfactor, show Real.exp (-T) * Real.exp (T / 2) = Real.exp (-(1 / 2 : ℝ) * T) by
                rw [← Real.exp_add]; congr 1; ring]
      simpa using h0.sub tendsto_const_nhds
    have hIoi_ibp : (∫ u in Set.Ioi (0 : ℝ), (epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
        α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u)))) = -epsteinWaveGDeriv D χZ 0 := by
      have hint_tot := hg2_cosh_int.sub (hg_cosh_int.const_mul (α ^ 2))
      have hT_tend := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) (μ := volume) hint_tot tendsto_id
      have hT_eq' : (fun T : ℝ => ∫ u in (0 : ℝ)..T, (epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
          α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u)))) =ᶠ[atTop]
          (fun T : ℝ => (epsteinWaveGDeriv D χZ T * Real.cosh (α * T) -
            epsteinWaveG D χZ T * (α * Real.sinh (α * T))) - epsteinWaveGDeriv D χZ 0) :=
        eventually_ge_atTop (0 : ℝ) |>.mono fun T hT => hT_eq T hT
      exact tendsto_nhds_unique (hT_tend.congr' hT_eq') hlim_rhs
    have hcomb_real : σ * (1 - σ) * (2 * ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh (α * u)) =
        epsteinClassConstantC D χZ -
          (1 / Real.sqrt (D : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u) := by
      have hsplit_eq : (∫ u in Set.Ioi (0 : ℝ), (epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
          α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u)))) =
          (1 / (2 * Real.sqrt (D : ℝ))) * (∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) +
            σ * (1 - σ) * (∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh (α * u)) := by
        have hrel : (fun u : ℝ => epsteinWaveGDeriv2 D χZ u * Real.cosh (α * u) -
            α ^ 2 * (epsteinWaveG D χZ u * Real.cosh (α * u))) =
            (fun u : ℝ => (1 / (2 * Real.sqrt (D : ℝ))) * (dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) +
              (σ * (1 - σ)) * (epsteinWaveG D χZ u * Real.cosh (α * u))) := funext fun u => by
          have h := hode.2.2.1 u
          have hαsq : (1 / 4 : ℝ) - α ^ 2 = σ * (1 - σ) := by dsimp only [α]; ring
          linear_combination Real.cosh (α * u) * h - (epsteinWaveG D χZ u * Real.cosh (α * u)) * hαsq
        rw [hrel, integral_add (hE_int_eq.2.2.1.const_mul _) (hg_cosh_int.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hsplit_eq] at hIoi_ibp
      have hinv2 : 2 * (1 / (2 * Real.sqrt (D : ℝ))) = 1 / Real.sqrt (D : ℝ) := by field_simp [hsqD.ne']
      unfold epsteinClassConstantC
      linear_combination 2 * hIoi_ibp -
        (∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) * hinv2
    have hxi_re : xiDedekindComplexAnchor D χZ (σ : ℂ) 1 =
        ((σ * (σ - 1) * (2 * ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh (α * u)) +
          epsteinClassConstantC D χZ : ℝ) : ℂ) := by
      have h1 : (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ ((σ : ℂ) - 1) * epsteinComplexWaveS D χZ (y : ℂ)) =
          ((∫ u in Set.Ioi (0 : ℝ), Real.exp (α * u) * epsteinWaveG D χZ u : ℝ) : ℂ) := by
        rw [(subst_Ioi_exp_eq_and_int _).2]
        have hcongr : (∫ u in Set.Ioi (0 : ℝ), Real.exp u •
            ((Real.exp u : ℂ) ^ ((σ : ℂ) - 1) * epsteinComplexWaveS D χZ (Real.exp u : ℂ))) =
            ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (α * u) * epsteinWaveG D χZ u : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          have heu : 0 < Real.exp u := Real.exp_pos u
          rw [epsteinComplexWaveS_real_eq D χZ heu, Real.log_exp, Complex.real_smul]
          have hcp : (Real.exp u) ^ (σ - 1) = Real.exp ((σ - 1) * u) := by
            rw [Real.rpow_def_of_pos heu, Real.log_exp]; ring_nf
          have hcp_c : ((Real.exp u : ℝ) : ℂ) ^ ((σ : ℂ) - 1) = ((Real.exp ((σ - 1) * u) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow heu.le, hcp]
          rw [hcp_c]
          simp only [← Complex.ofReal_mul]
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; dsimp only [α]; ring
        rw [hcongr]; exact integral_ofReal
      have h2 : (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-(σ : ℂ)) * epsteinComplexWaveS D χZ (y : ℂ)) =
          ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α * u)) * epsteinWaveG D χZ u : ℝ) : ℂ) := by
        rw [(subst_Ioi_exp_eq_and_int _).2]
        have hcongr : (∫ u in Set.Ioi (0 : ℝ), Real.exp u •
            ((Real.exp u : ℂ) ^ (-(σ : ℂ)) * epsteinComplexWaveS D χZ (Real.exp u : ℂ))) =
            ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-(α * u)) * epsteinWaveG D χZ u : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          have heu : 0 < Real.exp u := Real.exp_pos u
          rw [epsteinComplexWaveS_real_eq D χZ heu, Real.log_exp, Complex.real_smul]
          have hcp : (Real.exp u) ^ (-σ) = Real.exp (-σ * u) := by
            rw [Real.rpow_def_of_pos heu, Real.log_exp]; ring_nf
          have hcp_c : ((Real.exp u : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((Real.exp (-σ * u) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow heu.le, hcp]
          rw [hcp_c]
          simp only [← Complex.ofReal_mul]
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; dsimp only [α]; ring
        rw [hcongr]; exact integral_ofReal
      have hint_p : IntegrableOn (fun u : ℝ => Real.exp (α * u) * epsteinWaveG D χZ u) (Set.Ioi 0) := by
        have hdom := (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul M
        have hcont : ContinuousOn (fun u : ℝ => Real.exp (α * u) * epsteinWaveG D χZ u) (Set.Ioi 0) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (continuous_iff_continuousAt.mpr fun u => (hode.1 u).continuousAt).continuousOn
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (α * u) * |epsteinWaveG D χZ u|
            ≤ Real.exp (α * u) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hdec_G u hu0).1 (Real.exp_pos _).le
          _ ≤ Real.exp (u / 2) * (M * Real.exp (-u)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
          _ = M * Real.exp (-(1 / 2 : ℝ) * u) := by
              rw [mul_left_comm (Real.exp (u / 2)) M, ← Real.exp_add]; congr 2; ring
      have hint_m : IntegrableOn (fun u : ℝ => Real.exp (-(α * u)) * epsteinWaveG D χZ u) (Set.Ioi 0) := by
        have hdom := (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul M
        have hcont : ContinuousOn (fun u : ℝ => Real.exp (-(α * u)) * epsteinWaveG D χZ u) (Set.Ioi 0) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
            (continuous_iff_continuousAt.mpr fun u => (hode.1 u).continuousAt).continuousOn
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(α * u)) * |epsteinWaveG D χZ u|
            ≤ Real.exp (-(α * u)) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hdec_G u hu0).1 (Real.exp_pos _).le
          _ ≤ Real.exp (u / 2) * (M * Real.exp (-u)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
          _ = M * Real.exp (-(1 / 2 : ℝ) * u) := by
              rw [mul_left_comm (Real.exp (u / 2)) M, ← Real.exp_add]; congr 2; ring
      have hsum_pm : (∫ u in Set.Ioi (0 : ℝ), Real.exp (α * u) * epsteinWaveG D χZ u) +
          (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α * u)) * epsteinWaveG D χZ u) =
          2 * ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh (α * u) := by
        rw [← integral_add hint_p hint_m, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        rw [Real.cosh_eq]; ring
      unfold xiDedekindComplexAnchor weightOneXiAnchor
      simp only [Complex.one_cpow, one_mul, div_one]
      rw [h1, h2, ← Complex.ofReal_add, hsum_pm]
      push_cast; ring
    have himL : (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 := by
      have hc := LFunction_conj_of_sq_eq_one hχ_ne1 hχ_sq (σ : ℂ)
      rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have hzeta_im : (riemannZeta (σ : ℂ)).im = 0 := by
      have hz := hE_int_eq.2.1; rw [Complex.neg_im] at hz; linarith
    have hzeta_re : ((-riemannZeta (σ : ℂ)).re : ℂ) = -riemannZeta (σ : ℂ) := by
      apply Complex.ext <;> simp [hzeta_im]
    have hL_re : ((DirichletCharacter.LFunction χ (σ : ℂ)).re : ℂ) = DirichletCharacter.LFunction χ (σ : ℂ) := by
      apply Complex.ext <;> simp [himL]
    have hpow_C : (((Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ : ℝ) : ℂ) =
        (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ (σ : ℂ)) :=
      Complex.ofReal_cpow (by positivity) σ
    have hgam_C : (Real.Gamma σ : ℂ) = Complex.Gamma (σ : ℂ) := (Complex.Gamma_ofReal σ).symm
    rw [hxi_re, show σ * (σ - 1) * (2 * ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh (α * u)) +
        epsteinClassConstantC D χZ = (1 / Real.sqrt (D : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u) by linarith,
      hE_int_eq.2.2.2]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub,
      hpow_C, hgam_C, hzeta_re, hL_re]
    have hsq_ne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqD.ne'
    field_simp [hsq_ne]; ring
  have hstrip_all : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      xiDedekindComplexAnchor D χZ s 1 =
        s * (s - 1) * (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
          Complex.Gamma s * riemannZeta s * DirichletCharacter.LFunction χ s := by
    let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
    have hU_open : IsOpen U := isOpen_re_pos.inter isOpen_ne
    have han_lhs : AnalyticOnNhd ℂ (fun s : ℂ => xiDedekindComplexAnchor D χZ s 1) U :=
      (hanchor.2.2.2.2.differentiableOn).analyticOnNhd hU_open
    have han_rhs : AnalyticOnNhd ℂ (fun s : ℂ =>
        s * (s - 1) * (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
          Complex.Gamma s * riemannZeta s * DirichletCharacter.LFunction χ s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hU_open
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      have hpow_d : DifferentiableAt ℂ (fun z : ℂ =>
          (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z)) s :=
        (differentiableAt_id).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
      have hgam_d : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s fun m => by
          intro heq
          have hre := congrArg Complex.re heq
          simp at hre
          linarith [hs.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hzeta_d : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs.2
      have hL_d : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
        DirichletCharacter.differentiable_LFunction hχ_ne1 s
      exact (((((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul
        hpow_d).mul hgam_d).mul hzeta_d).mul hL_d)
    have hfreq : ∃ᶠ s in 𝓝[≠] ((3 / 4 : ℝ) : ℂ),
        xiDedekindComplexAnchor D χZ s 1 =
          s * (s - 1) * (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
            Complex.Gamma s * riemannZeta s * DirichletCharacter.LFunction χ s := by
      have ht : Tendsto (fun n : ℕ => (((3 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ))
          atTop (𝓝[≠] ((3 / 4 : ℝ) : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => 1 / (8 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
            have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa only [one_div, mul_inv, mul_zero] using (tendsto_const_nhds (x := (8 : ℝ)⁻¹)).mul this
          have h1 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1))) atTop (𝓝 (3 / 4 : ℝ)) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := (3 / 4 : ℝ))).add h0
          exact (Complex.continuous_ofReal.tendsto (3 / 4 : ℝ)).comp h1
        · intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.ofReal_re, add_eq_left, one_div, inv_eq_zero, mul_eq_zero] at hre
          rcases hre with h8 | hn
          · norm_num at h8
          · exact (Nat.cast_add_one_pos n).ne' hn
      exact ht.frequently ((Filter.Eventually.of_forall fun n : ℕ => by
        have hpos : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 1)) := by positivity
        have hle : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 :=
          (one_div_le_one_div (by positivity : (0 : ℝ) < 8 * ((n : ℝ) + 1)) (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact hreal_strip ((3 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1))) (by linarith) (by linarith)).frequently)
    have h34_mem : ((3 / 4 : ℝ) : ℂ) ∈ U := ⟨by simp, fun h => by
      have hre := congrArg Complex.re h; simp at hre; norm_num at hre⟩
    intro s hs0 hs1
    exact han_lhs.eqOn_of_preconnected_of_frequently_eq han_rhs isPreconnected_re_pos_ne_one h34_mem hfreq ⟨hs0, hs1⟩
  refine ⟨fun s A hs0 hs1 hA => ?_, fun s A hs0 hs1 hA => ?_⟩
  · rw [hanchor.2.1 s A hA, hstrip_all s hs0 hs1]
  · have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
    have hprod_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs_ne0 (sub_ne_zero.mpr hs1)
    have hL := (hanchor.2.2.2.1 s A hs_ne0 hs1 hA).2.1
    have hxi_lam := weightOneXiAnchor_eq_mul_lambda (epsteinComplexWaveS D χZ) (epsteinClassConstantC D χZ : ℂ) hs_ne0 hs1 1
    have hst := hstrip_all s hs0 hs1
    change xiDedekindComplexAnchor D χZ s 1 = _ at hst
    change xiDedekindComplexAnchor D χZ s 1 = s * (s - 1) * lambdaDedekindComplexAnchor D χZ s 1 at hxi_lam
    rw [hL]
    apply mul_left_cancel₀ hprod_ne
    rw [← hxi_lam, hst]; ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge
