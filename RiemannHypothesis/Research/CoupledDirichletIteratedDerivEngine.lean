module

public import RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
public import RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine

@[expose] public section

/-!
# Coupled Character–Oscillatory `LSeries` Iterated-Derivative Engine (`GRH32`, Part 2c)

Provides the unconditional coupled weight positivity, primitivity distinctness for `(χ₁, χ₂)`,
same-character cancellation, `LSeries_iteratedDeriv` bridge on `Re(s) > 1`, coupled four-character
oscillatory iterated-derivative nonnegativity, and `riemannZeta₁` peeled Cauchy remainder.
-/

private lemma real_char_im_zero_and_re_abs_le_one {N : ℕ} (χ : DirichletCharacter ℂ N)
    (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    (χ (n : ZMod N)).im = 0 ∧ |(χ (n : ZMod N)).re| ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod N)
  · have hsq : χ (n : ZMod N) ^ 2 = 1 := by
      calc χ (n : ZMod N) ^ 2 = (χ ^ 2) (n : ZMod N) := by rw [pow_two, pow_two, MulChar.mul_apply]
        _ = (1 : DirichletCharacter ℂ N) (n : ZMod N) := by rw [hχ2]
        _ = 1 := MulChar.one_apply hu
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  · rw [χ.map_nonunit hu]; simp

public theorem coupled_char_osc_weight_nonneg {N : ℕ} [NeZero N]
    {χ₁ : DirichletCharacter ℂ N} (hχ₁2 : χ₁ ^ 2 = 1) (n : ℕ)
    {c : ℂ} (hc : ‖c‖ ≤ 1) :
    0 ≤ ((1 + χ₁ (n : ZMod N)) * (1 + c)).re ∧
    ((1 + χ₁ (n : ZMod N)) * (1 + c)).re = (1 + (χ₁ (n : ZMod N)).re) * (1 + c.re) ∧
    ((1 + χ₁ (n : ZMod N)) * (1 + c)).re ≤ 4 := by
  obtain ⟨him, hre_abs⟩ := real_char_im_zero_and_re_abs_le_one χ₁ hχ₁2 n
  have hcre_abs : |c.re| ≤ 1 := (Complex.abs_re_le_norm c).trans hc
  have h1_lo : 0 ≤ 1 + (χ₁ (n : ZMod N)).re := by linarith [abs_le.mp hre_abs]
  have h1_hi : 1 + (χ₁ (n : ZMod N)).re ≤ 2 := by linarith [abs_le.mp hre_abs]
  have hc_lo : 0 ≤ 1 + c.re := by linarith [abs_le.mp hcre_abs]
  have hc_hi : 1 + c.re ≤ 2 := by linarith [abs_le.mp hcre_abs]
  have heq : ((1 + χ₁ (n : ZMod N)) * (1 + c)).re =
      (1 + (χ₁ (n : ZMod N)).re) * (1 + c.re) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, him,
      add_zero, zero_mul, sub_zero]
  refine ⟨heq ▸ mul_nonneg h1_lo hc_lo, heq, ?_⟩
  rw [heq]; nlinarith

public theorem mul_ne_one_of_real_primitive_and_distinct_primitive {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂) :
    DirichletCharacter.mul χ₁ χ₂ ≠ 1 := by
  intro hmul1
  set c₁ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left N₁ N₂) χ₁
  set c₂ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right N₁ N₂) χ₂
  have hc₁_sq : c₁ ^ 2 = 1 := by dsimp only [c₁]; rw [← map_pow, h₁2, map_one]
  have hc_eq : c₂ = c₁ := by
    calc c₂ = (c₁ ^ 2) * c₂ := by rw [hc₁_sq, one_mul]
      _ = c₁ * (c₁ * c₂) := by rw [pow_two, mul_assoc]
      _ = c₁ := by rw [show c₁ * c₂ = 1 from hmul1, mul_one]
  have hNe : NeZero (Nat.lcm N₁ N₂) := ⟨Nat.lcm_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
  have hN_eq : N₁ = N₂ := by
    have hc1_cond : c₁.conductor = N₁ := by
      dsimp only [c₁]
      rw [DirichletCharacter.conductor_changeLevel χ₁ (Nat.dvd_lcm_left N₁ N₂),
        (DirichletCharacter.isPrimitive_def χ₁).mp h₁p]
    have hc2_cond : c₂.conductor = N₂ := by
      dsimp only [c₂]
      rw [DirichletCharacter.conductor_changeLevel χ₂ (Nat.dvd_lcm_right N₁ N₂),
        (DirichletCharacter.isPrimitive_def χ₂).mp h₂p]
    have hc_cond : c₂.conductor = c₁.conductor := congrArg DirichletCharacter.conductor hc_eq
    linarith
  subst hN_eq
  exact hdist rfl
    (heq_of_eq (DirichletCharacter.changeLevel_injective (Nat.dvd_lcm_left N₁ N₁) hc_eq.symm))

public theorem coupled_same_char_collapse_eq {N : ℕ} [NeZero N]
    {χ₁ : DirichletCharacter ℂ N} (hχ₁2 : χ₁ ^ 2 = 1) (n : ℕ) (c : ℂ) :
    (1 + χ₁ (n : ZMod N)) * (1 + c * χ₁ (n : ZMod N)) =
      1 + χ₁ (n : ZMod N) + c * ((1 : DirichletCharacter ℂ N) (n : ZMod N) + χ₁ (n : ZMod N)) := by
  have hsq : χ₁ (n : ZMod N) * χ₁ (n : ZMod N) = (1 : DirichletCharacter ℂ N) (n : ZMod N) := by
    calc χ₁ (n : ZMod N) * χ₁ (n : ZMod N) = (χ₁ ^ 2) (n : ZMod N) := by
          rw [pow_two, MulChar.mul_apply]
      _ = (1 : DirichletCharacter ℂ N) (n : ZMod N) := by rw [hχ₁2]
  calc (1 + χ₁ (n : ZMod N)) * (1 + c * χ₁ (n : ZMod N))
      = 1 + χ₁ (n : ZMod N) + c * (χ₁ (n : ZMod N) * χ₁ (n : ZMod N) + χ₁ (n : ZMod N)) := by ring
    _ = 1 + χ₁ (n : ZMod N) + c * ((1 : DirichletCharacter ℂ N) (n : ZMod N) + χ₁ (n : ZMod N)) := by
        rw [hsq]

private lemma abscissa_vonMangoldt_le_one :
    LSeries.abscissaOfAbsConv (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun z hz => ?_
  have hz' : (1 : ℝ) < z := EReal.coe_lt_coe_iff.mp (by simpa using hz)
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt hz'

private lemma abscissa_twist_vonMangoldt_le_one {N : ℕ} (ψ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv
        (fun n : ℕ => ψ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ)) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun z hz => ?_
  have hz' : (1 : ℝ) < z := EReal.coe_lt_coe_iff.mp (by simpa using hz)
  exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hz'

private lemma logMul_iterate_apply (f : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] f) n = (Complex.log (n : ℂ)) ^ k * f n := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, LSeries.logMul, ih]
    ring

public lemma riemannZeta_neg_logDeriv_eq_LSeries_twist (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) s =
      LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
        (Nat.factorial k : ℝ) : ℝ) : ℂ)) s := by
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hev : (fun w => -deriv riemannZeta w / riemannZeta w) =ᶠ[𝓝 s] LSeries f := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      fun w hw => (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw).symm
  have habs : LSeries.abscissaOfAbsConv f < s.re :=
    lt_of_le_of_lt abscissa_vonMangoldt_le_one (EReal.coe_lt_coe_iff.mpr hs)
  rw [hev.iteratedDeriv_eq k, LSeries_iteratedDeriv k habs]
  have hmul : ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] f) s) =
      ((Nat.factorial k : ℂ)⁻¹) * LSeries (LSeries.logMul^[k] f) s := by
    calc ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] f) s)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((Nat.factorial k : ℂ)⁻¹ * LSeries (LSeries.logMul^[k] f) s) := by
            rw [div_eq_mul_inv]; ring
      _ = ((Nat.factorial k : ℂ)⁻¹) * LSeries (LSeries.logMul^[k] f) s := by
            rw [← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hmul]
  unfold LSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, logMul_iterate_apply]
    dsimp only [f]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]; push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring

public lemma riemannZeta_neg_logDeriv_iteratedDeriv_summable (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
      (Nat.factorial k : ℝ) : ℝ) : ℂ)) s := by
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have habs : LSeries.abscissaOfAbsConv f < s.re :=
    lt_of_le_of_lt abscissa_vonMangoldt_le_one (EReal.coe_lt_coe_iff.mpr hs)
  have hlogk : LSeriesSummable (LSeries.logMul^[k] f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa [LSeries.abscissaOfAbsConv_logPowMul] using habs)
  refine (hlogk.mul_left ((Nat.factorial k : ℂ)⁻¹)).congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, logMul_iterate_apply]
    dsimp only [f]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]; push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring

public lemma dirichlet_neg_logDeriv_eq_LSeries_twist {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
          DirichletCharacter.LFunction ψ w) s =
      LSeries (fun n : ℕ => ψ (n : ZMod N) *
        ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
          (Nat.factorial k : ℝ) : ℝ) : ℂ)) s := by
  set f : ℕ → ℂ := fun n => ψ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hev : (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
      DirichletCharacter.LFunction ψ w) =ᶠ[𝓝 s] LSeries f := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      fun w hw => ?_
    dsimp only [f]
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hw,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hw,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hw]
    rfl
  have habs : LSeries.abscissaOfAbsConv f < s.re :=
    lt_of_le_of_lt (abscissa_twist_vonMangoldt_le_one ψ) (EReal.coe_lt_coe_iff.mpr hs)
  rw [hev.iteratedDeriv_eq k, LSeries_iteratedDeriv k habs]
  have hmul : ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] f) s) =
      ((Nat.factorial k : ℂ)⁻¹) * LSeries (LSeries.logMul^[k] f) s := by
    calc ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] f) s)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((Nat.factorial k : ℂ)⁻¹ * LSeries (LSeries.logMul^[k] f) s) := by
            rw [div_eq_mul_inv]; ring
      _ = ((Nat.factorial k : ℂ)⁻¹) * LSeries (LSeries.logMul^[k] f) s := by
            rw [← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hmul]
  unfold LSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, logMul_iterate_apply]
    dsimp only [f]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]; push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring

public lemma dirichlet_neg_logDeriv_iteratedDeriv_summable {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ψ (n : ZMod N) *
      ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
        (Nat.factorial k : ℝ) : ℝ) : ℂ)) s := by
  set f : ℕ → ℂ := fun n => ψ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have habs : LSeries.abscissaOfAbsConv f < s.re :=
    lt_of_le_of_lt (abscissa_twist_vonMangoldt_le_one ψ) (EReal.coe_lt_coe_iff.mpr hs)
  have hlogk : LSeriesSummable (LSeries.logMul^[k] f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa [LSeries.abscissaOfAbsConv_logPowMul] using habs)
  refine (hlogk.mul_left ((Nat.factorial k : ℂ)⁻¹)).congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, logMul_iterate_apply]
    dsimp only [f]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]; push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma norm_natCast_cpow_imag_eq_one_local {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  simp [Complex.neg_re, Complex.mul_re]

public theorem dirichlet_coupled_iteratedDeriv_nonneg {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero (Nat.lcm N₁ N₂)] {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (hχ₁2 : χ₁ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) (γ θ : ℝ) (k : ℕ) :
    0 ≤ (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        (iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) (σ : ℂ) +
         iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
            DirichletCharacter.LFunction χ₁ w) (σ : ℂ) +
         Complex.exp (-Complex.I * (θ : ℂ)) *
           (iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₂) w /
               DirichletCharacter.LFunction χ₂ w) ((σ : ℂ) + Complex.I * (γ : ℂ)) +
            iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂)) w /
               DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂) w)
               ((σ : ℂ) + Complex.I * (γ : ℂ))))).re := by
  have hre0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hre2 : 1 < ((σ : ℂ) + Complex.I * (γ : ℂ)).re := by simp [hσ]
  have hs0 := riemannZeta_neg_logDeriv_iteratedDeriv_summable k hre0
  have hs1 := dirichlet_neg_logDeriv_iteratedDeriv_summable χ₁ k hre0
  have hs2 := dirichlet_neg_logDeriv_iteratedDeriv_summable χ₂ k hre2
  have hs12 := dirichlet_neg_logDeriv_iteratedDeriv_summable (DirichletCharacter.mul χ₁ χ₂) k hre2
  have hsum_re0 := Complex.hasSum_re hs0.hasSum
  have hsum_re1 := Complex.hasSum_re hs1.hasSum
  have hsum_re2 := Complex.hasSum_re (hs2.hasSum.mul_left (Complex.exp (-Complex.I * (θ : ℂ))))
  have hsum_re12 := Complex.hasSum_re (hs12.hasSum.mul_left (Complex.exp (-Complex.I * (θ : ℂ))))
  have heq : ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        (iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) (σ : ℂ) +
         iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
            DirichletCharacter.LFunction χ₁ w) (σ : ℂ) +
         Complex.exp (-Complex.I * (θ : ℂ)) *
           (iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₂) w /
               DirichletCharacter.LFunction χ₂ w) ((σ : ℂ) + Complex.I * (γ : ℂ)) +
            iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂)) w /
               DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂) w)
               ((σ : ℂ) + Complex.I * (γ : ℂ)))) =
      LSeries (fun n => ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
          (Nat.factorial k : ℝ) : ℝ) : ℂ)) (σ : ℂ) +
        LSeries (fun n => χ₁ (n : ZMod N₁) *
          ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) (σ : ℂ) +
        Complex.exp (-Complex.I * (θ : ℂ)) *
          (LSeries (fun n => χ₂ (n : ZMod N₂) *
              ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ))
              ((σ : ℂ) + Complex.I * (γ : ℂ)) +
           LSeries (fun n => (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂)) *
              ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ))
              ((σ : ℂ) + Complex.I * (γ : ℂ))) := by
    calc ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          (iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) (σ : ℂ) +
           iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
              DirichletCharacter.LFunction χ₁ w) (σ : ℂ) +
           Complex.exp (-Complex.I * (θ : ℂ)) *
             (iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₂) w /
                 DirichletCharacter.LFunction χ₂ w) ((σ : ℂ) + Complex.I * (γ : ℂ)) +
              iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂)) w /
                 DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂) w)
                 ((σ : ℂ) + Complex.I * (γ : ℂ))))
        = ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
            iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) (σ : ℂ) +
          ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
            iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
              DirichletCharacter.LFunction χ₁ w) (σ : ℂ) +
          Complex.exp (-Complex.I * (θ : ℂ)) *
            (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
              iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₂) w /
                DirichletCharacter.LFunction χ₂ w) ((σ : ℂ) + Complex.I * (γ : ℂ)) +
             ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
              iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂)) w /
                DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂) w)
                ((σ : ℂ) + Complex.I * (γ : ℂ))) := by ring
      _ = _ := by
          rw [riemannZeta_neg_logDeriv_eq_LSeries_twist k hre0,
            dirichlet_neg_logDeriv_eq_LSeries_twist χ₁ k hre0,
            dirichlet_neg_logDeriv_eq_LSeries_twist χ₂ k hre2,
            dirichlet_neg_logDeriv_eq_LSeries_twist (DirichletCharacter.mul χ₁ χ₂) k hre2]
  rw [heq, Complex.add_re, Complex.add_re, mul_add, Complex.add_re]
  unfold LSeries
  rw [← hsum_re0.tsum_eq, ← hsum_re1.tsum_eq,
    ← hsum_re2.tsum_eq, ← hsum_re12.tsum_eq,
    ← hsum_re0.summable.tsum_add hsum_re1.summable,
    ← hsum_re2.summable.tsum_add hsum_re12.summable,
    ← (hsum_re0.summable.add hsum_re1.summable).tsum_add (hsum_re2.summable.add hsum_re12.summable)]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    set w_k : ℝ := ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
      (Nat.factorial k : ℝ) * (n : ℝ) ^ (-σ)
    have hwk_nn : 0 ≤ w_k := by
      dsimp only [w_k]
      exact mul_nonneg (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    set c : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * χ₂ (n : ZMod N₂) *
      (n : ℂ) ^ (-(Complex.I * (γ : ℂ)))
    have hc_norm : ‖c‖ ≤ 1 := by
      dsimp only [c]
      calc ‖Complex.exp (-Complex.I * (θ : ℂ)) * χ₂ (n : ZMod N₂) * (n : ℂ) ^ (-(Complex.I * (γ : ℂ)))‖
          = ‖Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ * ‖χ₂ (n : ZMod N₂)‖ *
              ‖(n : ℂ) ^ (-(Complex.I * (γ : ℂ)))‖ := by
            rw [norm_mul, norm_mul]; congr 2; push_cast; ring_nf
        _ ≤ 1 * 1 * 1 := by
            gcongr
            · exact (Complex.norm_exp_ofReal_mul_I (-θ)).le
            · exact DirichletCharacter.norm_le_one χ₂ _
            · exact (norm_natCast_cpow_imag_eq_one_local hn1 γ).le
        _ = 1 := by norm_num
    have hpow_σ : (n : ℂ) ^ (-(σ : ℂ)) = ((n : ℝ) ^ (-σ) : ℝ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
        Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hpow_γ : (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ : ℂ))) =
        ((n : ℝ) ^ (-σ) : ℝ) * (n : ℂ) ^ (-(Complex.I * (γ : ℂ))) := by
      rw [neg_add, Complex.cpow_add _ _ hnC, hpow_σ]
    have h_split : (1 : ℂ) + χ₁ (n : ZMod N₁) + c +
        Complex.exp (-Complex.I * (θ : ℂ)) * (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂)) *
          (n : ℂ) ^ (-(Complex.I * (γ : ℂ))) =
        ((1 + χ₁ (n : ZMod N₁)) * (1 + c)) := by
      by_cases hu : IsUnit (n : ZMod (Nat.lcm N₁ N₂))
      · rw [(mul_apply_natCast_split χ₁ χ₂ n).1 hu]; dsimp only [c]; ring
      · obtain ⟨h0, h12⟩ := (mul_apply_natCast_split χ₁ χ₂ n).2 hu
        rw [h0, mul_zero, zero_mul, add_zero]
        rcases h12 with h1 | h2
        · rw [h1, add_zero, one_mul]
        · have hc0 : c = 0 := by dsimp only [c]; rw [h2, mul_zero, zero_mul]
          rw [hc0, add_zero, add_zero, mul_one]
    have hterm_id : (LSeries.term (fun m => ((ArithmeticFunction.vonMangoldt m * (Real.log (m : ℝ)) ^ k /
          (Nat.factorial k : ℝ) : ℝ) : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₁ (m : ZMod N₁) *
          ((ArithmeticFunction.vonMangoldt m * (Real.log (m : ℝ)) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) (σ : ℂ) n +
        (Complex.exp (-Complex.I * (θ : ℂ)) *
          LSeries.term (fun m => χ₂ (m : ZMod N₂) *
            ((ArithmeticFunction.vonMangoldt m * (Real.log (m : ℝ)) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ))
            ((σ : ℂ) + Complex.I * (γ : ℂ)) n +
         Complex.exp (-Complex.I * (θ : ℂ)) *
          LSeries.term (fun m => (DirichletCharacter.mul χ₁ χ₂) (m : ZMod (Nat.lcm N₁ N₂)) *
            ((ArithmeticFunction.vonMangoldt m * (Real.log (m : ℝ)) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ))
            ((σ : ℂ) + Complex.I * (γ : ℂ)) n)) =
        (w_k : ℂ) * ((1 + χ₁ (n : ZMod N₁)) * (1 + c)) := by
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
        LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      simp only [div_eq_mul_inv, ← Complex.cpow_neg]
      rw [hpow_σ, hpow_γ]
      have hwkC : (w_k : ℂ) = ((ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ)) ^ k /
          (Nat.factorial k : ℝ) : ℝ) : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        dsimp only [w_k]; push_cast; rfl
      calc _ = (w_k : ℂ) * ((1 : ℂ) + χ₁ (n : ZMod N₁) + c +
              Complex.exp (-Complex.I * (θ : ℂ)) *
                (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂)) *
                (n : ℂ) ^ (-(Complex.I * (γ : ℂ)))) := by
            rw [hwkC]; dsimp only [c]; ring
        _ = (w_k : ℂ) * ((1 + χ₁ (n : ZMod N₁)) * (1 + c)) := by rw [h_split]
    rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re, hterm_id, Complex.re_ofReal_mul]
    exact mul_nonneg hwk_nn (coupled_char_osc_weight_nonneg hχ₁2 n hc_norm).1

private lemma iteratedDeriv_sub_one_inv (k : ℕ) :
    ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv k (fun w : ℂ => (w - 1)⁻¹) z =
        (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * (z - 1) ^ (-(k + 1 : ℤ)) := by
  induction k with
  | zero => intro z _; simp [zpow_neg]
  | succ k ih =>
    intro z hz1
    have hev : iteratedDeriv k (fun w : ℂ => (w - 1)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ => (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * (w - 1) ^ (-(k + 1 : ℤ)) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz1) fun w hw => ih w hw
    have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzpow_eq : ∀ (x : ℂ) (n : ℕ), x ^ (-(n : ℤ)) = (x⁻¹) ^ n := fun x n => by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hlin : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
      ((hasDerivAt_id z).sub (hasDerivAt_const z 1)).congr_deriv (by simp)
    have hev_pow : (fun w : ℂ => (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * (w - 1) ^ (-(k + 1 : ℤ))) =ᶠ[𝓝 z]
        fun w : ℂ => (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * ((w - 1)⁻¹) ^ (k + 1) := by
      refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hz1) fun w _ => ?_
      dsimp only
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, hzpow_eq]
    have hpow_inv : HasDerivAt (fun w : ℂ => (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * ((w - 1)⁻¹) ^ (k + 1))
        ((-1 : ℂ) ^ (k + 1) * (Nat.factorial (k + 1) : ℂ) * ((z - 1)⁻¹) ^ (k + 2)) z := by
      have hinv := (hlin.inv hzm1).pow (k + 1) |>.const_mul ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ))
      refine hinv.congr_deriv ?_
      have hsq : ((z - 1)⁻¹) ^ k * (-1 / (z - 1) ^ 2) = -(((z - 1)⁻¹) ^ (k + 2)) := by
        rw [neg_div, one_div, ← inv_pow (z - 1) 2, mul_neg, ← pow_add]
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℂ)]
      calc ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ)) *
            (((k + 1 : ℕ) : ℂ) * ((z - 1)⁻¹) ^ k * (-1 / (z - 1) ^ 2))
          = ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * ((k + 1 : ℕ) : ℂ)) *
              (((z - 1)⁻¹) ^ k * (-1 / (z - 1) ^ 2)) := by ring
        _ = ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * ((k + 1 : ℕ) : ℂ)) *
              (-(((z - 1)⁻¹) ^ (k + 2))) := by rw [hsq]
        _ = (-1 : ℂ) ^ k * (-1) * (((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ)) *
              ((z - 1)⁻¹) ^ (k + 2) := by ring
    have hpow := (hev_pow.hasDerivAt_iff).mpr hpow_inv
    have hzpow_rhs : (-1 : ℂ) ^ (k + 1) * (Nat.factorial (k + 1) : ℂ) * (z - 1) ^ (-(↑(k + 1) + 1 : ℤ)) =
        (-1 : ℂ) ^ (k + 1) * (Nat.factorial (k + 1) : ℂ) * ((z - 1)⁻¹) ^ (k + 2) := by
      rw [show -(↑(k + 1) + 1 : ℤ) = -((k + 2 : ℕ) : ℤ) by push_cast; ring, hzpow_eq]
    rw [iteratedDeriv_succ, hev.deriv_eq, hpow.deriv, ← hzpow_rhs]

public theorem zeta_neg_logDeriv_peeled_iteratedDeriv_bound {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / 30) (k : ℕ) :
    ‖((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) ((1 + δ : ℝ) : ℂ) -
      (((δ ^ (k + 1) : ℝ) : ℂ)⁻¹)‖ ≤ (k + 1 : ℝ) * 8 * 18 ^ (k + 1) := by
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ)
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (Metric.ball s₀ (1 / 5)) :=
    riemannZeta₁_analyticOnNhd_univ.mono (Set.subset_univ _)
  have hdisk_sub1 : ∀ z ∈ Metric.closedBall s₀ (1 / 6 : ℝ),
      ‖z - 1‖ ≤ 1 / 5 ∧ 0 < z.re ∧ ‖riemannZeta₁ z - 1‖ ≤ 1 / 2 := fun z hz => by
    have hz_cb : ‖z - s₀‖ ≤ 1 / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hs₀_1 : s₀ - 1 = (δ : ℂ) := by dsimp only [s₀]; push_cast; ring
    have hz1 : ‖z - 1‖ ≤ 1 / 5 := calc
      ‖z - 1‖ = ‖(z - s₀) + (s₀ - 1)‖ := by ring_nf
      _ ≤ ‖z - s₀‖ + ‖s₀ - 1‖ := norm_add_le _ _
      _ ≤ 1 / 6 + δ := by rw [hs₀_1, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; gcongr
      _ ≤ 1 / 5 := by linarith
    have hz_re : (4 / 5 : ℝ) ≤ z.re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - 1)).trans hz1)).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    have hz_norm : ‖z‖ ≤ 6 / 5 := calc
      ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 5 + 1 := by rw [norm_one]; linarith
      _ = 6 / 5 := by norm_num
    have hsub1 : ‖riemannZeta₁ z - 1‖ ≤ 1 / 2 := calc
      ‖riemannZeta₁ z - 1‖ ≤ ‖z - 1‖ * (1 + ‖z‖ / z.re) :=
        riemannZeta₁_sub_one_norm_le_of_re_pos (by linarith)
      _ ≤ (1 / 5) * (1 + (6 / 5) / (4 / 5)) := by gcongr
      _ = 1 / 2 := by norm_num
    exact ⟨hz1, by linarith, hsub1⟩
  have hf0 : riemannZeta₁ s₀ ≠ 0 := by
    have h := (hdisk_sub1 s₀ (Metric.mem_closedBall_self (by norm_num))).2.2
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h; linarith
  have hM : ∀ z ∈ Metric.closedBall s₀ (1 / 6 : ℝ), ‖riemannZeta₁ z‖ ≤ 3 / 2 := fun z hz => by
    have h := (hdisk_sub1 z hz).2.2
    calc ‖riemannZeta₁ z‖ = ‖(riemannZeta₁ z - 1) + 1‖ := by ring_nf
      _ ≤ ‖riemannZeta₁ z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := by rw [norm_one]; linarith
      _ = 3 / 2 := by norm_num
  have hs0_low : (1 / 2 : ℝ) ≤ ‖riemannZeta₁ s₀‖ := by
    have h := (hdisk_sub1 s₀ (Metric.mem_closedBall_self (by norm_num))).2.2
    have htri := norm_sub_norm_le (1 : ℂ) (1 - riemannZeta₁ s₀)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at htri
    linarith
  obtain ⟨Z_all, hZ_props, _, hZ_bound⟩ :=
    borel_caratheodory_peeled_iteratedDeriv_decomp (R := 1 / 6) (R₁ := 1 / 5) (M := 3 / 2)
      (by norm_num) (by norm_num) hf hf0 hM
  have hZ_empty : Z_all = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    obtain ⟨hρ_cb, hρ0, _⟩ := hZ_props ρ hρ
    have hρ_cb' : ρ ∈ Metric.closedBall s₀ (1 / 6 : ℝ) :=
      Metric.closedBall_subset_closedBall (by norm_num) hρ_cb
    have hsub := (hdisk_sub1 ρ hρ_cb').2.2
    rw [hρ0, zero_sub, norm_neg, norm_one] at hsub
    linarith
  have h_log6 : Real.log (2 * (3 / 2 : ℝ) / ‖riemannZeta₁ s₀‖) ≤ 2 := by
    have hratio : 2 * (3 / 2 : ℝ) / ‖riemannZeta₁ s₀‖ ≤ 6 := by
      rw [div_le_iff₀ (norm_pos_iff.mpr hf0)]; nlinarith
    have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (6 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27.le 2
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    calc Real.log (2 * (3 / 2 : ℝ) / ‖riemannZeta₁ s₀‖)
        ≤ Real.log 6 := Real.log_le_log (div_pos (by norm_num) (norm_pos_iff.mpr hf0)) hratio
      _ ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hexp2
      _ = 2 := Real.log_exp 2
  have hev_ζ : (fun w => -deriv riemannZeta w / riemannZeta w) =ᶠ[𝓝 s₀]
      (fun w => (w - 1)⁻¹ + (-deriv riemannZeta₁ w / riemannZeta₁ w)) := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by simp [s₀, hδ_pos] : 1 < s₀.re)) fun w hw => ?_
    have hw1 : w ≠ 1 := fun h => by subst h; simp at hw
    have hwζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
    dsimp only
    rw [neg_zeta_logDeriv_eq_zeta1 hw1 hwζ, one_div]; ring
  have hcd_inv : ContDiffAt ℂ k (fun w : ℂ => (w - 1)⁻¹) s₀ :=
    ((contDiffAt_id).sub (contDiffAt_const : ContDiffAt ℂ k (fun _ => (1 : ℂ)) s₀)).inv
      (by simp [s₀, hδ_pos.ne'] : s₀ - 1 ≠ 0)
  have hcd_ζ1 : ContDiffAt ℂ k (fun w => -deriv riemannZeta₁ w / riemannZeta₁ w) s₀ := by
    have han : AnalyticAt ℂ (fun w => -deriv riemannZeta₁ w / riemannZeta₁ w) s₀ := by
      have han1 := riemannZeta₁_analyticOnNhd_univ s₀ (Set.mem_univ _)
      exact han1.deriv.neg.div han1 hf0
    exact han.contDiffAt.of_le le_top
  have hs0_ne1 : s₀ ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [s₀] at this; linarith
  have hinv_k : ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      iteratedDeriv k (fun w : ℂ => (w - 1)⁻¹) s₀ = (((δ ^ (k + 1) : ℝ) : ℂ)⁻¹) := by
    rw [iteratedDeriv_sub_one_inv k s₀ hs0_ne1]
    have hs1_eq : s₀ - 1 = (δ : ℂ) := by dsimp only [s₀]; push_cast; ring
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hs1_eq, show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, show (-1 : ℂ) ^ k / (Nat.factorial k : ℂ) *
        ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * ((δ : ℂ) ^ (k + 1))⁻¹) =
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((Nat.factorial k : ℂ) / (Nat.factorial k : ℂ)) *
          ((δ : ℂ) ^ (k + 1))⁻¹ by ring,
      ← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, one_mul,
      div_self hfk, one_mul]
    push_cast; rfl
  rw [hev_ζ.iteratedDeriv_eq k, iteratedDeriv_fun_add hcd_inv hcd_ζ1, mul_add, hinv_k,
    add_sub_cancel_left]
  have hZ_k := hZ_bound k
  rw [hZ_empty, Finset.sum_empty, add_zero] at hZ_k
  have h18 : (1 : ℝ) / ((1 / 6 : ℝ) / 3) ^ (k + 1) = (18 : ℝ) ^ (k + 1) := by
    rw [← one_div_pow]; congr 1; norm_num
  calc ‖((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          iteratedDeriv k (fun w => -deriv riemannZeta₁ w / riemannZeta₁ w) s₀‖
      ≤ (k + 1 : ℝ) * (4 * Real.log (2 * (3 / 2 : ℝ) / ‖riemannZeta₁ s₀‖)) /
          ((1 / 6 : ℝ) / 3) ^ (k + 1) := hZ_k
    _ = (k + 1 : ℝ) * (4 * Real.log (2 * (3 / 2 : ℝ) / ‖riemannZeta₁ s₀‖)) * (18 : ℝ) ^ (k + 1) := by
          rw [div_eq_mul_one_div, ← mul_assoc, h18]
    _ ≤ (k + 1 : ℝ) * 8 * (18 : ℝ) ^ (k + 1) := by gcongr; linarith

#print axioms coupled_char_osc_weight_nonneg
#print axioms mul_ne_one_of_real_primitive_and_distinct_primitive
#print axioms coupled_same_char_collapse_eq
#print axioms dirichlet_neg_logDeriv_eq_LSeries_twist
#print axioms dirichlet_coupled_iteratedDeriv_nonneg
#print axioms zeta_neg_logDeriv_peeled_iteratedDeriv_bound

end
end ExactFlickerTheorem.RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
