module

public import RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripPrelims

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine

@[expose] public section

/-!
# `GRH60b` Prelims — `K=4` SOS Cosine Polynomial, General `P_K` Positivity & `R=4/5, 9/10` Helpers

Preliminaries for `StechkinHigherCosineStripWideningEngine`:
1. `K=4` SOS cosine polynomial `47 + 80 cos θ + 49 cos 2θ + 20 cos 3θ + 4 cos 4θ = 2 (3 + 5 cos θ + 2 cos 2θ)^2 ≥ 0`,
   generalized finite cosine-polynomial log-derivative positivity (`ζ` and `L(s, χ)`), and Stechkin `1/√5` pairing.
2. `R = 4/5` and `R = 9/10` Borel–Carathéodory helpers and `|t| ≥ 1` `1 / 1700` strip for `riemannZeta`.
-/

/-- Explicit `K=4` nonnegative SOS cosine coefficients `[47, 80, 49, 20, 4]`. -/
def k4Coeff : ℕ → ℝ
  | 0 => 47
  | 1 => 80
  | 2 => 49
  | 3 => 20
  | 4 => 4
  | _ => 0

theorem k4_sos_cosine_identity (θ : ℝ) :
    47 + 80 * Real.cos θ + 49 * Real.cos (2 * θ) + 20 * Real.cos (3 * θ) + 4 * Real.cos (4 * θ) =
      2 * (3 + 5 * Real.cos θ + 2 * Real.cos (2 * θ)) ^ 2 ∧
    0 ≤ 47 + 80 * Real.cos θ + 49 * Real.cos (2 * θ) + 20 * Real.cos (3 * θ) + 4 * Real.cos (4 * θ) := by
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.sin_two_mul, h2]
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    calc (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ
        = (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2 := by ring
      _ = (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.cos θ * (1 - Real.cos θ ^ 2) := by rw [hs]
      _ = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by ring
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  have hid : 47 + 80 * Real.cos θ + 49 * Real.cos (2 * θ) + 20 * Real.cos (3 * θ) + 4 * Real.cos (4 * θ) =
      2 * (3 + 5 * Real.cos θ + 2 * Real.cos (2 * θ)) ^ 2 := by
    rw [h4, h3, h2]; ring
  exact ⟨hid, by rw [hid]; positivity⟩

theorem k4_re_unit_nonneg {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 47 + 80 * z.re + 49 * (z ^ 2).re + 20 * (z ^ 3).re + 4 * (z ^ 4).re := by
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at h; linarith
  have h2 : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by rw [sq, Complex.mul_re]; linarith
  have h2im : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, Complex.mul_im]; ring
  have him2 : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
  have h3 : (z ^ 3).re = 4 * z.re ^ 3 - 3 * z.re := by
    rw [pow_succ, Complex.mul_re, h2, h2im]
    rw [show 2 * z.re * z.im * z.im = 2 * z.re * z.im ^ 2 by ring, him2]; ring
  have h4 : (z ^ 4).re = 8 * z.re ^ 4 - 8 * z.re ^ 2 + 1 := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, sq, Complex.mul_re, h2, h2im]; nlinarith
  have hid : 47 + 80 * z.re + 49 * (z ^ 2).re + 20 * (z ^ 3).re + 4 * (z ^ 4).re =
      2 * (1 + 5 * z.re + 4 * z.re ^ 2) ^ 2 := by rw [h2, h3, h4]; ring
  rw [hid]; positivity

private lemma unit_complex_pow_re_eq_cos {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, ∀ k : ℕ, (z ^ k).re = Real.cos (k * θ) := by
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at h; linarith
  have hre_bd : -1 ≤ z.re ∧ z.re ≤ 1 := by
    have h1 := Complex.abs_re_le_norm z; rw [hz] at h1; exact abs_le.mp h1
  let α : ℝ := Real.arccos z.re
  let θ : ℝ := if 0 ≤ z.im then α else -α
  have hcos : Real.cos θ = z.re := by
    dsimp only [θ, α]; split_ifs
    · exact Real.cos_arccos hre_bd.1 hre_bd.2
    · rw [Real.cos_neg]; exact Real.cos_arccos hre_bd.1 hre_bd.2
  have hsin : Real.sin θ = z.im := by
    have hca : Real.cos α = z.re := Real.cos_arccos hre_bd.1 hre_bd.2
    have hca2 : Real.cos α ^ 2 = z.re ^ 2 := by rw [hca]
    have hs2 : Real.sin α ^ 2 = z.im ^ 2 := by linarith [Real.sin_sq_add_cos_sq α, hca2, hns]
    have harc : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    dsimp only [θ]; split_ifs with him
    · exact (sq_eq_sq₀ harc him).mp hs2
    · have him_neg : z.im ≤ 0 := le_of_not_ge him
      rw [Real.sin_neg]
      have heq := (sq_eq_sq₀ harc (by linarith : 0 ≤ -z.im)).mp (by linarith)
      linarith
  have hz_exp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, hcos, hsin]; apply Complex.ext <;> simp
  refine ⟨θ, fun k => ?_⟩
  rw [hz_exp, ← Complex.exp_natCast_mul]
  have hmul : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hmul, Complex.exp_ofReal_mul_I_re]

private lemma norm_natCast_cpow_imag_eq_one' {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  simp [Complex.neg_re, Complex.mul_re]

theorem trigPoly_zeta_logDeriv_nonneg {K : ℕ} {a : ℕ → ℝ}
    (ha_nn : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range (K + 1), a k * Real.cos ((k : ℝ) * θ))
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ ∑ k ∈ Finset.range (K + 1),
      a k * (-deriv riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
        riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re := by
  have hre : ∀ k : ℕ, 1 < ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)).re := fun k => by simp [hσ]
  have hsum_k : ∀ k : ℕ, Summable (fun n : ℕ =>
      a k * (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
        ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re) := fun k =>
    (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt (hre k)).hasSum).summable.mul_left (a k)
  have hrw_k : ∀ k : ℕ,
      a k * (-deriv riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
          riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re =
        ∑' n : ℕ, a k * (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
          ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re := fun k => by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hre k)]
    unfold LSeries
    rw [← (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt (hre k)).hasSum).tsum_eq, ← tsum_mul_left]
  simp_rw [hrw_k]; rw [← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    set w : ℂ := (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
    obtain ⟨θ, hθ⟩ := unit_complex_pow_re_eq_cos (norm_natCast_cpow_imag_eq_one' hn1 t)
    have hterm_k : ∀ k : ℕ,
        (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
          ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos ((k : ℝ) * θ) := fun k => by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
        show -((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) = (-(σ : ℂ)) + (k : ℂ) * (-(Complex.I * (t : ℂ))) by ring,
        Complex.cpow_add _ _ hnC, Complex.cpow_nat_mul,
        show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        ← mul_assoc,
        show (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
      change ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (w ^ k).re = _
      rw [hθ k]
    simp_rw [hterm_k]
    have hfac : (∑ k ∈ Finset.range (K + 1),
          a k * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos ((k : ℝ) * θ))) =
        (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) *
          ∑ k ∈ Finset.range (K + 1), a k * Real.cos ((k : ℝ) * θ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (ha_nn θ)

theorem trigPoly_dirichlet_logDeriv_nonneg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {K : ℕ} {a : ℕ → ℝ}
    (ha_nn : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range (K + 1), a k * Real.cos ((k : ℝ) * θ))
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ ∑ k ∈ Finset.range (K + 1),
      a k * (-deriv (DirichletCharacter.LFunction (χ ^ k)) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction (χ ^ k) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re := by
  have hre : ∀ k : ℕ, 1 < ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)).re := fun k => by simp [hσ]
  have hrw_k : ∀ k : ℕ,
      a k * (-deriv (DirichletCharacter.LFunction (χ ^ k)) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction (χ ^ k) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re =
        ∑' n : ℕ, a k * (LSeries.term ((fun m : ℕ => (χ ^ k) m) *
          (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)))
          ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re := fun k => by
    rw [DirichletCharacter.LFunction_eq_LSeries (χ ^ k) (hre k),
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (χ ^ k) (hre k),
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq (χ ^ k) (hre k)]
    unfold LSeries
    have Hk := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ k) (hre k)).hasSum
    rw [← (Complex.hasSum_re Hk).tsum_eq, ← tsum_mul_left]
  have hsum_k : ∀ k : ℕ, Summable (fun n : ℕ =>
      a k * (LSeries.term ((fun m : ℕ => (χ ^ k) m) *
        (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)))
        ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re) := fun k =>
    (Complex.hasSum_re (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ k) (hre k)).hasSum).summable.mul_left (a k)
  simp_rw [hrw_k]; rw [← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    by_cases hu : IsUnit (n : ZMod N)
    · have hnorm_χ : ‖χ (n : ZMod N)‖ = 1 := by rw [← hu.unit_spec, DirichletCharacter.unit_norm_eq_one]
      set w : ℂ := χ (n : ZMod N) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
      have hw_norm : ‖w‖ = 1 := by rw [norm_mul, hnorm_χ, norm_natCast_cpow_imag_eq_one' hn1 t, mul_one]
      obtain ⟨θ, hθ⟩ := unit_complex_pow_re_eq_cos hw_norm
      have hterm_k : ∀ k : ℕ,
          (LSeries.term ((fun m : ℕ => (χ ^ k) m) *
            (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)))
            ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re =
            ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos ((k : ℝ) * θ) := fun k => by
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg,
          show -((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) = (-(σ : ℂ)) + (k : ℂ) * (-(Complex.I * (t : ℂ))) by ring,
          Complex.cpow_add _ _ hnC, Complex.cpow_nat_mul,
          show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hχk : (χ ^ k) (n : ZMod N) = (χ (n : ZMod N)) ^ k := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [MulChar.one_apply hu]
          · exact χ.pow_apply' hk0 _
        rw [hχk]
        have hrew : (χ (n : ZMod N)) ^ k * (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ k) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * (w ^ k) := by
          dsimp only [w]
          change (χ (n : ZMod N)) ^ k * (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ k) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (χ (n : ZMod N) * ((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ k
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul, hθ k]
      simp_rw [hterm_k]
      have hfac : (∑ k ∈ Finset.range (K + 1),
            a k * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos ((k : ℝ) * θ))) =
          (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) *
            ∑ k ∈ Finset.range (K + 1), a k * Real.cos ((k : ℝ) * θ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (ha_nn θ)
    · have hzero_k : ∀ k : ℕ, (LSeries.term ((fun m : ℕ => (χ ^ k) m) *
          (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)))
          ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) n).re = 0 := fun k => by
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, (χ ^ k).map_nonunit hu, zero_mul, zero_div, Complex.zero_re]
      simp [hzero_k]

theorem stechkin_invSqrt5_k4_pairing :
    (∀ {σ : ℝ}, 1 < σ → ∀ t : ℝ,
      0 ≤ ∑ k ∈ Finset.range 5,
        k4Coeff k * (-deriv riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
          riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re) ∧
    (∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ}, 1 < σ → ∀ t : ℝ,
      0 ≤ ∑ k ∈ Finset.range 5,
        k4Coeff k * (-deriv (DirichletCharacter.LFunction (χ ^ k))
            ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction (χ ^ k) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re) ∧
    (∀ {σ β γ t : ℝ}, 1 < σ → 0 ≤ β → β ≤ 1 →
      let σ₁ : ℝ := (1 + Real.sqrt (1 + 4 * σ ^ 2)) / 2
      0 ≤ ∑ k ∈ Finset.range 5, k4Coeff k *
        (stechkinSymKernel σ β ((k : ℝ) * t - γ) -
          (1 / Real.sqrt 5 : ℝ) * stechkinSymKernel σ₁ β ((k : ℝ) * t - γ))) ∧
    ((153 : ℝ) / (Real.sqrt 80 - Real.sqrt 47) ^ 2 < 36 ∧
      (36 : ℝ) < 5 / (2 - Real.sqrt 3) ^ 2) := by
  have ha_nn : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range 5, k4Coeff k * Real.cos ((k : ℝ) * θ) := fun θ => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, k4Coeff]
    have hcos := (k4_sos_cosine_identity θ).2; norm_num at hcos ⊢; linarith [hcos]
  have hk4_nn : ∀ k : ℕ, 0 ≤ k4Coeff k := fun k => by
    rcases k with _ | _ | _ | _ | _ | k <;> simp [k4Coeff]
  refine ⟨fun {σ} hσ t => trigPoly_zeta_logDeriv_nonneg ha_nn hσ t,
    fun {N} _ χ {σ} hσ t => trigPoly_dirichlet_logDeriv_nonneg χ ha_nn hσ t,
    fun {σ β γ t} hσ hβ0 hβ1 => ?_, ?_⟩
  · intro σ₁; refine Finset.sum_nonneg fun k _ => mul_nonneg (hk4_nn k) ?_
    have hst := stechkin_invSqrt5_functionalSymmetry_and_hemisphere_collar.1
      (σ := σ) (β := β) (γ := (k : ℝ) * t - γ) hσ hβ0 hβ1
    dsimp only at hst; linarith
  · have h80_47 : Real.sqrt 47 < Real.sqrt 80 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiff_k4 : (415 / 200 : ℝ) < Real.sqrt 80 - Real.sqrt 47 := by
      have h80_gt : (894 / 100 : ℝ) < Real.sqrt 80 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h47_lt : Real.sqrt 47 < (686 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hsq_k4 : (415 / 200 : ℝ) ^ 2 < (Real.sqrt 80 - Real.sqrt 47) ^ 2 := by nlinarith
    have h3_lt2 : Real.sqrt 3 < (2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hdiff_341 : (0 : ℝ) < 2 - Real.sqrt 3 := by linarith
    have hsq_341 : (2 - Real.sqrt 3) ^ 2 < (27 / 100 : ℝ) ^ 2 := by nlinarith
    constructor
    · rw [div_lt_iff₀ (by positivity)]
      calc (153 : ℝ) < 36 * (415 / 200 : ℝ) ^ 2 := by norm_num
        _ < 36 * (Real.sqrt 80 - Real.sqrt 47) ^ 2 := by gcongr
    · rw [lt_div_iff₀ (by positivity)]
      calc (36 : ℝ) * (2 - Real.sqrt 3) ^ 2 < 36 * (27 / 100 : ℝ) ^ 2 := by gcongr
        _ < 5 := by norm_num

theorem inv_delta_add_one_sub_ge {D R_s L β : ℝ} (hD : 0 < D) (hR : 0 < R_s) (hL : 0 < L)
    (hβ1 : β < 1) (hlo : 1 - 1 / (R_s * L) ≤ β) :
    (D * R_s / (D + R_s)) * L ≤ 1 / (1 / (D * L) + (1 - β)) := by
  have hpos : 0 < 1 / (D * L) + (1 - β) := by positivity
  rw [le_div_iff₀ hpos]
  have h1mβ : 1 - β ≤ 1 / (R_s * L) := by linarith
  have hle : 1 / (D * L) + (1 - β) ≤ ((D + R_s) / (D * R_s)) / L := by
    calc 1 / (D * L) + (1 - β) ≤ 1 / (D * L) + 1 / (R_s * L) := by gcongr
      _ = ((D + R_s) / (D * R_s)) / L := by field_simp [hL.ne', hD.ne', hR.ne']; ring
  calc (D * R_s / (D + R_s)) * L * (1 / (D * L) + (1 - β))
      ≤ (D * R_s / (D + R_s)) * L * (((D + R_s) / (D * R_s)) / L) := by gcongr
    _ = 1 := by field_simp [hL.ne', hD.ne', hR.ne', (add_pos hD hR).ne']

theorem mem_closedBall_strip {σ β t r R_s L : ℝ} (hβ1 : β < 1) (hlo : 1 - 1 / (R_s * L) ≤ β)
    (hδ_pos : 0 < σ - 1) (hbd : (σ - 1) + 1 / (R_s * L) ≤ r) :
    ((β : ℂ) + Complex.I * (t : ℂ)) ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) r := by
  rw [Metric.mem_closedBall, dist_eq_norm,
    show ((β : ℂ) + Complex.I * (t : ℂ)) - ((σ : ℂ) + Complex.I * (t : ℂ)) = ((β - σ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonpos (by linarith)]
  linarith

theorem zeta_re_neg_logDeriv_R45 {σ y t B_arg D_max L_lb c_bc : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 500) (hy1 : 1 ≤ |y|) (hy_le : |y| ≤ 4 * |t|)
    (hB1 : 1 ≤ B_arg) (hD_pos : 0 < D_max)
    (hL_pos : 0 < L_lb) (hL_lb : L_lb < Real.log (B_arg * (|t| + 3)))
    (hinv_le : 1 / (σ - 1) ≤ D_max * Real.log (B_arg * (|t| + 3)))
    (m_pow : ℕ) (hm_le : 40 * (501 / 500 : ℝ) * D_max ≤ (2 : ℝ) ^ m_pow)
    (hc_bc : 5 * ((m_pow : ℝ) * (7 / 10 : ℝ) / L_lb + 3 / 2) ≤ c_bc) (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (y : ℂ)) (2 / 5) ∧ riemannZeta ρ = 0) :
    (-deriv riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) / riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))).re ≤
      c_bc * Real.log (B_arg * (|t| + 3)) - ∑ ρ ∈ Z_keep, (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - ρ)).re := by
  set L_B : ℝ := Real.log (B_arg * (|t| + 3))
  have hL_B_pos : 0 < L_B := lt_trans hL_pos hL_lb
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  let R : ℝ := 4 / 5; let R₁ : ℝ := 9 / 10; let M : ℝ := 20 * (|t| + 3)
  have hR : 0 < R := by norm_num
  have hRR₁ : R < R₁ := by norm_num
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_im : s₀.im = y := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; exact hσ1
  have hf : AnalyticOnNhd ℂ riemannZeta (Metric.ball s₀ R₁) :=
    riemannZeta_analyticOnNhd_ne_one.mono fun z hz => by
      have hzim : |z.im - y| ≤ ‖z - s₀‖ := by simpa [s₀, hs₀_im, Complex.sub_im] using Complex.abs_im_le_norm (z - s₀)
      have hz_ball : ‖z - s₀‖ < R₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have him_pos : (1 / 10 : ℝ) < |z.im| := by
        have htri := abs_sub_abs_le_abs_sub y z.im; rw [abs_sub_comm] at htri; dsimp only [R₁] at hz_ball; linarith
      intro h1; rw [h1, Complex.one_im, abs_zero] at him_pos; linarith
  have hf0 : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs₀_gt1.le
  have hM : ∀ z ∈ Metric.closedBall s₀ R, ‖riemannZeta z‖ ≤ M := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - s₀‖ := by simpa [s₀, hs₀_re, Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    have hzim_diff : |z.im - y| ≤ ‖z - s₀‖ := by simpa [s₀, hs₀_im, Complex.sub_im] using Complex.abs_im_le_norm (z - s₀)
    have hz_re : (1 / 5 : ℝ) < z.re := by have h1 := (abs_le.mp (hzre_diff.trans hcb)).1; dsimp only [R] at h1; linarith
    have hz_im : (1 / 5 : ℝ) ≤ |z.im| := by
      have htri := abs_sub_abs_le_abs_sub y z.im; rw [abs_sub_comm] at htri; dsimp only [R] at hcb; linarith
    have hzm1_ge : (1 / 5 : ℝ) ≤ ‖z - 1‖ := by
      have him1 : |z.im| ≤ ‖z - 1‖ := by simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (z - 1)
      linarith
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1, sub_self, norm_zero] at hzm1_ge; linarith
    have hs₀_norm : ‖s₀‖ ≤ σ + |y| := by
      calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = σ + |y| := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_norm : ‖z‖ ≤ 4 * |t| + 2 := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ R + (σ + |y|) := by gcongr
        _ ≤ 4 / 5 + (1 + 1 / 500 + 4 * |t|) := by dsimp only [R]; linarith
        _ ≤ 4 * |t| + 2 := by linarith
    have hzeta_le := riemannZeta_norm_le_of_re_pos_ne_one (by linarith) hz_ne1
    have hinv_le5 : 1 / ‖z - 1‖ ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hdiv_le : ‖z‖ / z.re ≤ 5 * (4 * |t| + 2) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    calc ‖riemannZeta z‖ ≤ 1 / ‖z - 1‖ + 1 + ‖z‖ / z.re := hzeta_le
      _ ≤ 5 + 1 + 5 * (4 * |t| + 2) := by linarith
      _ ≤ 20 * (|t| + 3) := by linarith [abs_nonneg t]
  have h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), riemannZeta z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt; exact riemannZeta_ne_zero_of_one_le_re (by linarith [not_le.mp hgt]) hz0
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hRR₁ hf hf0 hM h_half Z_keep fun ρ hρ => by
    have hρ' := hZ ρ hρ; have hrad : R / 2 = 2 / 5 := by dsimp only [R]; norm_num
    exact ⟨by rw [hrad]; exact hρ'.1, hρ'.2⟩
  have h_low : (σ - 1) / (501 / 500 : ℝ) ≤ ‖riemannZeta s₀‖ := by
    have hge := riemannZeta_norm_ge_of_one_lt_re hs₀_gt1; rw [hs₀_re] at hge
    exact (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)).trans hge
  have hσm1 : 0 < σ - 1 := by linarith
  have hratio_le : 2 * M / ‖riemannZeta s₀‖ ≤ (2 : ℝ) ^ m_pow * (B_arg * (|t| + 3) * L_B) := by
    have h1 : 2 * M / ‖riemannZeta s₀‖ ≤ 2 * M / ((σ - 1) / (501 / 500)) :=
      div_le_div_of_nonneg_left (by dsimp only [M]; positivity) (by positivity) h_low
    have h2 : 2 * M / ((σ - 1) / (501 / 500)) = (40 * (501 / 500 : ℝ) * (1 / (σ - 1))) * (|t| + 3) := by
      dsimp only [M]; field_simp [hσm1.ne']; ring
    rw [h2] at h1
    have hB_t3 : |t| + 3 ≤ B_arg * (|t| + 3) := by nlinarith [abs_nonneg t]
    calc 2 * M / ‖riemannZeta s₀‖
        ≤ (40 * (501 / 500 : ℝ) * (D_max * L_B)) * (|t| + 3) :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by positivity))
      _ ≤ (40 * (501 / 500 : ℝ) * D_max) * (B_arg * (|t| + 3) * L_B) := by
          rw [show (40 * (501 / 500 : ℝ) * (D_max * L_B)) * (|t| + 3) =
            (40 * (501 / 500 : ℝ) * D_max) * ((|t| + 3) * L_B) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_t3 hL_B_pos.le) (by positivity)
      _ ≤ (2 : ℝ) ^ m_pow * (B_arg * (|t| + 3) * L_B) := mul_le_mul_of_nonneg_right hm_le (by positivity)
  have hlog_le : Real.log (2 * M / ‖riemannZeta s₀‖) ≤ (c_bc / 5) * L_B := by
    have h2M_pos : 0 < 2 * M / ‖riemannZeta s₀‖ := div_pos (by dsimp only [M]; positivity) (norm_pos_iff.mpr hf0)
    have harg_pos : 0 < B_arg * (|t| + 3) := by positivity
    have hm_nn : (0 : ℝ) ≤ (m_pow : ℝ) := Nat.cast_nonneg m_pow
    have hm_bound : (m_pow : ℝ) * (7 / 10 : ℝ) ≤ ((m_pow : ℝ) * (7 / 10 : ℝ) / L_lb) * L_B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]; nlinarith [hm_nn, hL_lb]
    calc Real.log (2 * M / ‖riemannZeta s₀‖)
        ≤ Real.log ((2 : ℝ) ^ m_pow * (B_arg * (|t| + 3) * L_B)) := Real.log_le_log h2M_pos hratio_le
      _ = m_pow * Real.log 2 + L_B + Real.log L_B := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul harg_pos.ne' hL_B_pos.ne', Real.log_pow]
            dsimp only [L_B]; ring
      _ ≤ m_pow * (7 / 10) + L_B + L_B / 2 := by
            have h2 := mul_le_mul_of_nonneg_left log_two_lt_seven_tenths.le hm_nn
            linarith [two_mul_log_le_self hL_B_pos]
      _ ≤ ((m_pow : ℝ) * (7 / 10 : ℝ) / L_lb + 3 / 2) * L_B := by linarith
      _ ≤ (c_bc / 5) * L_B := by nlinarith [hL_B_pos]
  have hZ_sub : ∑ ρ ∈ Z_keep, (1 / (s₀ - ρ)).re ≤
      ∑ ρ ∈ Z_keep, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (1 / (s₀ - ρ)).re := by
    refine Finset.sum_le_sum fun ρ hρ => ?_; obtain ⟨hρ_cb, hρ0⟩ := hZ ρ hρ
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt riemannZeta ρ).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero (by positivity) hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hρ0
    have hre_lt : ρ.re < s₀.re := by by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (by linarith [not_lt.mp hge]) hρ0
    nlinarith [re_inv_sub_nonneg hre_lt]
  have h4R : (4 / R) * Real.log (2 * M / ‖riemannZeta s₀‖) ≤ c_bc * L_B := by dsimp only [R]; linarith only [hlog_le]
  linarith only [hbc, h4R, hZ_sub]

theorem zeta1_re_neg_logDeriv_box_R910' {σ y d_lb B_log M_bd : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 600) (hM_pos : 0 < M_bd)
    (hM_bd : ∀ z : ℂ, ‖z - ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤ 9 / 10 →
      1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ M_bd)
    (hd_pos : 0 < d_lb) (hd_le : d_lb ≤ ‖((σ : ℂ) + Complex.I * (y : ℂ)) - 1‖ * (σ - 1))
    (hB_log : Real.log (2 * M_bd * (601 / 600 : ℝ) / d_lb) ≤ B_log) (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (y : ℂ)) (9 / 20) ∧ riemannZeta₁ ρ = 0) :
    (-deriv riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ)) / riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ))).re ≤
      (40 / 9 : ℝ) * B_log - ∑ ρ ∈ Z_keep, (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - ρ)).re := by
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ); let R : ℝ := 9 / 10; let R₁ : ℝ := 19 / 20
  have hR : 0 < R := by norm_num
  have hRR₁ : R < R₁ := by norm_num
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; exact hσ1
  have hs₀_ne1 : s₀ ≠ 1 := fun h => by rw [h, Complex.one_re] at hs₀_gt1; exact lt_irrefl 1 hs₀_gt1
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (Metric.ball s₀ R₁) := riemannZeta₁_analyticOnNhd_univ.mono (Set.subset_univ _)
  have hf0 : riemannZeta₁ s₀ ≠ 0 := fun h0 => by
    have hz := riemannZeta_eq_inv_sub_mul hs₀_ne1; rw [h0, mul_zero] at hz
    exact riemannZeta_ne_zero_of_one_le_re hs₀_gt1.le hz
  have hM : ∀ z ∈ Metric.closedBall s₀ R, ‖riemannZeta₁ z‖ ≤ M_bd := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - s₀‖ := by simpa [s₀, hs₀_re, Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    have hz_re : (1 / 10 : ℝ) < z.re := by have h1 := (abs_le.mp (hzre_diff.trans hcb)).1; dsimp only [R] at h1; linarith
    exact (riemannZeta₁_norm_le_of_re_pos (by linarith)).trans (hM_bd z hcb)
  have h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), riemannZeta₁ z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt; have hgt1 : 1 < z.re := by linarith [not_le.mp hgt]
    have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hgt1; exact lt_irrefl 1 hgt1
    have hz := riemannZeta_eq_inv_sub_mul hne1; rw [hz0, mul_zero] at hz; exact riemannZeta_ne_zero_of_one_le_re hgt1.le hz
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hRR₁ hf hf0 hM h_half Z_keep fun ρ hρ => by
    have hρ' := hZ ρ hρ; have hrad : R / 2 = 9 / 20 := by dsimp only [R]; norm_num
    exact ⟨by rw [hrad]; exact hρ'.1, hρ'.2⟩
  have h_low : d_lb / (601 / 600 : ℝ) ≤ ‖riemannZeta₁ s₀‖ := by
    have hge := riemannZeta_norm_ge_of_one_lt_re hs₀_gt1; rw [hs₀_re] at hge
    have h1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by rw [riemannZeta_eq_inv_sub_mul hs₀_ne1]; field_simp [sub_ne_zero.mpr hs₀_ne1]
    rw [h1, norm_mul]
    have hle1 : (σ - 1) / (601 / 600 : ℝ) ≤ (σ - 1) / σ := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    calc d_lb / (601 / 600 : ℝ) ≤ (‖s₀ - 1‖ * (σ - 1)) / (601 / 600 : ℝ) := by gcongr
      _ = ‖s₀ - 1‖ * ((σ - 1) / (601 / 600 : ℝ)) := by ring
      _ ≤ ‖s₀ - 1‖ * ((σ - 1) / σ) := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ := mul_le_mul_of_nonneg_left hge (norm_nonneg _)
  have hratio_le : 2 * M_bd / ‖riemannZeta₁ s₀‖ ≤ 2 * M_bd * (601 / 600 : ℝ) / d_lb :=
    calc 2 * M_bd / ‖riemannZeta₁ s₀‖ ≤ 2 * M_bd / (d_lb / (601 / 600 : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) h_low
      _ = 2 * M_bd * (601 / 600 : ℝ) / d_lb := by rw [div_div_eq_mul_div]
  have hlog_le : Real.log (2 * M_bd / ‖riemannZeta₁ s₀‖) ≤ B_log :=
    (Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hf0)) hratio_le).trans hB_log
  have hZ_sub : ∑ ρ ∈ Z_keep, (1 / (s₀ - ρ)).re ≤ ∑ ρ ∈ Z_keep, ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) * (1 / (s₀ - ρ)).re := by
    refine Finset.sum_le_sum fun ρ hρ => ?_; obtain ⟨hρ_cb, hρ0⟩ := hZ ρ hρ
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt riemannZeta₁ ρ).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero (by positivity) hf hf0 (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hρ0
    have hre_lt : ρ.re < s₀.re := by
      by_contra hge; have hge1 : 1 ≤ ρ.re := by linarith [not_lt.mp hge]
      have hne1 : ρ ≠ 1 := fun h => by rw [h, riemannZeta₁_one] at hρ0; exact one_ne_zero hρ0
      have hz := riemannZeta_eq_inv_sub_mul hne1; rw [hρ0, mul_zero] at hz; exact riemannZeta_ne_zero_of_one_le_re hge1 hz
    nlinarith [re_inv_sub_nonneg hre_lt]
  have h4R : (4 / R) * Real.log (2 * M_bd / ‖riemannZeta₁ s₀‖) ≤ (40 / 9 : ℝ) * B_log := by dsimp only [R]; linarith only [hlog_le]
  linarith only [hbc, h4R, hZ_sub]

theorem dirichletL_re_neg_logDeriv_R45 {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {σ y t D_max : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 500) (hy_le : |y| ≤ 4 * |t|)
    (hinv_le : 1 / (σ - 1) ≤ D_max * Real.log ((N : ℝ) * (|t| + 3)))
    (m_pow : ℕ) (hm_le : 40 * (501 / 500 : ℝ) * D_max ≤ (2 : ℝ) ^ m_pow)
    (c_bc : ℝ) (hc_bc : 5 * (m_pow * (7 / 10 : ℝ) / (5 / 3 : ℝ) + 3 / 2) ≤ c_bc)
    (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (y : ℂ)) (2 / 5) ∧
      DirichletCharacter.LFunction ψ ρ = 0) :
    (-deriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (y : ℂ)) /
        DirichletCharacter.LFunction ψ ((σ : ℂ) + Complex.I * (y : ℂ))).re ≤
      c_bc * Real.log ((N : ℝ) * (|t| + 3)) -
        ∑ ρ ∈ Z_keep, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
          (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - ρ)).re := by
  set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hL_gt : (5 / 3 : ℝ) < L_N :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))
  have hL_pos : 0 < L_N := by linarith
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  let M : ℝ := 20 * (N : ℝ) * (|t| + 3); let R : ℝ := 4 / 5; let R₁ : ℝ := 1
  have hR : 0 < R := by norm_num
  have hRR₁ : R < R₁ := by norm_num
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; exact hσ1
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (Metric.ball s₀ R₁) :=
    (LFunction_analyticOnNhd_univ hψ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction ψ s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hs₀_gt1.le
  have hM : ∀ z ∈ Metric.closedBall s₀ R, ‖DirichletCharacter.LFunction ψ z‖ ≤ M := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - s₀‖ := by simpa [s₀, hs₀_re, Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    have hz_re : (1 / 5 : ℝ) < z.re := by have h1 := (abs_le.mp (hzre_diff.trans hcb)).1; dsimp only [R] at h1; linarith
    have hs₀_norm : ‖s₀‖ ≤ σ + |y| := by
      calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = σ + |y| := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_norm : ‖z‖ ≤ 4 * (|t| + 1) := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ R + (σ + |y|) := by gcongr
        _ ≤ 4 / 5 + (1 + 1 / 500 + 4 * |t|) := by dsimp only [R]; linarith
        _ ≤ 4 * (|t| + 1) := by linarith [abs_nonneg t]
    calc ‖DirichletCharacter.LFunction ψ z‖ ≤ (N : ℝ) * ‖z‖ / z.re := LFunction_norm_le_of_re_pos hψ (by linarith)
      _ ≤ (N : ℝ) * (4 * (|t| + 1)) / (1 / 5) := div_le_div₀ (by positivity) (by gcongr) (by norm_num) hz_re.le
      _ ≤ M := by dsimp only [M]; nlinarith [abs_nonneg t]
  have h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), DirichletCharacter.LFunction ψ z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt; exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith [not_le.mp hgt]) hz0
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hRR₁ hf hf0 hM h_half Z_keep fun ρ hρ => by
    have hρ' := hZ ρ hρ; have hrad : R / 2 = 2 / 5 := by dsimp only [R]; norm_num
    exact ⟨by rw [hrad]; exact hρ'.1, hρ'.2⟩
  have h_low : (σ - 1) / (501 / 500 : ℝ) ≤ ‖DirichletCharacter.LFunction ψ s₀‖ := by
    have hge := LFunction_norm_ge_of_one_lt_re ψ hs₀_gt1; rw [hs₀_re] at hge
    exact (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)).trans hge
  have hσm1 : 0 < σ - 1 := by linarith
  have hratio_le : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤ (2 : ℝ) ^ m_pow * ((N : ℝ) * (|t| + 3) * L_N) := by
    have h1 : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤ 2 * M / ((σ - 1) / (501 / 500)) :=
      div_le_div_of_nonneg_left (by dsimp only [M]; positivity) (by positivity) h_low
    have h2 : 2 * M / ((σ - 1) / (501 / 500)) = (40 * (501 / 500 : ℝ) * (1 / (σ - 1))) * ((N : ℝ) * (|t| + 3)) := by
      dsimp only [M]; field_simp [hσm1.ne']; ring
    rw [h2] at h1
    calc 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖
        ≤ (40 * (501 / 500 : ℝ) * (D_max * L_N)) * ((N : ℝ) * (|t| + 3)) :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by positivity))
      _ = (40 * (501 / 500 : ℝ) * D_max) * ((N : ℝ) * (|t| + 3) * L_N) := by ring
      _ ≤ (2 : ℝ) ^ m_pow * ((N : ℝ) * (|t| + 3) * L_N) := mul_le_mul_of_nonneg_right hm_le (by positivity)
  have hlog_le : Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤ (c_bc / 5) * L_N := by
    have h2M_pos : 0 < 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ := div_pos (by dsimp only [M]; positivity) (norm_pos_iff.mpr hf0)
    have harg_pos : 0 < (N : ℝ) * (|t| + 3) := by positivity
    have hm_nn : (0 : ℝ) ≤ (m_pow : ℝ) := Nat.cast_nonneg m_pow
    have hm_bound : (m_pow : ℝ) * (7 / 10 : ℝ) ≤ ((m_pow : ℝ) * (7 / 10 : ℝ) / (5 / 3 : ℝ)) * L_N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; nlinarith [hm_nn, hL_gt]
    calc Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖)
        ≤ Real.log ((2 : ℝ) ^ m_pow * ((N : ℝ) * (|t| + 3) * L_N)) := Real.log_le_log h2M_pos hratio_le
      _ = m_pow * Real.log 2 + L_N + Real.log L_N := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul harg_pos.ne' hL_pos.ne', Real.log_pow]
            dsimp only [L_N]; ring
      _ ≤ m_pow * (7 / 10) + L_N + L_N / 2 := by
            have h2 := mul_le_mul_of_nonneg_left log_two_lt_seven_tenths.le hm_nn
            linarith [two_mul_log_le_self hL_pos]
      _ ≤ (m_pow * (7 / 10 : ℝ) / (5 / 3 : ℝ) + 3 / 2) * L_N := by linarith
      _ ≤ (c_bc / 5) * L_N := by nlinarith
  have h4R : (4 / R) * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤ c_bc * L_N := by dsimp only [R]; linarith only [hlog_le]
  linarith only [hbc, h4R]

theorem log_gt_29_div_25' {t : ℝ} (ht : 199 / 1000 ≤ |t|) : (29 / 25 : ℝ) < Real.log (|t| + 3) := by
  have hexp_half : Real.exp (29 / 50 : ℝ) < 1787 / 1000 := by
    have hle := (abs_sub_le_iff.mp (Real.exp_bound (x := (29 / 50 : ℝ)) (by norm_num) (n := 5) (by norm_num))).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hle
    norm_num at hle; linarith
  have hexp_lt : Real.exp (29 / 25 : ℝ) < 3199 / 1000 := by
    rw [show (29 / 25 : ℝ) = 29 / 50 + 29 / 50 by ring, Real.exp_add]
    have hpos : 0 < Real.exp (29 / 50 : ℝ) := Real.exp_pos _; nlinarith
  rw [← Real.exp_lt_exp]
  exact hexp_lt.trans_le (by rw [Real.exp_log (by linarith)]; linarith)

theorem zeta1_box_M_bound_R910' (σ y M_bd : ℝ) (hσ1 : 1 < σ) (hσ_le : σ ≤ 1 + 1 / 600)
    (hM_ineq : 1 + (9 / 10 + 1 / 600 + |y|) * (1 + 10 * (1902 / 1000 + |y|)) ≤ M_bd)
    {z : ℂ} (hz : ‖z - ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤ 9 / 10) :
    1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ M_bd := by
  have hzre_le : |z.re - σ| ≤ 9 / 10 := by
    have h1 : |z.re - σ| ≤ ‖z - ((σ : ℂ) + Complex.I * (y : ℂ))‖ := by
      simpa [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im] using Complex.abs_re_le_norm (z - ((σ : ℂ) + Complex.I * (y : ℂ)))
    exact h1.trans hz
  have hzre : (1 / 10 : ℝ) ≤ z.re := by linarith [(abs_le.mp hzre_le).1]
  have hs₀_m1 : ‖((σ : ℂ) + Complex.I * (y : ℂ)) - 1‖ ≤ 1 / 600 + |y| := by
    rw [show ((σ : ℂ) + Complex.I * (y : ℂ)) - 1 = (((σ - 1 : ℝ) : ℂ) + Complex.I * (y : ℂ)) by push_cast; ring]
    calc ‖((σ - 1 : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
      _ = (σ - 1) + |y| := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 / 600 + |y| := by linarith
  have hz_m1 : ‖z - 1‖ ≤ 9 / 10 + 1 / 600 + |y| := by
    calc ‖z - 1‖ = ‖(z - ((σ : ℂ) + Complex.I * (y : ℂ))) + (((σ : ℂ) + Complex.I * (y : ℂ)) - 1)‖ := by ring_nf
      _ ≤ ‖z - ((σ : ℂ) + Complex.I * (y : ℂ))‖ + ‖((σ : ℂ) + Complex.I * (y : ℂ)) - 1‖ := norm_add_le _ _
      _ ≤ 9 / 10 + (1 / 600 + |y|) := by gcongr
      _ = 9 / 10 + 1 / 600 + |y| := by ring
  have hz_norm : ‖z‖ ≤ 1902 / 1000 + |y| := by
    calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ (9 / 10 + 1 / 600 + |y|) + 1 := by simp only [norm_one]; linarith
      _ ≤ 1902 / 1000 + |y| := by linarith
  have hdiv : ‖z‖ / z.re ≤ 10 * (1902 / 1000 + |y|) := by rw [div_le_iff₀ (by linarith)]; nlinarith [hz_norm, hzre, abs_nonneg y]
  have hprod : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ (9 / 10 + 1 / 600 + |y|) * (1 + 10 * (1902 / 1000 + |y|)) := by gcongr
  linarith only [hprod, hM_ineq]

/-- **Regime A (`|t| ≥ 1`, `1 / 1700`):** `K=4` unconditional zero-free strip for `riemannZeta` on `|t| ≥ 1`. -/
theorem riemannZeta_stechkin_k4_zero_free_ge_one_1700 {s : ℂ} (ht : 1 ≤ |s.im|)
    (hs : 1 - 1 / (1700 * Real.log (|s.im| + 3)) ≤ s.re) : riemannZeta s ≠ 0 := by
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  · intro hz0; set β : ℝ := s.re; set t : ℝ := s.im; set L_z : ℝ := Real.log (|t| + 3)
    have hL_gt : 4 / 3 < L_z := lt_of_lt_of_le four_thirds_lt_log_four (Real.log_le_log (by norm_num) (by linarith))
    have hL_pos : 0 < L_z := by linarith
    set δ : ℝ := 1 / (460 * L_z); have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 500 := by dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    set σ : ℝ := 1 + δ
    have hσ1 : 1 < σ := by linarith
    have hσ_le : σ ≤ 1 + 1 / 500 := by linarith
    have hk4 := stechkin_invSqrt5_k4_pairing.1 hσ1 t
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, k4Coeff,
      Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at hk4
    have hterm0 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
    have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
    have hinv_eq : 1 / (σ - 1) = 460 * L_z := by rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
    have hterm0_bd : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 463 * L_z := by
      have h4_le : (4 : ℝ) ≤ 3 * L_z := by linarith
      linarith only [hterm0, hinv_eq, h4_le]
    have hinv_le : 1 / (σ - 1) ≤ 500 * Real.log (1 * (|t| + 3)) := by rw [one_mul, hinv_eq]; linarith
    have hL1_gt : (4 / 3 : ℝ) < Real.log (1 * (|t| + 3)) := by rw [one_mul]; exact hL_gt
    have hm15 : 40 * (501 / 500 : ℝ) * 500 ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
    have hc375 : 5 * (((15 : ℕ) : ℝ) * (7 / 10 : ℝ) / (4 / 3 : ℝ) + 3 / 2) ≤ (375 / 8 : ℝ) := by norm_num
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (2 / 5) := by
      rw [hρ_eq]; exact mem_closedBall_strip (not_le.mp hs1) hs (by rw [hσ_m1]; exact hδ_pos)
        (by
          rw [hσ_m1]
          have h17 : 1 / (1700 * L_z) < 1 / 1700 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith)
    have h1_term := zeta_re_neg_logDeriv_R45 (B_arg := 1) (D_max := 500) (L_lb := 4 / 3) (c_bc := 375 / 8)
      (y := t) hσ1 hσ_le ht (by linarith) le_rfl (by norm_num) (by norm_num) hL1_gt hinv_le 15 hm15 hc375 {s}
      (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
    rw [one_mul, Finset.sum_singleton, show (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) from
      by rw [hρ_eq]; exact re_inv_sub_same_im] at h1_term
    have h_empty : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → (-deriv riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
        riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re ≤ (375 / 8 : ℝ) * L_z := fun k hk hk4_le => by
      have harg : (σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((k : ℝ) * t : ℝ) : ℂ) := by
        push_cast; ring
      have hy1 : 1 ≤ |(k : ℝ) * t| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [ht]
      have hy_le : |(k : ℝ) * t| ≤ 4 * |t| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hk4r : (k : ℝ) ≤ 4 := by exact_mod_cast hk4_le
        nlinarith [abs_nonneg t]
      have ht_k := zeta_re_neg_logDeriv_R45 (B_arg := 1) (D_max := 500) (L_lb := 4 / 3) (c_bc := 375 / 8)
        (y := (k : ℝ) * t) hσ1 hσ_le hy1 hy_le le_rfl (by norm_num) (by norm_num) hL1_gt hinv_le 15 hm15 hc375
        ∅ (fun _ h => by simp at h)
      simp only [one_mul, Finset.sum_empty, sub_zero, ← harg] at ht_k; exact ht_k
    have ht2 := h_empty 2 (by norm_num) (by norm_num)
    have ht3 := h_empty 3 (by norm_num) (by norm_num)
    have ht4 := h_empty 4 (by norm_num) (by norm_num)
    have h2160 : (460 : ℝ) * 1700 / 2160 = 460 * 1700 / (460 + 1700) := by norm_num
    have h_zero_lb : (460 * 1700 / 2160 : ℝ) * L_z ≤ 1 / (σ - β) := by
      rw [h2160, show σ - β = 1 / (460 * L_z) + (1 - β) by dsimp only [σ, δ]; ring]
      exact inv_delta_add_one_sub_ge (D := 460) (R_s := 1700) (L := L_z) (β := β) (by norm_num) (by norm_num) hL_pos
        (not_le.mp hs1) hs
    let C_num : ℝ := 47 * 463 + 80 * ((375 / 8 : ℝ) - 460 * 1700 / 2160) + (49 + 20 + 4) * (375 / 8 : ℝ)
    have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
    have hsum_le : 0 ≤ C_num * L_z := by dsimp only [C_num]; linarith only [hk4, hterm0_bd, h1_term, ht2, ht3, ht4, h_zero_lb]
    nlinarith only [hC_neg, hL_pos, hsum_le]

end

#print axioms k4Coeff
#print axioms k4_sos_cosine_identity
#print axioms k4_re_unit_nonneg
#print axioms trigPoly_zeta_logDeriv_nonneg
#print axioms trigPoly_dirichlet_logDeriv_nonneg
#print axioms stechkin_invSqrt5_k4_pairing
#print axioms inv_delta_add_one_sub_ge
#print axioms mem_closedBall_strip
#print axioms zeta_re_neg_logDeriv_R45
#print axioms zeta1_re_neg_logDeriv_box_R910'
#print axioms dirichletL_re_neg_logDeriv_R45
#print axioms log_gt_29_div_25'
#print axioms zeta1_box_M_bound_R910'
#print axioms riemannZeta_stechkin_k4_zero_free_ge_one_1700

end ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripPrelims
