module

public import RiemannHypothesis.Research.AbelSummationGrowthEngine
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Meromorphic.FactorizedRational

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine

@[expose] public section

/-!
# Landau / Borel–Carathéodory Zero-Peeling & 3-4-1 Log-Derivative Positivity Engine

Companion to `AbelSummationGrowthEngine`:
1. All-(σ > 1, t) 3-4-1 Euler-product log-derivative positivity for `riemannZeta` and
   `DirichletCharacter.LFunction χ`, real-character `1 + χ` positivity, and trivial-character
   prime-factor log-derivative shifts.
2. Generalized Landau / Borel–Carathéodory zero-peeling inequality
   `borel_caratheodory_re_neg_logDeriv_le` via `MeromorphicOn.extract_zeros_poles`,
   `Complex.norm_le_of_forall_mem_frontier_norm_le`, `DifferentiableOn.isExactOn_ball`,
   and `Complex.borelCaratheodory_zero`.
-/

-- ============================================================================
-- SECTION 1: 3-4-1 LOG-DERIVATIVE POSITIVITY & TRIVIAL CHARACTER SHIFT
-- ============================================================================

private lemma norm_natCast_cpow_imag_eq_one {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  simp [Complex.neg_re, Complex.mul_re]

theorem zeta_three_four_one_logDeriv_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        4 * (-deriv riemannZeta (σ + Complex.I * (t : ℂ)) /
            riemannZeta (σ + Complex.I * (t : ℂ))).re +
        (-deriv riemannZeta (σ + 2 * Complex.I * (t : ℂ)) /
            riemannZeta (σ + 2 * Complex.I * (t : ℂ))).re := by
  have h0_re : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h1_re : 1 < (σ + Complex.I * (t : ℂ)).re := by simp [hσ]
  have h2_re : 1 < (σ + 2 * Complex.I * (t : ℂ)).re := by simp [hσ]
  have hs0 := (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt h0_re).hasSum).summable.mul_left 3
  have hs1 := (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt h1_re).hasSum).summable.mul_left 4
  have hs2 := (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt h2_re).hasSum).summable
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h0_re,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1_re,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2_re]
  unfold LSeries
  rw [← (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt h0_re).hasSum).tsum_eq,
    ← (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt h1_re).hasSum).tsum_eq,
    ← (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt h2_re).hasSum).tsum_eq]
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h_split : ∀ y : ℝ, (LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + Complex.I * (y : ℂ)) n).re =
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
          ((n : ℂ) ^ (-(Complex.I * (y : ℂ)))).re := fun y => by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
        Complex.cpow_add _ _ hnC, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← mul_assoc,
        show (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    have ht0 : (LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n).re =
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := by
      simpa using h_split 0
    have ht1 := h_split t
    have ht2 : (LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) n).re =
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
          (((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2).re := by
      have harg : (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((2 * t : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, h_split (2 * t)]
      congr 2
      rw [← Complex.cpow_nat_mul]
      congr 1; push_cast; ring
    rw [ht0, ht1, ht2]
    have hcomb := three_four_one_re_unit_nonneg (norm_natCast_cpow_imag_eq_one hn1 t)
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    nlinarith

theorem dirichlet_three_four_one_logDeriv_nonneg {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re +
        4 * (-deriv (DirichletCharacter.LFunction χ) (σ + Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction χ (σ + Complex.I * (t : ℂ))).re +
        (-deriv (DirichletCharacter.LFunction (χ ^ 2)) (σ + 2 * Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction (χ ^ 2) (σ + 2 * Complex.I * (t : ℂ))).re := by
  have h0_re : 1 < (σ : ℂ).re := by simpa using hσ
  have h1_re : 1 < (σ + Complex.I * (t : ℂ)).re := by simp [hσ]
  have h2_re : 1 < (σ + 2 * Complex.I * (t : ℂ)).re := by simp [hσ]
  rw [DirichletCharacter.LFunction_eq_LSeries 1 h0_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries 1 h0_re,
    DirichletCharacter.LFunction_eq_LSeries χ h1_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ h1_re,
    DirichletCharacter.LFunction_eq_LSeries (χ ^ 2) h2_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (χ ^ 2) h2_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq 1 h0_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ h1_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq (χ ^ 2) h2_re]
  unfold LSeries
  have H0 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ N) h0_re).hasSum
  have H1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h1_re).hasSum
  have H2 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) h2_re).hasSum
  have hs0 := (Complex.hasSum_re H0).summable.mul_left 3
  have hs1 := (Complex.hasSum_re H1).summable.mul_left 4
  have hs2 := (Complex.hasSum_re H2).summable
  rw [← (Complex.hasSum_re H0).tsum_eq, ← (Complex.hasSum_re H1).tsum_eq,
    ← (Complex.hasSum_re H2).tsum_eq, ← tsum_mul_left, ← tsum_mul_left,
    ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    by_cases hu : IsUnit (n : ZMod N)
    · have h_triv : (1 : DirichletCharacter ℂ N) (n : ZMod N) = 1 := MulChar.one_apply hu
      have h_norm : ‖χ (n : ZMod N)‖ = 1 := by
        rw [← hu.unit_spec, DirichletCharacter.unit_norm_eq_one]
      have h_z_unit : ‖χ (n : ZMod N) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
        rw [norm_mul, h_norm, norm_natCast_cpow_imag_eq_one hn1 t, mul_one]
      have ht0 : (LSeries.term ((fun k : ℕ => (1 : DirichletCharacter ℂ N) k) *
          (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)))
          (σ : ℂ) n).re = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := by
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, h_triv, one_mul, div_eq_mul_inv,
          ← Complex.cpow_neg, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          show (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      have ht1 : (LSeries.term ((fun k : ℕ => χ k) *
          (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) (σ + Complex.I * (t : ℂ)) n).re =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
            (χ (n : ZMod N) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
          Complex.cpow_add _ _ hnC, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hrew : χ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (χ (n : ZMod N) * ((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul]
      have ht2 : (LSeries.term ((fun k : ℕ => (χ ^ 2) k) *
          (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)))
          (σ + 2 * Complex.I * (t : ℂ)) n).re =
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
            ((χ (n : ZMod N) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2).re := by
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, pow_two, MulChar.mul_apply, ← pow_two,
          div_eq_mul_inv, ← Complex.cpow_neg, neg_add, Complex.cpow_add _ _ hnC,
          show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hpow_n : ((n : ℝ) : ℂ) ^ (-(2 * Complex.I * (t : ℂ))) =
            (((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
          rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
        rw [hpow_n]
        have hrew : χ (n : ZMod N) ^ 2 * (ArithmeticFunction.vonMangoldt n : ℂ) *
            ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
              ((χ (n : ZMod N) * ((n : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2) := by
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul]
      rw [ht0, ht1, ht2]
      have hcomb := three_four_one_re_unit_nonneg h_z_unit
      have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      nlinarith
    · simp [LSeries.term_of_ne_zero hn, (1 : DirichletCharacter ℂ N).map_nonunit hu,
        χ.map_nonunit hu, (χ ^ 2).map_nonunit hu]

theorem dirichlet_real_one_add_logDeriv_nonneg {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
            DirichletCharacter.LFunction χ (σ : ℂ)).re := by
  have h0_re : 1 < (σ : ℂ).re := by simpa using hσ
  rw [DirichletCharacter.LFunction_eq_LSeries 1 h0_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries 1 h0_re,
    DirichletCharacter.LFunction_eq_LSeries χ h0_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ h0_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq 1 h0_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ h0_re]
  unfold LSeries
  have H0 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ N) h0_re).hasSum
  have H1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h0_re).hasSum
  rw [← (Complex.hasSum_re H0).tsum_eq, ← (Complex.hasSum_re H1).tsum_eq,
    ← (Complex.hasSum_re H0).summable.tsum_add (Complex.hasSum_re H1).summable]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply, Pi.mul_apply,
      div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg,
      show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.add_re]
    have hrew : (1 : DirichletCharacter ℂ N) (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          (((n : ℝ) ^ (-σ) : ℝ) : ℂ) +
        χ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ N) (n : ZMod N) + χ (n : ZMod N)) := by
      push_cast; ring
    rw [hrew, Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (real_char_one_add_re_nonneg hχ2 n)

theorem trivChar_neg_logDeriv_re_le_zeta {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 1 < σ) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have h0_re : 1 < (σ : ℂ).re := by simpa using hσ
  rw [DirichletCharacter.LFunction_eq_LSeries 1 h0_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries 1 h0_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq 1 h0_re,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h0_re]
  unfold LSeries
  have H1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ N) h0_re).hasSum
  have H2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt h0_re).hasSum
  rw [← (Complex.hasSum_re H1).tsum_eq, ← (Complex.hasSum_re H2).tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) (Complex.hasSum_re H1).summable
    (Complex.hasSum_re H2).summable
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv,
      div_eq_mul_inv, ← Complex.cpow_neg, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    by_cases hu : IsUnit (n : ZMod N)
    · rw [MulChar.one_apply hu, one_mul]
    · rw [(1 : DirichletCharacter ℂ N).map_nonunit hu, zero_mul, zero_mul, Complex.zero_re,
        show (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
      exact hnn

theorem trivChar_neg_logDeriv_sub_zeta_norm_le {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    ‖(-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s) -
      (-deriv riemannZeta s / riemannZeta s)‖ ≤ Real.log (N : ℝ) := by
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; exact lt_irrefl 1 hs
  have h_eq : ∀ z : ℂ, z ≠ 1 →
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z =
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z := fun z hz => by
    simpa [DirichletCharacter.LFunctionTrivChar] using
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hz
  have hP_ne : ∀ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s)) ≠ 0 := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    intro h0
    have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h0
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hprod_ne : (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hP_ne
  have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hdiff_P : ∀ p ∈ N.primeFactors,
      HasDerivAt (fun z : ℂ => 1 - (p : ℂ) ^ (-z))
        ((Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) s := fun p hp => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have h1 : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) s := (hasDerivAt_id s).neg
    have hcp := h1.const_cpow (Or.inl hpC)
    refine ((hasDerivAt_const s (1 : ℂ)).sub hcp).congr_deriv ?_
    rw [show Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) from
      (Complex.ofReal_log hp_pos.le).symm]
    ring
  have hdiff_prod : HasDerivAt (fun z : ℂ => ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-z)))
      ((∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) *
        ∑ p ∈ N.primeFactors, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s) /
          (1 - (p : ℂ) ^ (-s))) s := by
    have hfin := HasDerivAt.fun_finsetProd (u := N.primeFactors)
      (f := fun p z => 1 - (p : ℂ) ^ (-z)) (fun p hp => hdiff_P p hp)
    convert hfin using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 := hP_ne p hp
    rw [← Finset.prod_erase_mul _ _ hp]
    simp only [smul_eq_mul]
    field_simp [hp0]
  have hdiff_zeta := (differentiableAt_riemannZeta hs_ne1).hasDerivAt
  have hdiff_rhs : HasDerivAt (fun z : ℂ => (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z)
      (((∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) *
          ∑ p ∈ N.primeFactors, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))) *
          riemannZeta s +
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * deriv riemannZeta s) s :=
    hdiff_prod.mul hdiff_zeta
  have hderiv_L : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s =
      deriv (fun z => (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [compl_singleton_mem_nhds hs_ne1] with z hz
    exact h_eq z hz
  rw [h_eq s hs_ne1, hderiv_L, hdiff_rhs.deriv]
  have hsub : (-((∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) *
          (∑ p ∈ N.primeFactors, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s) /
            (1 - (p : ℂ) ^ (-s))) * riemannZeta s +
          (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * deriv riemannZeta s) /
        ((∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s)) -
      (-deriv riemannZeta s / riemannZeta s) =
      -(∑ p ∈ N.primeFactors, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s) /
        (1 - (p : ℂ) ^ (-s))) := by
    field_simp [hprod_ne, hz_ne]; ring
  rw [hsub, norm_neg]
  have hterm : ∀ p ∈ N.primeFactors,
      ‖(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))‖ ≤ Real.log (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hpow_norm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        Complex.neg_re]
    have hpow_le : (p : ℝ) ^ (-s.re) ≤ (p : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hden_ge : 1 - (p : ℝ)⁻¹ ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
      rw [norm_one, hpow_norm] at htri
      linarith
    have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn, hpow_norm]
    calc Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / ‖1 - (p : ℂ) ^ (-s)‖
        ≤ Real.log (p : ℝ) * (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) := by gcongr
      _ = Real.log (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp_pos.ne']
      _ ≤ Real.log (p : ℝ) := div_le_self hlog_nn (by linarith)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  have hprod_le_N : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    have hle : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd (NeZero.pos N) (Nat.prod_primeFactors_dvd N)
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr hle)
  have hprod_pos : 0 < ∏ p ∈ N.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hsum_log : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) :=
    (Real.log_prod fun p hp => (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)).symm
  rw [hsum_log]
  exact Real.log_le_log hprod_pos hprod_le_N

-- ============================================================================
-- SECTION 2: GENERALIZED LANDAU / BOREL–CARATHÉODORY ZERO-PEELING THEOREM
-- ============================================================================

private lemma finset_prod_one_sub_div_hasDerivAt_zero (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ u ∈ S, u ≠ 0) :
    HasDerivAt (fun z : ℂ => ∏ u ∈ S, (1 - z / u) ^ (m u))
      (-∑ u ∈ S, (m u : ℂ) * (1 / u)) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | insert u S hu ih =>
    have hu0 : u ≠ 0 := hS u (Finset.mem_insert_self u S)
    have hS' : ∀ v ∈ S, v ≠ 0 := fun v hv => hS v (Finset.mem_insert_of_mem hv)
    have ih' := ih hS'
    have hfac : HasDerivAt (fun z : ℂ => (1 - z / u) ^ (m u))
        (-(m u : ℂ) * (1 / u)) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => 1 - z / u) (-(1 / u)) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).div_const u)).congr_deriv
          (by ring)
      rcases hm_eq : m u with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, neg_zero]
        exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
      · have hpow := hlin.pow (m u)
        rw [hm_eq] at hpow
        refine hpow.congr_deriv ?_
        simp; ring
    have hprod_0 : (∏ v ∈ S, (1 - (0 : ℂ) / v) ^ (m v)) = 1 := by simp
    have hfac_0 : (1 - (0 : ℂ) / u) ^ (m u) = 1 := by simp
    have hmul := hfac.mul ih'
    rw [hprod_0, hfac_0, mul_one, one_mul] at hmul
    convert hmul using 2 with z
    · exact Finset.prod_insert hu
    · rw [Finset.sum_insert hu]; ring

theorem borel_caratheodory_re_neg_logDeriv_le {f : ℂ → ℂ} {s₀ : ℂ} {R R₁ M : ℝ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hf : AnalyticOnNhd ℂ f (Metric.ball s₀ R₁))
    (hf0 : f s₀ ≠ 0) (hM : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M)
    (h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), f z = 0 → z.re ≤ s₀.re)
    (Z_keep : Finset ℂ) (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0) :
    (-deriv f s₀ / f s₀).re ≤
      (4 / R) * Real.log (2 * M / ‖f s₀‖) -
        ∑ ρ ∈ Z_keep, ((analyticOrderAt f ρ).toNat : ℝ) * (1 / (s₀ - ρ)).re := by
  set r : ℝ := R / 2
  have hr : 0 < r := by positivity
  set R' : ℝ := (R + R₁) / 2
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'R₁ : R' < R₁ := by dsimp only [R']; linarith
  have hR' : 0 < R' := by dsimp only [R']; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have hrR' : r < R' := hrR.trans hRR'
  have hrR₁ : r < R₁ := hrR'.trans hR'R₁
  set g : ℂ → ℂ := fun z => f (s₀ + z)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R₁) := fun z hz => by
    have hz' : s₀ + z ∈ Metric.ball s₀ R₁ := by
      simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hz
    exact (hf (s₀ + z) hz').comp (analyticAt_const.add analyticAt_id)
  have hg0 : g 0 ≠ 0 := by simpa [g] using hf0
  have hcb_R'_sub : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball (0 : ℂ) R₁ :=
    Metric.closedBall_subset_ball hR'R₁
  have hg_an_R' : AnalyticOnNhd ℂ g (Metric.ball 0 R') :=
    hg_an.mono (Metric.ball_subset_ball hR'R₁.le)
  have hg_mer_cb : MeromorphicOn g (Metric.closedBall 0 R') :=
    (hg_an.mono hcb_R'_sub).meromorphicOn
  set D := MeromorphicOn.divisor g (Metric.ball 0 R')
  have hD_fin : D.support.Finite := hg_mer_cb.divisor_ball_support_finite
  have hD_nn : ∀ u : ℂ, 0 ≤ D u := fun u =>
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_an_R' u
  have hord_ne_top : ∀ u : (Metric.ball (0 : ℂ) R'), meromorphicOrderAt g u ≠ ⊤ := fun ⟨u, hu⟩ => by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R' := Metric.mem_ball_self hR'
    have hord0 : analyticOrderAt g 0 ≠ ⊤ := by
      rw [(hg_an_R' 0 h0_mem).analyticOrderAt_eq_zero.mpr hg0]
      exact WithTop.coe_ne_top
    have hne := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hg_an_R'
      (convex_ball 0 R').isPreconnected h0_mem hu hord0
    rw [(hg_an_R' u hu).meromorphicOrderAt_eq]
    simpa using hne
  obtain ⟨h_nz, h_nz_an, h_nz_ne, h_codis⟩ :=
    hg_an_R'.meromorphicOn.extract_zeros_poles hord_ne_top hD_fin
  set S_fin : Finset ℂ := hD_fin.toFinset
  have h_finprod_eq : ∀ z : ℂ, (∏ᶠ u, (fun w => w - u) ^ D u) z =
      ∏ u ∈ S_fin, (z - u) ^ (D u).toNat := fun z => by
    have hsupp : (fun u => (fun w => w - u) ^ D u).mulSupport ⊆ S_fin := by
      rw [Function.FactorizedRational.mulSupport]
      intro u hu
      exact hD_fin.mem_toFinset.mpr hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_apply]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [Pi.pow_apply]
    exact (congrArg ((z - u) ^ ·) (Int.toNat_of_nonneg (hD_nn u)).symm).trans (zpow_natCast _ _)
  have h_eq_ball : ∀ z ∈ Metric.ball (0 : ℂ) R',
      g z = (∏ u ∈ S_fin, (z - u) ^ (D u).toNat) * h_nz z := by
    intro z hz
    have h_rhs_cont : ContinuousOn (fun w => (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w)
        (Metric.ball 0 R') :=
      ((continuous_finsetProd _ fun _ _ => (continuous_id.sub continuous_const).pow _).continuousOn).mul
        h_nz_an.continuousOn
    have h_lhs_cont : ContinuousOn g (Metric.ball 0 R') := hg_an_R'.continuousOn
    have hev_all : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball (0 : ℂ) R' →
        g w = (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w := by
      have h1 := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp h_codis z hz
      filter_upwards [h1] with w hw hw_mem
      have hww : g w = (∏ᶠ u, (fun x => x - u) ^ D u) w * h_nz w := hw hw_mem
      rwa [h_finprod_eq w] at hww
    have hev : ∀ᶠ w in 𝓝[≠] z, g w = (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w := by
      filter_upwards [hev_all, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hw hw_mem
      exact hw hw_mem
    have htL : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
      ((h_lhs_cont z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left
        nhdsWithin_le_nhds
    have htR : Tendsto (fun w => (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w)
        (𝓝[≠] z) (𝓝 ((∏ u ∈ S_fin, (z - u) ^ (D u).toNat) * h_nz z)) :=
      ((h_rhs_cont z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique_of_eventuallyEq htL htR hev
  set Z₁ : Finset ℂ := S_fin.filter (fun u => ‖u‖ ≤ r)
  set Z₂ : Finset ℂ := S_fin.filter (fun u => r < ‖u‖)
  have hD_zero_at_0 : D 0 = 0 := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' (Metric.mem_ball_self hR'),
      (hg_an_R' 0 (Metric.mem_ball_self hR')).analyticOrderAt_eq_zero.mpr hg0]
    simp
  have hZ₁_ne0 : ∀ u ∈ Z₁, u ≠ 0 := fun u hu h0 => by
    subst h0
    have hmem : (0 : ℂ) ∈ S_fin := (Finset.mem_filter.mp hu).1
    exact (hD_fin.mem_toFinset.mp hmem) hD_zero_at_0
  set P : ℂ → ℂ := fun z => ∏ u ∈ Z₁, (1 - z / u) ^ (D u).toNat
  set C_sc : ℂ := ∏ u ∈ Z₁, (-u) ^ (D u).toNat
  set Q : ℂ → ℂ := fun z => ∏ u ∈ Z₂, (z - u) ^ (D u).toNat
  set h : ℂ → ℂ := fun z => C_sc * Q z * h_nz z
  have hC_ne0 : C_sc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu =>
    pow_ne_zero _ (neg_ne_zero.mpr (hZ₁_ne0 u hu))
  have hS_split : ∀ z : ℂ, ∏ u ∈ S_fin, (z - u) ^ (D u).toNat = P z * (C_sc * Q z) := fun z => by
    have hdisj : Disjoint Z₁ Z₂ := Finset.disjoint_filter.mpr fun u _ h1 h2 => not_lt.mpr h1 h2
    have hunion : Z₁ ∪ Z₂ = S_fin := by
      ext u; simp only [Z₁, Z₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hu; rcases le_or_gt ‖u‖ r with h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩]
    rw [← hunion, Finset.prod_union hdisj]
    have hZ₁_eq : ∏ u ∈ Z₁, (z - u) ^ (D u).toNat = P z * C_sc := by
      dsimp only [P, C_sc]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hu0 := hZ₁_ne0 u hu
      rw [← mul_pow]
      congr 1
      field_simp [hu0]; ring
    rw [hZ₁_eq]; ring
  have hg_fac : ∀ z ∈ Metric.ball (0 : ℂ) R', g z = P z * h z := fun z hz => by
    rw [h_eq_ball z hz, hS_split z]; dsimp only [h]; ring
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 R') :=
    ((analyticOnNhd_const.mul (DifferentiableOn.analyticOnNhd (fun z _ =>
      (Differentiable.differentiableAt (by fun_prop)).differentiableWithinAt) Metric.isOpen_ball)).mul
      h_nz_an)
  have hh0 : h 0 = f s₀ := by
    have hP0 : P 0 = 1 := by simp [P]
    have hg0_eq := hg_fac 0 (Metric.mem_ball_self hR')
    rw [hP0, one_mul] at hg0_eq
    simpa [g] using hg0_eq.symm
  have hh_nz_r : ∀ z ∈ Metric.ball (0 : ℂ) r, h z ≠ 0 := fun z hz => by
    have hzR' : z ∈ Metric.ball (0 : ℂ) R' := Metric.ball_subset_ball (by linarith) hz
    have hQ_ne0 : Q z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
      have hur : r < ‖u‖ := (Finset.mem_filter.mp hu).2
      have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact pow_ne_zero _ (sub_ne_zero.mpr fun hzu => by rw [hzu] at hzr; linarith)
    exact mul_ne_zero (mul_ne_zero hC_ne0 hQ_ne0) (h_nz_ne ⟨z, hzR'⟩)
  have hh_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h z‖ ≤ M := by
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖h z‖ ≤ M := by
      intro z hz
      rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right] at hz
      have hzR' : z ∈ Metric.ball (0 : ℂ) R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
      have hg_le : ‖g z‖ ≤ M := hM (s₀ + z) (by simp [Metric.mem_closedBall, dist_eq_norm, hz])
      have hP_ge1 : 1 ≤ ‖P z‖ := by
        dsimp only [P]
        rw [norm_prod]
        refine Finset.prod_induction (fun u => ‖(1 - z / u) ^ (D u).toNat‖)
          (fun x => 1 ≤ x) (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
          fun u hu => ?_
        have hu_le : ‖u‖ ≤ r := (Finset.mem_filter.mp hu).2
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hZ₁_ne0 u hu)
        have h1z : 1 ≤ ‖1 - z / u‖ := by
          have htri := norm_sub_norm_le (z / u) 1
          rw [norm_sub_rev, norm_one, norm_div, hz] at htri
          have hR_ge : 2 ≤ R / ‖u‖ := by
            rw [le_div_iff₀ hu_pos]; dsimp only [r] at hu_le; linarith
          linarith
        rw [norm_pow]
        exact one_le_pow₀ h1z
      have hP_ne0 : ‖P z‖ ≠ 0 := by linarith
      have hg_fac_z := hg_fac z hzR'
      rw [hg_fac_z, norm_mul] at hg_le
      nlinarith [norm_nonneg (h z)]
    have h_diff_cb : DifferentiableOn ℂ h (Metric.closedBall 0 R) :=
      (hh_an.mono (Metric.closedBall_subset_ball hRR')).differentiableOn
    have hdcl' : DiffContOnCl ℂ h (Metric.ball 0 R) :=
      ⟨h_diff_cb.mono Metric.ball_subset_closedBall,
       by rw [closure_ball 0 hR.ne']; exact h_diff_cb.continuousOn⟩
    exact fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hdcl' hfront (by rwa [closure_ball 0 hR.ne'])
  have hlog_diff : DifferentiableOn ℂ (fun z => deriv h z / h z) (Metric.ball 0 r) := by
    have hh_diff_r : DifferentiableOn ℂ h (Metric.ball 0 r) :=
      (hh_an.mono (Metric.ball_subset_ball hrR'.le)).differentiableOn
    exact (hh_diff_r.deriv Metric.isOpen_ball).div hh_diff_r hh_nz_r
  obtain ⟨L, hL0, hL_deriv⟩ := hlog_diff.isExactOn_ball.with_val_at 0 0
  have hL_exp : ∀ z ∈ Metric.ball (0 : ℂ) r, h z = h 0 * Complex.exp (L z) := by
    have hquot_diff : DifferentiableOn ℂ (fun z => h z * Complex.exp (-L z)) (Metric.ball 0 r) :=
      fun z hz =>
        ((hh_an z (Metric.ball_subset_ball hrR'.le hz)).differentiableAt.mul
          (hL_deriv z hz).differentiableAt.neg.cexp).differentiableWithinAt
    have hderiv_0 : ∀ z ∈ Metric.ball (0 : ℂ) r,
        deriv (fun w => h w * Complex.exp (-L w)) z = 0 := fun z hz => by
      have hh_at := (hh_an z (Metric.ball_subset_ball hrR'.le hz)).differentiableAt.hasDerivAt
      have hL_at := (hL_deriv z hz).neg.cexp
      have hnz := hh_nz_r z hz
      exact (hh_at.mul hL_at).deriv.trans (by field_simp [hnz]; ring)
    have hconst : ∀ z ∈ Metric.ball (0 : ℂ) r,
        h z * Complex.exp (-L z) = h 0 * Complex.exp (-L 0) :=
      fun z hz => (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
        hquot_diff hderiv_0 hz (Metric.mem_ball_self hr))
    intro z hz
    have h1 := hconst z hz
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at h1
    calc h z = h z * Complex.exp (-L z) * Complex.exp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h 0 * Complex.exp (L z) := by rw [h1]
  set M_bc : ℝ := Real.log (2 * M / ‖f s₀‖)
  have hM_ratio_ge2 : 2 ≤ 2 * M / ‖f s₀‖ := by
    have hf0_le_M : ‖f s₀‖ ≤ M := hM s₀ (Metric.mem_closedBall_self hR.le)
    rw [le_div_iff₀ (norm_pos_iff.mpr hf0)]
    linarith
  have hM_bc_pos : 0 < M_bc :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hM_ratio_ge2)
  have hL_maps : Set.MapsTo L (Metric.ball 0 r) {z | z.re ≤ M_bc} := by
    intro z hz
    simp only [Set.mem_ofPred_eq]
    have hnorm := hL_exp z hz
    have hle : ‖h z‖ ≤ M := hh_bound z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
    rw [hnorm, norm_mul, Complex.norm_exp, hh0] at hle
    have hM_nn : 0 ≤ M := (norm_nonneg (f s₀)).trans (hM s₀ (Metric.mem_closedBall_self hR.le))
    have hexp_le : Real.exp (L z).re ≤ 2 * M / ‖f s₀‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hf0)]
      calc Real.exp (L z).re * ‖f s₀‖ = ‖f s₀‖ * Real.exp (L z).re := mul_comm _ _
        _ ≤ M := hle
        _ ≤ 2 * M := by linarith
    exact (Real.exp_le_exp.mp (hexp_le.trans_eq (Real.exp_log (by linarith : 0 < 2 * M / ‖f s₀‖)).symm))
  have hL_diff_r : DifferentiableOn ℂ L (Metric.ball 0 r) := fun z hz =>
    (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hBC_ball : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖L z‖ ≤ 2 * M_bc * ‖z‖ / (r - ‖z‖) :=
    fun z hz => Complex.borelCaratheodory_zero hM_bc_pos hL_diff_r hL_maps hr hz hL0
  have hh_logDeriv_bound : ‖deriv h 0 / h 0‖ ≤ (4 / R) * M_bc := by
    have hderiv0 := hL_deriv 0 (Metric.mem_ball_self hr)
    have hslope : Tendsto (fun t : ℝ => ‖L (t : ℂ) / (t : ℂ)‖) (𝓝[>] 0) (𝓝 ‖deriv h 0 / h 0‖) := by
      have htC : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht =>
            Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'⟩
      have hhas := hderiv0.tendsto_slope_zero.comp htC
      refine (hhas.norm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply, zero_add, hL0, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have hlim_rhs : Tendsto (fun t : ℝ => 2 * M_bc / (r - t)) (𝓝[>] 0) (𝓝 (2 * M_bc / r)) := by
      have hsub : Tendsto (fun t : ℝ => r - t) (𝓝 (0 : ℝ)) (𝓝 (r - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      have hdiv := (tendsto_const_nhds (x := 2 * M_bc)).div hsub (by linarith [sub_zero r])
      rw [sub_zero] at hdiv
      exact hdiv.mono_left nhdsWithin_le_nhds
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖L (t : ℂ) / (t : ℂ)‖ ≤ 2 * M_bc / (r - t) := by
      have hIoo : Set.Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr
      filter_upwards [hIoo] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_r : t < r := ht.2
      have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using ht_r
      have hbc := hBC_ball (t : ℂ) hmem
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hbc
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, div_le_iff₀ ht_pos]
      calc ‖L (t : ℂ)‖ ≤ 2 * M_bc * t / (r - t) := hbc
        _ = (2 * M_bc / (r - t)) * t := by ring
    have hle_lim := le_of_tendsto_of_tendsto hslope hlim_rhs hle_ev
    calc ‖deriv h 0 / h 0‖ ≤ 2 * M_bc / r := hle_lim
      _ = (4 / R) * M_bc := by dsimp only [r]; field_simp [hR.ne']; ring
  have hderiv_f_eq : deriv f s₀ = deriv g 0 := by
    have hfg : HasDerivAt g (deriv f s₀) 0 := by
      have hf_at : HasDerivAt f (deriv f s₀) (s₀ + 0) := by
        rw [add_zero]
        exact (hf s₀ (Metric.mem_ball_self (hR.trans hRR₁))).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun z : ℂ => s₀ + z) 1 0 :=
        ((hasDerivAt_const (0 : ℂ) s₀).add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
      exact (hf_at.comp 0 hlin).congr_deriv (mul_one _)
    exact hfg.deriv.symm
  have hderiv_g_eq : deriv g 0 = deriv P 0 * h 0 + deriv h 0 := by
    have hP_at := (finset_prod_one_sub_div_hasDerivAt_zero Z₁ (fun u => (D u).toNat) hZ₁_ne0)
    have hh_at := (hh_an 0 (Metric.mem_ball_self hR')).differentiableAt.hasDerivAt
    have hP0 : P 0 = 1 := by simp [P]
    have hmul : HasDerivAt (fun z : ℂ => P z * h z)
        ((-∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / u)) * h 0 + P 0 * deriv h 0) 0 :=
      hP_at.mul hh_at
    have hderiv_eq : deriv g 0 = deriv (fun z => P z * h z) 0 := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds 0 hR'] with z hz
      exact hg_fac z hz
    rw [hderiv_eq, hmul.deriv, hP_at.deriv, hP0, one_mul]
  have hderiv_P0 : deriv P 0 = -∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / u) :=
    (finset_prod_one_sub_div_hasDerivAt_zero Z₁ (fun u => (D u).toNat) hZ₁_ne0).deriv
  have hneg_ld_eq : -deriv f s₀ / f s₀ =
      (-deriv h 0 / h 0) - ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (-u)) := by
    rw [hderiv_f_eq, hderiv_g_eq, hderiv_P0, ← hh0]
    have hsum_neg : -(∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / u)) =
        ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (-u)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [← hsum_neg]
    field_simp [hh0 ▸ hf0]; ring
  have hre_ld : (-deriv f s₀ / f s₀).re ≤
      (4 / R) * M_bc - ∑ u ∈ Z₁, ((D u).toNat : ℝ) * (1 / (-u)).re := by
    rw [hneg_ld_eq, Complex.sub_re, Complex.re_sum]
    have h_sum_re : ∑ u ∈ Z₁, (((D u).toNat : ℂ) * (1 / (-u))).re =
        ∑ u ∈ Z₁, ((D u).toNat : ℝ) * (1 / (-u)).re := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show ((D u).toNat : ℂ) = (((D u).toNat : ℝ) : ℂ) from by push_cast; rfl,
        Complex.re_ofReal_mul]
    have hh_re : (-deriv h 0 / h 0).re ≤ (4 / R) * M_bc := by
      have h1 : (-deriv h 0 / h 0).re ≤ ‖-deriv h 0 / h 0‖ := Complex.re_le_norm _
      have h2 : ‖-deriv h 0 / h 0‖ = ‖deriv h 0 / h 0‖ := by rw [neg_div, norm_neg]
      linarith
    linarith [h_sum_re]
  have hZ₁_other_nn : ∀ u ∈ Z₁, 0 ≤ ((D u).toNat : ℝ) * (1 / (-u)).re := fun u hu => by
    have hu_le_r : ‖u‖ ≤ r := (Finset.mem_filter.mp hu).2
    have hu_supp := hD_fin.mem_toFinset.mp (Finset.mem_filter.mp hu).1
    have huR' : u ∈ Metric.ball 0 R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
    have hgu0 : g u = 0 := by
      by_contra hne
      have hord0 : analyticOrderAt g u = 0 := (hg_an_R' u huR').analyticOrderAt_eq_zero.mpr hne
      have hDu0 : D u = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR', hord0]; simp
      exact hu_supp hDu0
    have hre_le := h_half (s₀ + u) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le_r) hgu0
    have hu_re_nn : 0 ≤ (-u).re := by simp only [Complex.neg_re]; simp at hre_le; linarith
    have hinv_nn : 0 ≤ (1 / (-u)).re := by
      rw [one_div, Complex.inv_re]
      exact div_nonneg hu_re_nn (Complex.normSq_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) hinv_nn
  set Z_shift : Finset ℂ := Z_keep.image (fun ρ => ρ - s₀)
  have hZ_sub : Z_shift ⊆ Z₁ := by
    intro u hu
    obtain ⟨ρ, hρK, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hρ_cb, hρ0⟩ := hZ ρ hρK
    have hρ_le_r : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_cb
    have hρR' : ρ - s₀ ∈ Metric.ball 0 R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
    have hg_zero : g (ρ - s₀) = 0 := by simp [g, hρ0]
    have hord_ne0 : analyticOrderAt g (ρ - s₀) ≠ 0 := by
      intro h0
      exact ((hg_an_R' (ρ - s₀) hρR').analyticOrderAt_eq_zero.mp h0) hg_zero
    have hD_pos : D (ρ - s₀) ≠ 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' hρR']
      have hnt := hord_ne_top ⟨ρ - s₀, hρR'⟩
      rw [(hg_an_R' (ρ - s₀) hρR').meromorphicOrderAt_eq] at hnt
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
      have hk_ne0 : k ≠ 0 := fun hk0 => hord_ne0 (by rw [← hk, hk0]; rfl)
      rw [← hk]
      simpa using hk_ne0
    exact Finset.mem_filter.mpr ⟨hD_fin.mem_toFinset.mpr hD_pos, hρ_le_r⟩
  have hsum_sub : ∑ u ∈ Z_shift, ((D u).toNat : ℝ) * (1 / (-u)).re ≤
      ∑ u ∈ Z₁, ((D u).toNat : ℝ) * (1 / (-u)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun u hu _ => hZ₁_other_nn u hu
  have hsum_keep_eq : ∑ ρ ∈ Z_keep, ((analyticOrderAt f ρ).toNat : ℝ) * (1 / (s₀ - ρ)).re =
      ∑ u ∈ Z_shift, ((D u).toNat : ℝ) * (1 / (-u)).re := by
    rw [Finset.sum_image (f := fun u => ((D u).toNat : ℝ) * (1 / (-u)).re)
      (fun a _ b _ hab => by linear_combination hab)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ_cb := (hZ ρ hρ).1
    have hρ_le_r : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_cb
    have hρR' : ρ - s₀ ∈ Metric.ball 0 R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
    have hord_eq : analyticOrderAt g (ρ - s₀) = analyticOrderAt f ρ := by
      have hlin_an : AnalyticAt ℂ (fun z : ℂ => s₀ + z) (ρ - s₀) :=
        analyticAt_const.add analyticAt_id
      have hlin_deriv : deriv (fun z : ℂ => s₀ + z) (ρ - s₀) = 1 :=
        ((hasDerivAt_const (ρ - s₀) s₀).add (hasDerivAt_id (ρ - s₀))).congr_deriv
          (zero_add 1) |>.deriv
      have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := f)
        (g := fun z : ℂ => s₀ + z) hlin_an (by rw [hlin_deriv]; exact one_ne_zero)
      rw [add_sub_cancel] at hcomp
      exact hcomp
    have hD_nat : (D (ρ - s₀)).toNat = (analyticOrderAt f ρ).toNat := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' hρR', hord_eq]
      have hnt := hord_ne_top ⟨ρ - s₀, hρR'⟩
      rw [(hg_an_R' (ρ - s₀) hρR').meromorphicOrderAt_eq, hord_eq] at hnt
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
      rw [← hk]; simp
    rw [hD_nat, show -(ρ - s₀) = s₀ - ρ by ring]
  linarith

end

#print axioms zeta_three_four_one_logDeriv_nonneg
#print axioms dirichlet_three_four_one_logDeriv_nonneg
#print axioms dirichlet_real_one_add_logDeriv_nonneg
#print axioms trivChar_neg_logDeriv_re_le_zeta
#print axioms trivChar_neg_logDeriv_sub_zeta_norm_le
#print axioms borel_caratheodory_re_neg_logDeriv_le

end ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
