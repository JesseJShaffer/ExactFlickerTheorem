module

public import RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
public import RiemannHypothesis.Research.RieszPerronContourShiftEngine
public import RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine

@[expose] public section

/-!
# Riesz-4 Mellin Helpers, Strip Decay & Contour-Shift Integrals (`GRH57b`)

Provides the Mellin decomposition `riesz4Mellin₀`, half-line & strip growth bounds,
pole bounds (`riesz4Mellin_self_pole_norm_le`, `riesz4Mellin_real_pole_lower_bound`),
and unified vertical-line / simple-pole contour-shift error bounds.
-/

noncomputable section

public def riesz4Mellin₀ (w : ℂ) : ℂ := 24 / ((w + 1) * (w + 2) * (w + 3) * (w + 4))

public theorem riesz4Mellin_eq_div_self {w : ℂ} (_hw : w ≠ 0) :
    riesz4Mellin w = riesz4Mellin₀ w / w := by
  unfold riesz4Mellin riesz4Mellin₀
  rw [div_div, mul_comm ((w + 1) * (w + 2) * (w + 3) * (w + 4)) w]
  congr 1; ring

public theorem riesz4Mellin₀_denom_ne_zero {w : ℂ} (hw : -1 < w.re) :
    (w + 1) * (w + 2) * (w + 3) * (w + 4) ≠ 0 := by
  have hne : ∀ k : ℕ, 1 ≤ k → w + (k : ℂ) ≠ 0 := fun k hk h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simpa using hne 1 le_rfl)
    (by simpa using hne 2 (by norm_num))) (by simpa using hne 3 (by norm_num)))
    (by simpa using hne 4 (by norm_num))

public theorem differentiableOn_riesz4Mellin₀ {σ_L : ℝ} (hσ : -1 < σ_L) :
    DifferentiableOn ℂ riesz4Mellin₀ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3} := by
  refine (differentiableOn_const 24).div (by fun_prop) fun w hw => ?_
  exact riesz4Mellin₀_denom_ne_zero (lt_of_lt_of_le hσ hw.1)

public theorem riesz4Mellin_tail_bound {σ t : ℝ} (ht : 2 ≤ |t|) :
    ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 48 / (|t| ^ 3 * (1 + t ^ 2)) := by
  set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hge : ∀ k : ℝ, |t| ≤ ‖w + (k : ℂ)‖ := fun k => by
    have him : |(w + (k : ℂ)).im| ≤ ‖w + (k : ℂ)‖ := Complex.abs_im_le_norm _
    simpa [w] using him
  have hw0 := hge 0; simp only [Complex.ofReal_zero, add_zero] at hw0
  have hw1 := hge 1; have hw2 := hge 2; have hw3 := hge 3; have hw4 := hge 4
  have h1t : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by
    have h1 : 1 ≤ |t| ^ 2 := by nlinarith
    rw [← sq_abs t]; linarith
  have ht_pos : 0 < |t| := by linarith
  have hden : (1 / 2 : ℝ) * |t| ^ 3 * (1 + t ^ 2) ≤
      ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ := by
    simp only [norm_mul]
    have h5 : |t| * |t| * |t| * |t| * |t| ≤ ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ * ‖w + 4‖ :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hw0 hw1 ht_pos.le (norm_nonneg _))
        hw2 ht_pos.le (by positivity)) hw3 ht_pos.le (by positivity)) hw4 ht_pos.le (by positivity)
    calc (1 / 2 : ℝ) * |t| ^ 3 * (1 + t ^ 2)
        ≤ (1 / 2 : ℝ) * |t| ^ 3 * (2 * |t| ^ 2) := by gcongr
      _ = |t| * |t| * |t| * |t| * |t| := by ring
      _ ≤ ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ * ‖w + 4‖ := h5
  rw [riesz4Mellin, norm_div, show ‖(24 : ℂ)‖ = 24 by norm_num]
  change 24 / ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ ≤ 48 / (|t| ^ 3 * (1 + t ^ 2))
  calc 24 / ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖
      ≤ 24 / ((1 / 2 : ℝ) * |t| ^ 3 * (1 + t ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 48 / (|t| ^ 3 * (1 + t ^ 2)) := by field_simp; ring

public theorem euler_prod_norm_le_self (N₁ : ℕ) [NeZero N₁] (c : ℕ → ℂ) (hc : ∀ p, ‖c p‖ ≤ 1)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N₁.primeFactors, (1 - c p * (p : ℂ) ^ (-s))‖ ≤ (N₁ : ℝ) := by
  rw [norm_prod]
  have hterm : ∀ p ∈ N₁.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) := fun p hp => by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * 1 := by gcongr; exact hc p
      _ ≤ (p : ℝ) := by linarith
  have hle_N : (∏ p ∈ N₁.primeFactors, (p : ℝ)) ≤ (N₁ : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos N₁) (Nat.prod_primeFactors_dvd N₁)
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm).trans hle_N

public theorem riemannZeta_half_line_norm_le (t : ℝ) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * (|t| + 3) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have h1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hs_re, Complex.one_re] at h; norm_num at h; exact h
  have hinv : 1 / ‖s - 1‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsn : ‖s‖ ≤ 1 / 2 + |t| := by
    calc ‖s‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num), norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
  have hz := riemannZeta_norm_le_of_re_pos_ne_one (by rw [hs_re]; norm_num) hs_ne1
  rw [hs_re] at hz; linarith [abs_nonneg t]

public theorem LFunction_half_line_norm_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * (N : ℝ) * (|t| + 3) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hsn : ‖s‖ ≤ 1 / 2 + |t| := by
    calc ‖s‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num), norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
  have hL := LFunction_norm_le_of_re_pos hχ (by rw [hs_re]; norm_num : 0 < s.re)
  rw [hs_re] at hL
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ / (1 / 2) := hL
    _ = 2 * (N : ℝ) * ‖s‖ := by ring
    _ ≤ 2 * (N : ℝ) * (1 / 2 + |t|) := mul_le_mul_of_nonneg_left hsn (by positivity)
    _ ≤ 2 * (N : ℝ) * (|t| + 3) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

public theorem LFunction_shifted_half_line_norm_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (γ t : ℝ) :
    ‖DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * (N : ℝ) * (|γ| + 3) * (|t| + 3) := by
  have h1 := LFunction_half_line_norm_le hχ (γ + t)
  have h2 : |γ + t| + 3 ≤ (|γ| + 3) * (|t| + 3) := by
    have := abs_add_le γ t; nlinarith [abs_nonneg γ, abs_nonneg t]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I)‖
      ≤ 2 * (N : ℝ) * (|γ + t| + 3) := h1
    _ ≤ 2 * (N : ℝ) * ((|γ| + 3) * (|t| + 3)) := by gcongr
    _ = 2 * (N : ℝ) * (|γ| + 3) * (|t| + 3) := by ring

public theorem riemannZeta_shifted_half_line_norm_le (γ t : ℝ) :
    ‖riemannZeta ((1 / 2 : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * (|γ| + 3) * (|t| + 3) := by
  have h1 := riemannZeta_half_line_norm_le (γ + t)
  have h2 : |γ + t| + 3 ≤ (|γ| + 3) * (|t| + 3) := by
    have := abs_add_le γ t; nlinarith [abs_nonneg γ, abs_nonneg t]
  linarith

public theorem LFunction_shifted_strip_tail_norm_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s₀ : ℂ} {σ t : ℝ} (hz_lo : (1 / 2 : ℝ) ≤ (s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
    (hz_hi : (s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤ 4) :
    ‖DirichletCharacter.LFunction χ (s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      2 * (N : ℝ) * ((|s₀.im| + 4) * (|t| + 1)) := by
  set z : ℂ := s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hzn : ‖z‖ ≤ (|s₀.im| + 4) * (|t| + 1) := by
    have hre : |z.re| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have him : |z.im| ≤ |s₀.im| + |t| := by simpa [z] using abs_add_le s₀.im t
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im z]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      _ = |z.re| + |z.im| := by simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      _ ≤ 4 + |s₀.im| + |t| := by linarith
      _ ≤ (|s₀.im| + 4) * (|t| + 1) := by nlinarith [abs_nonneg s₀.im, abs_nonneg t]
  have hL := LFunction_norm_le_of_re_pos hχ (by linarith : 0 < z.re)
  have hdiv : ‖z‖ / z.re ≤ 2 * ((|s₀.im| + 4) * (|t| + 1)) := by
    calc ‖z‖ / z.re ≤ ((|s₀.im| + 4) * (|t| + 1)) / (1 / 2) :=
          div_le_div₀ (by positivity) hzn (by norm_num) hz_lo
      _ = 2 * ((|s₀.im| + 4) * (|t| + 1)) := by ring
  calc ‖DirichletCharacter.LFunction χ z‖ ≤ (N : ℝ) * (‖z‖ / z.re) := by rw [← mul_div_assoc]; exact hL
    _ ≤ (N : ℝ) * (2 * ((|s₀.im| + 4) * (|t| + 1))) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = 2 * (N : ℝ) * ((|s₀.im| + 4) * (|t| + 1)) := by ring

public theorem riemannZeta_shifted_strip_tail_norm_le {s₀ : ℂ} {σ t : ℝ}
    (hz_lo : (1 / 2 : ℝ) ≤ (s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
    (hz_hi : (s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤ 4) (ht : |s₀.im| + 2 ≤ |t|) :
    ‖riemannZeta (s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 3 * ((|s₀.im| + 4) * (|t| + 1)) := by
  set z : ℂ := s₀ + ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hz_ne1 : z ≠ 1 := fun h => by
    have him0 : s₀.im + t = 0 := by
      have := congrArg Complex.im h
      simpa [z] using this
    have hneg : t = -s₀.im := by linarith
    rw [hneg, abs_neg] at ht
    linarith
  have hzm1 : 2 ≤ ‖z - 1‖ := by
    have him2 : 2 ≤ |s₀.im + t| := by
      have htri : |t| ≤ |s₀.im + t| + |s₀.im| := by
        calc |t| = |(s₀.im + t) + (-s₀.im)| := by congr 1; ring
          _ ≤ |s₀.im + t| + |-s₀.im| := abs_add_le _ _
          _ = |s₀.im + t| + |s₀.im| := by rw [abs_neg]
      linarith
    have hzm_im : (z - 1).im = s₀.im + t := by simp [z]
    exact him2.trans (hzm_im ▸ Complex.abs_im_le_norm (z - 1))
  have hzn : ‖z‖ ≤ (|s₀.im| + 4) * (|t| + 1) := by
    have hre : |z.re| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have him : |z.im| ≤ |s₀.im| + |t| := by simpa [z] using abs_add_le s₀.im t
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im z]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      _ = |z.re| + |z.im| := by simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      _ ≤ 4 + |s₀.im| + |t| := by linarith
      _ ≤ (|s₀.im| + 4) * (|t| + 1) := by nlinarith [abs_nonneg s₀.im, abs_nonneg t]
  have h1 := riemannZeta_norm_le_of_re_pos_ne_one (by linarith) hz_ne1
  have hinv1 : 1 / ‖z - 1‖ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hdivz : ‖z‖ / z.re ≤ 2 * ((|s₀.im| + 4) * (|t| + 1)) := by
    calc ‖z‖ / z.re ≤ ((|s₀.im| + 4) * (|t| + 1)) / (1 / 2) :=
          div_le_div₀ (by positivity) hzn (by norm_num) hz_lo
      _ = 2 * ((|s₀.im| + 4) * (|t| + 1)) := by ring
  have h4 : 2 ≤ (|s₀.im| + 4) * (|t| + 1) := by nlinarith [abs_nonneg s₀.im, abs_nonneg t]
  linarith

public theorem selbergPoly_strip_uniform_bound {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) (c₂ : ℕ → ℂ) (hc₂ : ∀ p, ‖c₂ p‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∑ d₁ ∈ selbergSupport Z N₁, ∑ d₂ ∈ selbergSupport Z N₁,
        ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
          ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors,
            (c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-z) -
              (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * z)))‖ ≤
      (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) := by
  let S := selbergSupport Z N₁
  have hcard : (S.card : ℝ) ≤ (Z : ℝ) := by
    have hle : S.card ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle; exact_mod_cast hle.trans (by lia)
  have hterm : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      ‖((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
        ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors,
          (c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-z) -
            (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * z)))‖ ≤ (3 : ℝ) ^ (Z * Z) := by
    intro d₁ hd₁ d₂ hd₂
    have hd1_le : d₁ ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
    have hd2_le : d₂ ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).2
    have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hlam : ‖((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |selbergLambda Z N₁ χ₁ d₁| * |selbergLambda Z N₁ χ₁ d₂|
          ≤ 1 * 1 := mul_le_mul (abs_selbergLambda_le_one χ₁ hχ₁2 d₁)
            (abs_selbergLambda_le_one χ₁ hχ₁2 d₂) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hfac : ∀ p ∈ (Nat.lcm d₁ d₂).primeFactors,
        ‖c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-z) -
          (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * z))‖ ≤ 3 := fun p hp => by
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
      have hpz1 : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      have hpz2 : ‖(p : ℂ) ^ (-(2 * z))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re,
          show (2 * z).re = 2 * z.re by simp]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      have h1χ : ‖1 + χ₁ (p : ZMod N₁)‖ ≤ 2 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith [χ₁.norm_le_one (p : ZMod N₁)])
      calc _ ≤ ‖c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-z)‖ +
            ‖(c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * z))‖ := norm_sub_le _ _
        _ = ‖c₂ p‖ * ‖1 + χ₁ (p : ZMod N₁)‖ * ‖(p : ℂ) ^ (-z)‖ +
            (‖c₂ p‖ ^ 2 * ‖χ₁ (p : ZMod N₁)‖) * ‖(p : ℂ) ^ (-(2 * z))‖ := by
            simp only [norm_mul, norm_pow]
        _ ≤ (1 * 2 * 1) + (1 ^ 2 * 1) * 1 := by
            have := hc₂ p; have := χ₁.norm_le_one (p : ZMod N₁); gcongr
        _ = 3 := by norm_num
    have hcard_p : (Nat.lcm d₁ d₂).primeFactors.card ≤ Z * Z := by
      have hlcm_le : Nat.lcm d₁ d₂ ≤ Z * Z :=
        (Nat.le_of_dvd (mul_pos hd1_pos hd2_pos)
          (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))).trans
          (Nat.mul_le_mul hd1_le hd2_le)
      have hsub : (Nat.lcm d₁ d₂).primeFactors ⊆ Finset.Icc 1 (Z * Z) := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          (Nat.le_of_mem_primeFactors hp).trans hlcm_le⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; lia)
    have hprod_le : (∏ p ∈ (Nat.lcm d₁ d₂).primeFactors,
        ‖c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-z) -
          (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * z))‖) ≤ (3 : ℝ) ^ (Z * Z) :=
      calc _ ≤ ∏ _p ∈ (Nat.lcm d₁ d₂).primeFactors, (3 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
        _ = (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := Finset.prod_const _
        _ ≤ (3 : ℝ) ^ (Z * Z) := pow_le_pow_right₀ (by norm_num) hcard_p
    rw [norm_mul, norm_prod]
    calc _ ≤ 1 * (3 : ℝ) ^ (Z * Z) := mul_le_mul hlam hprod_le (by positivity) zero_le_one
      _ = _ := one_mul _
  calc ‖∑ d₁ ∈ S, ∑ d₂ ∈ S, _‖ ≤ ∑ d₁ ∈ S, ‖∑ d₂ ∈ S, _‖ := norm_sum_le _ _
    _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, ‖_‖ := Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _
    _ ≤ ∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (3 : ℝ) ^ (Z * Z) :=
        Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
    _ = (S.card : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) := by gcongr

public theorem differentiable_selbergPoly_general {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (c₂ : ℕ → ℂ) (s₀ : ℂ) :
    Differentiable ℂ (fun w : ℂ =>
      ∑ d₁ ∈ selbergSupport Z N₁, ∑ d₂ ∈ selbergSupport Z N₁,
        ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
          ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors,
            (c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(s₀ + w)) -
              (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * (s₀ + w))))) := by
  refine Differentiable.fun_sum fun d₁ _ => Differentiable.fun_sum fun d₂ _ =>
    Differentiable.const_mul ?_ _
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Differentiable ℂ (fun w : ℂ =>
      ∏ p ∈ S, (c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(s₀ + w)) -
        (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * (s₀ + w))))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [differentiable_const]
    | @insert p S hpS ih =>
      intro hS
      simp only [Finset.prod_insert hpS]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S)).ne_zero
      have hfac : Differentiable ℂ (fun w : ℂ =>
          c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(s₀ + w)) -
            (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * (s₀ + w)))) :=
        (((differentiable_id.const_add s₀).neg.const_cpow (Or.inl hpC)).const_mul _).sub
          (((((differentiable_id.const_add s₀).const_mul 2).neg).const_cpow (Or.inl hpC)).const_mul _)
      exact hfac.mul (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
  exact hprod _ fun p hp => Nat.prime_of_mem_primeFactors hp

public theorem riesz4Mellin_self_pole_norm_le {ρ : ℂ} (hρ : ρ.re < 1) :
    ‖riesz4Mellin (1 - ρ)‖ ≤ 1 / ‖1 - ρ‖ := by
  set w : ℂ := 1 - ρ
  have hw_pos : 0 < w.re := by simp [w]; linarith
  have hk_ge : ∀ k : ℕ, (k : ℝ) ≤ ‖w + (k : ℂ)‖ := fun k => by
    have h1 := Complex.abs_re_le_norm (w + (k : ℂ))
    have hre : (w + (k : ℂ)).re = w.re + k := by simp
    rw [hre] at h1
    exact (by linarith : (k : ℝ) ≤ w.re + k).trans ((le_abs_self _).trans h1)
  have h24 : (24 : ℝ) ≤ ‖(w + 1) * (w + 2) * (w + 3) * (w + 4)‖ := by
    simp only [norm_mul]
    calc (24 : ℝ) = 1 * 2 * 3 * 4 := by norm_num
      _ ≤ ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ * ‖w + 4‖ := by
          gcongr
          · simpa using hk_ge 1
          · simpa using hk_ge 2
          · simpa using hk_ge 3
          · simpa using hk_ge 4
  have hw_pos_norm : 0 < ‖w‖ := lt_of_lt_of_le hw_pos (Complex.re_le_norm w)
  rw [riesz4Mellin, norm_div, show ‖(24 : ℂ)‖ = 24 by norm_num,
    show w * (w + 1) * (w + 2) * (w + 3) * (w + 4) =
      w * ((w + 1) * (w + 2) * (w + 3) * (w + 4)) by ring, norm_mul]
  calc 24 / (‖w‖ * ‖(w + 1) * (w + 2) * (w + 3) * (w + 4)‖)
      ≤ 24 / (‖w‖ * 24) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    _ = 1 / ‖w‖ := by field_simp

public theorem riesz4Mellin_real_pole_lower_bound {β₁ : ℝ} (hβ₁_lo : 43 / 44 ≤ β₁)
    (hβ₁_lt : β₁ < 1) :
    (1 / 5 : ℝ) / (1 - β₁) ≤ (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re ∧
    0 < (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re := by
  set u : ℝ := 1 - β₁
  have hu_pos : 0 < u := sub_pos.mpr hβ₁_lt
  have hu_le : u ≤ 1 / 44 := by dsimp only [u]; linarith
  have hreal : riesz4Mellin (u : ℂ) =
      ((24 / (u * (u + 1) * (u + 2) * (u + 3) * (u + 4)) : ℝ) : ℂ) := by
    unfold riesz4Mellin; push_cast; rfl
  rw [hreal, Complex.ofReal_re]
  have hprod_le : (u + 1) * (u + 2) * (u + 3) * (u + 4) ≤ 120 := by
    have h1 : u + 1 ≤ 2 := by linarith
    have h2 : u + 2 ≤ 3 := by linarith
    have h3 : u + 3 ≤ 4 := by linarith
    have h4 : u + 4 ≤ 5 := by linarith
    calc (u + 1) * (u + 2) * (u + 3) * (u + 4) ≤ 2 * 3 * 4 * 5 := by gcongr
      _ = 120 := by norm_num
  have hden_pos : 0 < u * (u + 1) * (u + 2) * (u + 3) * (u + 4) := by positivity
  refine ⟨?_, div_pos (by norm_num) hden_pos⟩
  rw [div_le_div_iff₀ hu_pos hden_pos]
  calc (1 / 5 : ℝ) * (u * (u + 1) * (u + 2) * (u + 3) * (u + 4))
      = (1 / 5 : ℝ) * (u * ((u + 1) * (u + 2) * (u + 3) * (u + 4))) := by ring
    _ ≤ (1 / 5 : ℝ) * (u * 120) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod_le hu_pos.le) (by norm_num)
    _ = 24 * u := by ring

public theorem vertical_integral_riesz4_bound {H : ℝ → ℂ} {C₀ σ : ℝ} (hC₀ : 0 ≤ C₀)
    (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ)) (hH_cont : Continuous H)
    (hH_le : ∀ t : ℝ, ‖H t‖ ≤ C₀ * (‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2)) :
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H t‖ ≤ 50 * C₀ := by
  have hM_cont : Continuous (fun t : ℝ => ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) := by
    refine Continuous.norm ?_ |>.mul (by fun_prop)
    refine continuous_const.div (by fun_prop) fun t => ?_
    have hne : ∀ k : ℕ, 1 ≤ k → (σ : ℂ) + (t : ℂ) * Complex.I + k ≠ 0 := fun k hk h0' => by
      have := congrArg Complex.re h0'; simp at this; linarith [hσ.1, show (1 : ℝ) ≤ k by exact_mod_cast hk]
    have hw0 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h0' => by
      have := congrArg Complex.re h0'; simp at this; linarith [hσ.2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 (by simpa using hne 1 le_rfl))
      (by simpa using hne 2 (by norm_num))) (by simpa using hne 3 (by norm_num)))
      (by simpa using hne 4 (by norm_num))
  have hdom : Integrable (fun t : ℝ => C₀ * (80 * (1 + t ^ 2)⁻¹)) :=
    (integrable_inv_one_add_sq.const_mul 80).const_mul C₀
  have hM_int : Integrable (fun t : ℝ =>
      C₀ * (‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2)) :=
    hdom.mono' (continuous_const.mul hM_cont).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg hC₀ (mul_nonneg (norm_nonneg _) (sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [div_eq_mul_inv] using riesz4Mellin_norm_mul_sq_le hσ t) hC₀)
  have hH_norm_int : Integrable (fun t : ℝ => ‖H t‖) :=
    hM_int.mono' hH_cont.norm.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [norm_norm]; exact hH_le t)
  have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hnorm_pref : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hnorm_pref]
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, H t‖
      ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖H t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, C₀ * (‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_mono hH_norm_int hM_int hH_le) (by positivity)
    _ = C₀ * ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) := by
        rw [integral_const_mul]; ring
    _ ≤ C₀ * 50 := mul_le_mul_of_nonneg_left (riesz4Mellin_vertical_integral_bound hσ) hC₀
    _ = 50 * C₀ := by ring

public theorem riesz4_simple_pole_shift_and_bound {H P : ℂ → ℂ} {σ_L : ℝ} {w₀ : ℂ}
    {C_tail T₀ C₀ : ℝ} (hσ_mem : σ_L ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ))
    (hw₀_lo : σ_L < w₀.re) (hw₀_hi : w₀.re < 3) (hT₀ : 0 ≤ T₀) (hC_tail : 0 ≤ C_tail) (hC₀ : 0 ≤ C₀)
    (hP_diff : DifferentiableOn ℂ P {w : ℂ | -1 < w.re})
    (hH_eq : ∀ w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}, w ≠ w₀ → H w = P w / (w - w₀))
    (hH_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → T₀ ≤ |t| → ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_tail / (1 + t ^ 2))
    (hH_line : ∀ t : ℝ, ‖H ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C₀ * (‖riesz4Mellin ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2)) :
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, H (3 + (t : ℂ) * Complex.I)) - P w₀‖ ≤ 50 * C₀ := by
  have hσ_gt : -1 < σ_L := by linarith [hσ_mem.1]
  have hw₀_gt : (-1 : ℝ) < w₀.re := by linarith
  have h_open : {w : ℂ | (-1 : ℝ) < w.re} ∈ 𝓝 w₀ :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (-1 : ℝ))) Complex.continuous_re).mem_nhds hw₀_gt
  have hreg_diff : DifferentiableOn ℂ (dslope P w₀) {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3} :=
    ((differentiableOn_dslope h_open).mpr hP_diff).mono fun _ hw => lt_of_lt_of_le hσ_gt hw.1
  have h_eq_reg : ∀ w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}, w ≠ w₀ →
      H w = dslope P w₀ w + P w₀ / (w - w₀) := fun w hw hne => by
    rw [hH_eq w hw hne, dslope_of_ne _ hne, slope_def_field]
    field_simp [sub_ne_zero.mpr hne]; ring
  have hshift := riesz4_contour_shift_simple_pole_of_reg hσ_gt hw₀_lo hw₀_hi hT₀ hC_tail
    hreg_diff h_eq_reg hH_tail
  rw [hshift, add_sub_cancel_left]
  have hcont : Continuous (fun t : ℝ => H ((σ_L : ℂ) + (t : ℂ) * Complex.I)) := by
    have hfun : (fun t : ℝ => H ((σ_L : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => P ((σ_L : ℂ) + (t : ℂ) * Complex.I) / (((σ_L : ℂ) + (t : ℂ) * Complex.I) - w₀) :=
      funext fun t => hH_eq _ ⟨by simp, by simp; linarith [hσ_mem.2]⟩ fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
    rw [hfun]
    refine (hP_diff.continuousOn.comp_continuous (by fun_prop) fun t => by simp [hσ_gt]).div ?_ fun t h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    fun_prop
  exact vertical_integral_riesz4_bound hC₀ hσ_mem hcont hH_line

end

end

#print axioms riesz4Mellin_eq_div_self
#print axioms riesz4Mellin₀_denom_ne_zero
#print axioms differentiableOn_riesz4Mellin₀
#print axioms riesz4Mellin_tail_bound
#print axioms euler_prod_norm_le_self
#print axioms selbergPoly_strip_uniform_bound
#print axioms differentiable_selbergPoly_general
#print axioms riesz4Mellin_self_pole_norm_le
#print axioms riesz4Mellin_real_pole_lower_bound
#print axioms vertical_integral_riesz4_bound
#print axioms riesz4_simple_pole_shift_and_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
