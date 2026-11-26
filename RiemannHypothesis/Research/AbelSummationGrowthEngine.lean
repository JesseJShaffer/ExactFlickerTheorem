module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators

@[expose] public section

/-!
# Abel-Summation Growth Engine, Log Calibration & 3-4-1 Core Inequalities

Clean foundation for Lane G2 (`GRH24`):
1. Rational `Real.log` calibration bounds (`log 2 < 7/10`, `1 < log 3`, `4/3 < log 4`,
   `5/3 < log 6`, `log(3.001) < 11/10`), 3-4-1 trigonometric/unit-circle positivity,
   real-character positivity, and periodic partial-sum bounds `‖∑_{1 ≤ k ≤ n} χ(k)‖ ≤ N`.
2. Unified Abel-summation growth (`‖L(s, χ)‖ ≤ N ‖s‖ / Re(s)`, `‖ζ(s)‖ ≤ 1/‖s-1‖ + 1 + ‖s‖/Re(s)`,
   `‖ζ₁(s) - 1‖ ≤ ‖s - 1‖ (1 + ‖s‖ / Re(s))`), Möbius lower bounds, and Cauchy-Schwarz bound
   `(-ζ'/ζ(σ)).re ≤ 1/(σ-1) + 4` on `(1, 1 + 1/30]`.
-/

-- ============================================================================
-- SECTION 1: LOG BOUNDS, 3-4-1 POSITIVITY & CHARACTER PARTIAL-SUM BOUNDS
-- ============================================================================

theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hexp_gt : (271828 / 100000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 7 := by
    have h1 : (2 : ℝ) ^ 10 < (271828 / 100000 : ℝ) ^ 7 := by norm_num
    have h2 : (271828 / 100000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    exact lt_trans h1 h2
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

theorem log_le_seven_tenths_mul_of_le_two_pow {K : ℝ} (hK : 0 < K) (m : ℕ)
    (hKm : K ≤ (2 : ℝ) ^ m) : Real.log K ≤ (m : ℝ) * (7 / 10) := by
  have h1 : Real.log K ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hK hKm
  rw [Real.log_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left log_two_lt_seven_tenths.le (Nat.cast_nonneg m))

theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at hlog

theorem four_thirds_lt_log_four : (4 / 3 : ℝ) < Real.log 4 := by
  have hexp_lt : Real.exp 1 < (271829 / 100000 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp 1) ^ 4 < (4 : ℝ) ^ 3 := by
    have h1 : (Real.exp 1) ^ 4 < (271829 / 100000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)
    have h2 : (271829 / 100000 : ℝ) ^ 4 < (4 : ℝ) ^ 3 := by norm_num
    exact lt_trans h1 h2
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  have hlog := Real.log_lt_log (Real.exp_pos _) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

theorem five_thirds_lt_log_six : (5 / 3 : ℝ) < Real.log 6 := by
  have hexp_lt : Real.exp 1 < (271829 / 100000 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp 1) ^ 5 < (6 : ℝ) ^ 3 := by
    have h1 : (Real.exp 1) ^ 5 < (271829 / 100000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)
    have h2 : (271829 / 100000 : ℝ) ^ 5 < (6 : ℝ) ^ 3 := by norm_num
    exact lt_trans h1 h2
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  have hlog := Real.log_lt_log (Real.exp_pos _) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

theorem log_three_point_zero_zero_one_lt : Real.log (3001 / 1000 : ℝ) < 11 / 10 := by
  have hexp_gt : (271828 / 100000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (3001 / 1000 : ℝ) ^ 10 < (Real.exp 1) ^ 11 := by
    have h1 : (3001 / 1000 : ℝ) ^ 10 < (271828 / 100000 : ℝ) ^ 11 := by norm_num
    have h2 : (271828 / 100000 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    exact lt_trans h1 h2
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  linarith

theorem three_four_one_cos_nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have h : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]; ring
  rw [h]; positivity

theorem three_four_one_re_unit_nonneg {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h
    linarith
  have h2 : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
    rw [sq, Complex.mul_re]
    linarith
  have hfac : 3 + 4 * z.re + (z ^ 2).re = 2 * (z.re + 1) ^ 2 := by rw [h2]; ring
  rw [hfac]; positivity

theorem real_char_one_add_re_nonneg {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1)
    (n : ℕ) : 0 ≤ ((1 : DirichletCharacter ℂ N) (n : ZMod N) + χ (n : ZMod N)).re := by
  by_cases hu : IsUnit (n : ZMod N)
  · rw [MulChar.one_apply hu, Complex.add_re, Complex.one_re]
    have hnm : ‖χ (n : ZMod N)‖ = 1 := by
      have := congrArg (fun f : DirichletCharacter ℂ N => f (n : ZMod N)) hχ2
      rw [χ.pow_apply' two_ne_zero, MulChar.one_apply hu] at this
      have h1 : ‖χ (n : ZMod N)‖ ^ 2 = 1 := by rw [← norm_pow, this, norm_one]
      nlinarith [norm_nonneg (χ (n : ZMod N))]
    have hre : -1 ≤ (χ (n : ZMod N)).re := by
      have hle := Complex.abs_re_le_norm (χ (n : ZMod N))
      rw [hnm] at hle
      linarith [neg_abs_le (χ (n : ZMod N)).re]
    linarith
  · rw [(1 : DirichletCharacter ℂ N).map_nonunit hu, χ.map_nonunit hu, add_zero, Complex.zero_re]

theorem dirichlet_partial_sum_norm_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)‖ ≤ (N : ℝ) := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by
      rcases Nat.lt_trichotomy N 1 with h0 | h1 | hgt
      · exfalso; exact absurd h0 (not_lt.mpr hN_pos)
      · exact h1
      · exfalso; exact hlt hgt
    subst hN1
    apply hχ
    ext a
    rw [DirichletCharacter.modOne_eq_one', DirichletCharacter.modOne_eq_one']
  have hχ0 : χ (0 : ZMod N) = 0 := χ.map_zero' (by intro h; rw [h] at hN2; exact absurd hN2 (by norm_num))
  have hIcc_eq : ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N) = ∑ k ∈ Finset.range (n + 1), χ (k : ZMod N) := by
    have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · intro hk
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.one_le_iff_ne_zero.mpr hk0, Nat.lt_succ_iff.mp hk⟩
      · rintro (rfl | ⟨_, hk2⟩)
        · exact Nat.succ_pos n
        · exact Nat.lt_succ_of_le hk2
    rw [hset, Finset.sum_insert (by simp), Nat.cast_zero, hχ0, zero_add]
  rw [hIcc_eq]
  have hper : ∀ m : ℕ, ∑ j ∈ Finset.range N, χ (((m + j : ℕ) : ZMod N)) = 0 := by
    intro m
    have hsumZ : ∑ x : ZMod N, χ x = 0 := χ.sum_eq_zero_of_ne_one hχ
    have hbij : ∑ j ∈ Finset.range N, χ (((m + j : ℕ) : ZMod N)) = ∑ x : ZMod N, χ x := by
      refine Finset.sum_nbij' (fun j => ((m + j : ℕ) : ZMod N))
        (fun x => (x - (m : ZMod N)).val) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt _)
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [Nat.cast_add, add_sub_cancel_left]
        exact ZMod.val_natCast_of_lt hj
      · intro x _
        simp only [Nat.cast_add, ZMod.natCast_zmod_val]
        ring
      · intro _ _; rfl
    rw [hbij, hsumZ]
  have hblocks : ∀ q : ℕ, ∑ k ∈ Finset.range (q * N), χ (k : ZMod N) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add, hper (q * N)]
  have hdiv := Nat.div_add_mod (n + 1) N
  set q := (n + 1) / N
  set r := (n + 1) % N
  have hr_lt : r < N := Nat.mod_lt (n + 1) hN_pos
  have hsplit : n + 1 = q * N + r := by rw [mul_comm]; exact hdiv.symm
  rw [hsplit, Finset.sum_range_add, hblocks q, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range r, ‖χ (((q * N + j : ℕ) : ZMod N))‖
      ≤ ∑ _j ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun j _ => χ.norm_le_one _
    _ = (r : ℝ) := by simp
    _ ≤ (N : ℝ) := by exact_mod_cast hr_lt.le

-- ============================================================================
-- SECTION 2: ABEL-SUMMATION INTEGRAL BOUNDS, MÖBIUS LOWER BOUNDS & CAUCHY AT 1
-- ============================================================================

private lemma abel_kernel_integrableOn_of_re_pos (C : ℝ) (_hC : 0 ≤ C) {A : ℝ → ℂ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi (1 : ℝ))))
    (hA_le : ∀ t ∈ Set.Ioi (1 : ℝ), ‖A t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
  have hint_dom : IntegrableOn (fun t : ℝ => C * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hmeas_cpow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (ContinuousOn.aestronglyMeasurable (fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt)
      measurableSet_Ioi)
  refine hint_dom.mono' (hA_meas.mul hmeas_cpow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : (0 : ℝ) < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re, Complex.add_re,
    Complex.one_re]
  exact mul_le_mul_of_nonneg_right (hA_le t ht) (Real.rpow_nonneg ht_pos.le _)

private lemma abel_integral_norm_le {C : ℝ} (hC : 0 ≤ C) {A : ℝ → ℂ}
    (hA_le : ∀ t ∈ Set.Ioi (1 : ℝ), ‖A t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1))‖ ≤ C / s.re := by
  by_cases hint : IntegrableOn (fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ))
  · have h_rpow_int : IntegrableOn (fun t : ℝ => C * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
    calc ‖∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), ‖A t * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) := by
          refine setIntegral_mono_on hint.norm h_rpow_int measurableSet_Ioi fun t ht => ?_
          have ht_pos : (0 : ℝ) < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re, Complex.add_re,
            Complex.one_re]
          exact mul_le_mul_of_nonneg_right (hA_le t ht) (Real.rpow_nonneg ht_pos.le _)
      _ = C * ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := integral_const_mul C _
      _ = C / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          field_simp [hs.ne']
          ring
  · rw [integral_undef hint, norm_zero]
    exact div_nonneg hC hs.le

private lemma log_le_rpow_div_self {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    Real.log t ≤ t ^ ε / ε := by
  have h1 : Real.log (t ^ ε) ≤ t ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ε)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hε]
  linarith

private lemma abel_integral_differentiableOn {C : ℝ} (hC : 0 ≤ C) {A : ℝ → ℂ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi (1 : ℝ))))
    (hA_le : ∀ t ∈ Set.Ioi (1 : ℝ), ‖A t‖ ≤ C) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  set δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := by positivity
  set F : ℂ → ℝ → ℂ := fun z t => A t * (t : ℂ) ^ (-(z + 1))
  set F' : ℂ → ℝ → ℂ := fun z t => A t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1)))
  set bound : ℝ → ℝ := fun t => C * (2 / δ) * t ^ (-(δ / 2 + 1))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (C * (2 / δ))
  have hF_meas : ∀ᶠ z in 𝓝 s₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    filter_upwards [(Metric.ball_mem_nhds s₀ hδ)] with z _
    refine hA_meas.mul (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi)
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    abel_kernel_integrableOn_of_re_pos C hC hA_meas hA_le hs₀_pos
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine hA_meas.mul (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi)
    have ht_ne : (t : ℝ) ≠ 0 := (zero_lt_one.trans ht).ne'
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log ht_ne)).neg.mul
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht_ne))).continuousWithinAt
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ z ∈ Metric.ball s₀ δ, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht1 : 1 < t := ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hz_re : δ < z.re := by
      have hdist : |z.re - s₀.re| ≤ ‖z - s₀‖ := Complex.abs_re_le_norm (z - s₀)
      have hnorm : ‖z - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h1 := (abs_lt.mp (hdist.trans_lt hnorm)).1
      dsimp only [δ] at h1 ⊢
      linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlog_le : Real.log t ≤ (2 / δ) * t ^ (δ / 2) := by
      have h := log_le_rpow_div_self ht_pos (by positivity : 0 < δ / 2)
      linarith [show t ^ (δ / 2) / (δ / 2) = (2 / δ) * t ^ (δ / 2) by ring]
    have hpow_le : t ^ (-(z.re + 1)) ≤ t ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hpow_mul : t ^ (δ / 2) * t ^ (-(δ + 1)) = t ^ (-(δ / 2 + 1)) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [show F' z t = A t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1))) from rfl,
      norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re, Complex.add_re, Complex.one_re]
    calc ‖A t‖ * (Real.log t * t ^ (-(z.re + 1)))
        ≤ C * (((2 / δ) * t ^ (δ / 2)) * t ^ (-(δ + 1))) := by
          gcongr
          exact hA_le t ht1
      _ = bound t := by dsimp only [bound]; rw [mul_assoc (2 / δ), hpow_mul]; ring
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ z ∈ Metric.ball s₀ δ, HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have h1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1 : ℂ) z :=
      ((hasDerivAt_id z).add_const (1 : ℂ)).neg
    have hcp := h1.const_cpow (Or.inl htC)
    have hderiv := hcp.const_mul (A t)
    refine hderiv.congr_deriv ?_
    dsimp only [F']
    rw [← Complex.ofReal_log ht_pos.le]
    ring
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact hhas.differentiableAt.differentiableWithinAt

theorem LFunction_eq_abel_integral_of_re_pos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod N)) * (t : ℂ) ^ (-(s + 1)) := by
  let A : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod N)
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((measurable_from_top : Measurable fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)).comp
      Nat.measurable_floor).aestronglyMeasurable
  have hA_le : ∀ t ∈ Set.Ioi (1 : ℝ), ‖A t‖ ≤ (N : ℝ) := fun t _ => dirichlet_partial_sum_norm_le hχ ⌊t⌋₊
  have hdiff_R : DifferentiableOn ℂ (fun z : ℂ => z * ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(z + 1)))
      {z : ℂ | 0 < z.re} :=
    differentiableOn_id.mul (abel_integral_differentiableOn (Nat.cast_nonneg N) hA_meas hA_le)
  have hdiff_L : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have h_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_prec : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have heq_gt1 : ∀ z : ℂ, 1 < z.re →
      DirichletCharacter.LFunction χ z = z * ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(z + 1)) := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    refine LSeries_eq_mul_integral (fun n => χ (n : ZMod N)) zero_le_one hz
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz) ?_
    refine Asymptotics.isBigO_iff.mpr ⟨(N : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact (dirichlet_partial_sum_norm_le hχ n).trans (by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith)
  have hev : (DirichletCharacter.LFunction χ) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => z * ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(z + 1))) :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
      heq_gt1
  exact (hdiff_L.analyticOnNhd h_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_R.analyticOnNhd h_open) h_prec (by norm_num) hev hs

theorem LFunction_norm_le_of_re_pos {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ / s.re := by
  rw [LFunction_eq_abel_integral_of_re_pos hχ hs, norm_mul]
  have hint := abel_integral_norm_le (Nat.cast_nonneg N)
    (fun t _ => dirichlet_partial_sum_norm_le hχ ⌊t⌋₊) hs
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), _‖ ≤ ‖s‖ * ((N : ℝ) / s.re) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg s)
    _ = (N : ℝ) * ‖s‖ / s.re := by ring

theorem riemannZeta₁_eq_abel_integral_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = 1 + (s - 1) *
      (1 - s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have hfract_meas : AEStronglyMeasurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
  have hfract_le : ∀ t ∈ Set.Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := fun t _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  have hdiff_R : DifferentiableOn ℂ (fun z : ℂ => 1 + (z - 1) *
      (1 - z * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))))
      {z : ℂ | 0 < z.re} :=
    (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul
      ((differentiableOn_const 1).sub (differentiableOn_id.mul
        (abel_integral_differentiableOn zero_le_one hfract_meas hfract_le))))
  have hdiff_L : DifferentiableOn ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn
  have h_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_prec : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have heq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta₁ z = 1 + (z - 1) *
        (1 - z * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; exact lt_irrefl 1 hz
    have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have h_zeta_L : riemannZeta z = LSeries (fun _ => (1 : ℂ)) z :=
      (LSeries_one_eq_riemannZeta hz).symm
    have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩⟩
      simp [Nat.card_Icc]
    have h_abel := LSeries_eq_mul_integral (fun _ => (1 : ℂ)) zero_le_one hz
      (LSeriesSummable_one_iff.mpr hz) hO
    have h_int_t : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = 1 / (z - 1) := by
      have hcongr : Set.EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (fun t : ℝ => (t : ℂ) ^ (-z)) (Set.Ioi (1 : ℝ)) := fun t ht => by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        calc (t : ℂ) * (t : ℂ) ^ (-(z + 1))
            = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-z - 1) := by rw [Complex.cpow_one]; congr 1; ring
          _ = (t : ℂ) ^ (1 + (-z - 1)) := (Complex.cpow_add _ _ htC).symm
          _ = (t : ℂ) ^ (-z) := by congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_Ioi_cpow_of_lt (by rwa [Complex.neg_re, neg_lt_neg_iff]) zero_lt_one,
        Complex.ofReal_one, Complex.one_cpow]
      have : -z + 1 = -(z - 1) := by ring
      rw [this, neg_div_neg_eq]
    have h_int_fl : ∫ t in Set.Ioi (1 : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1))) -
        (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
      have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
        refine (integrableOn_Ioi_cpow_of_lt (by rwa [Complex.neg_re, neg_lt_neg_iff])
          zero_lt_one).congr_fun (fun t ht => ?_) measurableSet_Ioi
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        calc (t : ℂ) ^ (-z) = (t : ℂ) ^ (1 + (-z - 1)) := by congr 1; ring
          _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-z - 1) := Complex.cpow_add _ _ htC
          _ = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [Complex.cpow_one]; congr 1; ring
      have hint2 : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (Set.Ioi (1 : ℝ)) :=
        abel_kernel_integrableOn_of_re_pos 1 zero_le_one hfract_meas hfract_le (by linarith)
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_nn : 0 ≤ t := (zero_lt_one.trans ht).le
      have hfl : (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) = ((⌊t⌋₊ : ℝ) : ℂ) := by
        simp [Nat.card_Icc]
      have hsub_t : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
        rw [natCast_floor_eq_intCast_floor ht_nn]
        linarith [Int.floor_add_fract t]
      rw [hfl, hsub_t, Complex.ofReal_sub, sub_mul]
    have hmul : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ hzm1, one_mul]
    rw [hmul, h_zeta_L, h_abel, h_int_fl, h_int_t]
    field_simp [hzm1]; ring
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 + (z - 1) *
        (1 - z * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))) :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
      heq_gt1
  exact (hdiff_L.analyticOnNhd h_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_R.analyticOnNhd h_open) h_prec (by norm_num) hev hs

theorem riemannZeta_eq_abel_integral_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + 1 -
      s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hzm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, riemannZeta₁_eq_abel_integral_of_re_pos hs]
  field_simp [hzm1]; ring

theorem riemannZeta₁_sub_one_norm_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₁ s - 1‖ ≤ ‖s - 1‖ * (1 + ‖s‖ / s.re) := by
  have h_int_le : ‖∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re :=
    abel_integral_norm_le zero_le_one (fun t _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le) hs
  have h_eq : riemannZeta₁ s - 1 = (s - 1) *
      (1 - s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [riemannZeta₁_eq_abel_integral_of_re_pos hs]; ring
  rw [h_eq, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖1 - s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖(1 : ℂ)‖ + ‖s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ = 1 + ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
        rw [norm_one, norm_mul]
    _ ≤ 1 + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 + ‖s‖ / s.re := by ring

theorem riemannZeta₁_norm_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) :=
  calc ‖riemannZeta₁ s‖ = ‖(riemannZeta₁ s - 1) + 1‖ := by ring_nf
    _ ≤ ‖riemannZeta₁ s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ * (1 + ‖s‖ / s.re) + 1 := by
        rw [norm_one]; gcongr; exact riemannZeta₁_sub_one_norm_le_of_re_pos hs
    _ = 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := add_comm _ _

theorem riemannZeta_ne_zero_of_norm_sub_one_le_one_fifth {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 5) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]; exact riemannZeta_one_ne_zero
  · have hre : 4 / 5 ≤ s.re := by
      have h : |s.re - 1| ≤ ‖s - 1‖ := by
        simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (s - 1)
      linarith [abs_le.mp (h.trans hs)]
    have hnorm_s : ‖s‖ ≤ 6 / 5 := by
      calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
        _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 5 + 1 := by rw [norm_one]; linarith
        _ = 6 / 5 := by norm_num
    have hsub1 := riemannZeta₁_sub_one_norm_le_of_re_pos (by linarith)
    have h_half : ‖riemannZeta₁ s - 1‖ ≤ 1 / 2 := by
      calc ‖riemannZeta₁ s - 1‖ ≤ ‖s - 1‖ * (1 + ‖s‖ / s.re) := hsub1
        _ ≤ (1 / 5) * (1 + (6 / 5) / (4 / 5)) := by gcongr
        _ = 1 / 2 := by norm_num
    have hnz1 : riemannZeta₁ s ≠ 0 := fun h0 => by
      rw [h0, zero_sub, norm_neg, norm_one] at h_half
      linarith
    rw [riemannZeta_eq_inv_sub_mul hs1]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1)) hnz1

theorem riemannZeta_norm_le_of_re_pos_ne_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
  rw [riemannZeta_eq_abel_integral_of_re_pos hs hs1]
  have hint := abel_integral_norm_le zero_le_one (fun t _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le) hs
  calc ‖(s - 1)⁻¹ + 1 - s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖(s - 1)⁻¹ + 1‖ + ‖s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ ≤ (‖(s - 1)⁻¹‖ + ‖(1 : ℂ)‖) + ‖s‖ * (1 / s.re) := by
        gcongr
        · exact norm_add_le _ _
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hint (norm_nonneg s)
    _ = 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by rw [norm_inv, norm_one, one_div]; ring

theorem riemannZeta_re_le_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hσ1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hσ_pos : 0 < (σ : ℂ).re := by simp; linarith
  rw [riemannZeta_eq_abel_integral_of_re_pos hσ_pos hσ1]
  have heq : (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re =
      ∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(σ + 1)) := by
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
        ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_nn : 0 ≤ t := (zero_lt_one.trans ht).le
      rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht_nn, Complex.ofReal_mul]
    have hc : (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))) =
        ((∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(σ + 1)) : ℝ) : ℂ) :=
      hcongr.trans integral_ofReal
    rw [hc, Complex.ofReal_re]
  have h_int_nn : 0 ≤ (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re := by
    rw [heq]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hre_sub : (((σ : ℂ) - 1)⁻¹ + 1 - (σ : ℂ) *
      ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re =
      1 / (σ - 1) + 1 - σ * (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re := by
    have h1 : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    simp [Complex.sub_re, Complex.add_re, h1]
  rw [hre_sub]
  have hle : 1 / (σ - 1) + 1 - σ * (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re ≤
      1 / (σ - 1) + 1 := by
    nlinarith
  calc _ ≤ 1 / (σ - 1) + 1 := hle
    _ = σ / (σ - 1) := by field_simp [show σ - 1 ≠ 0 by linarith]; ring

private lemma moebius_tsum_le_sigma (w : ℕ → ℂ) (hw : ∀ n : ℕ, ‖w n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) (hS : LSeriesSummable (fun n => w n * (ArithmeticFunction.moebius n : ℂ)) s) :
    ‖LSeries (fun n => w n * (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ s.re / (s.re - 1) := by
  have hS_one := LSeriesSummable_one_iff.mpr (by simpa using hs : 1 < (s.re : ℂ).re)
  calc ‖LSeries (fun n => w n * (ArithmeticFunction.moebius n : ℂ)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n => w n * (ArithmeticFunction.moebius n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hS.norm
    _ ≤ ∑' n : ℕ, (LSeries.term 1 (s.re : ℂ) n).re := by
        refine Summable.tsum_le_tsum (fun n => ?_) hS.norm (Complex.hasSum_re hS_one.hasSum).summable
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_mul,
            show ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re from by
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
                Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]]
          have hmu1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast, ← Int.cast_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hcm : ‖w n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 :=
            calc ‖w n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖
                ≤ 1 * 1 := mul_le_mul (hw n) hmu1 (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
          have hre1 : ((1 : ℕ → ℂ) n / (n : ℂ) ^ (s.re : ℂ)).re = 1 / (n : ℝ) ^ s.re := by
            rw [Pi.one_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [hre1]
          exact div_le_div_of_nonneg_right hcm (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (LSeries 1 (s.re : ℂ)).re := (Complex.hasSum_re hS_one.hasSum).tsum_eq
    _ = (riemannZeta (s.re : ℂ)).re := by rw [LSeries_one_eq_riemannZeta (by simpa using hs)]
    _ ≤ s.re / (s.re - 1) := riemannZeta_re_le_of_one_lt hs

theorem riemannZeta_norm_ge_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (s.re - 1) / s.re ≤ ‖riemannZeta s‖ := by
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
  have h_l_eq : LSeries (fun n => (1 : ℂ) * (ArithmeticFunction.moebius n : ℂ)) s =
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by simp
  have hnorm : 1 ≤ ‖riemannZeta s‖ * ‖LSeries (fun n => (1 : ℂ) * (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    rw [h_l_eq]
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ := by
          exact_mod_cast congrArg norm hmul.symm
      _ ≤ ‖riemannZeta s‖ * ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ :=
          (norm_mul _ _).le
  have hS_mu : LSeriesSummable (fun n => (1 : ℂ) * (ArithmeticFunction.moebius n : ℂ)) s := by
    simpa using ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hmu_le := moebius_tsum_le_sigma (fun _ => (1 : ℂ)) (fun _ => by simp) hs hS_mu
  have hsre_pos : 0 < s.re := by linarith
  have hsre1_pos : 0 < s.re - 1 := by linarith
  have h1 : 1 ≤ ‖riemannZeta s‖ * (s.re / (s.re - 1)) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hmu_le (norm_nonneg _))
  have h2 : s.re - 1 ≤ ‖riemannZeta s‖ * s.re := by
    have := mul_le_mul_of_nonneg_right h1 hsre1_pos.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ hsre1_pos.ne'] at this
    exact this
  rwa [div_le_iff₀ hsre_pos]

theorem LFunction_norm_ge_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) : (s.re - 1) / s.re ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hmul
  have hnorm : 1 ≤ ‖DirichletCharacter.LFunction χ s‖ *
      ‖LSeries (fun n => χ (n : ZMod N) * (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖DirichletCharacter.LFunction χ s * LSeries (fun n => χ (n : ZMod N) * (ArithmeticFunction.moebius n : ℂ)) s‖ :=
          congrArg norm hmul.symm
      _ ≤ ‖DirichletCharacter.LFunction χ s‖ *
            ‖LSeries (fun n => χ (n : ZMod N) * (ArithmeticFunction.moebius n : ℂ)) s‖ :=
          (norm_mul _ _).le
  have hS_mu : LSeriesSummable (fun n => χ (n : ZMod N) * (ArithmeticFunction.moebius n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hmu_le := moebius_tsum_le_sigma (fun n => χ (n : ZMod N)) (fun n => χ.norm_le_one _) hs hS_mu
  have hsre_pos : 0 < s.re := by linarith
  have hsre1_pos : 0 < s.re - 1 := by linarith
  have h1 : 1 ≤ ‖DirichletCharacter.LFunction χ s‖ * (s.re / (s.re - 1)) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hmu_le (norm_nonneg _))
  have h2 : s.re - 1 ≤ ‖DirichletCharacter.LFunction χ s‖ * s.re := by
    have := mul_le_mul_of_nonneg_right h1 hsre1_pos.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ hsre1_pos.ne'] at this
    exact this
  rwa [div_le_iff₀ hsre_pos]

theorem re_neg_zeta_logDeriv_le_of_one_lt_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 30) :
    (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 4 := by
  have hσC1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h_logDeriv : -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) =
      1 / ((σ : ℂ) - 1) - deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ) := by
    have h1 : deriv riemannZeta (σ : ℂ) =
        -((σ : ℂ) - 1)⁻¹ ^ 2 * riemannZeta₁ (σ : ℂ) +
          ((σ : ℂ) - 1)⁻¹ * deriv riemannZeta₁ (σ : ℂ) :=
      deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hσC1
    have h2 : riemannZeta (σ : ℂ) = ((σ : ℂ) - 1)⁻¹ * riemannZeta₁ (σ : ℂ) :=
      riemannZeta_eq_inv_sub_mul hσC1
    have h_nz : riemannZeta₁ (σ : ℂ) ≠ 0 := by
      have hz_nz : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ1)
      intro h0; rw [h0, mul_zero] at h2; exact hz_nz h2
    have hsm1 : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hσC1
    rw [h1, h2]
    field_simp [h_nz, hsm1]; ring
  have hσ_sub1 : ‖riemannZeta₁ (σ : ℂ) - 1‖ ≤ 1 / 10 := by
    have hσ_re : 0 < ((σ : ℂ)).re := by simp; linarith
    have hσ_norm : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hσ_m1 : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    calc ‖riemannZeta₁ (σ : ℂ) - 1‖ ≤ ‖(σ : ℂ) - 1‖ * (1 + ‖(σ : ℂ)‖ / ((σ : ℂ)).re) :=
          riemannZeta₁_sub_one_norm_le_of_re_pos hσ_re
      _ = (σ - 1) * 2 := by rw [hσ_m1, hσ_norm, Complex.ofReal_re, div_self (by linarith)]; ring
      _ ≤ 1 / 10 := by linarith
  have hmaps : MapsTo riemannZeta₁ (ball (σ : ℂ) (1 / 6)) (closedBall (riemannZeta₁ (σ : ℂ)) (3 / 5)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have hz1_norm : ‖z - 1‖ ≤ 1 / 5 := by
      calc ‖z - 1‖ = ‖(z - (σ : ℂ)) + ((σ : ℂ) - 1)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ) - 1‖ := norm_add_le _ _
        _ ≤ 1 / 6 + 1 / 30 := by
            have h1 : ‖z - (σ : ℂ)‖ < 1 / 6 := by
              simpa [dist_eq_norm] using Metric.mem_ball.mp hz
            have h2 : ‖(σ : ℂ) - 1‖ = σ - 1 := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_of_nonneg (by linarith)]
            linarith
        _ = 1 / 5 := by norm_num
    have hz_re : 4 / 5 ≤ z.re := by
      have h : |z.re - 1| ≤ ‖z - 1‖ := by
        simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
      linarith [abs_le.mp (h.trans hz1_norm)]
    have hz_norm : ‖z‖ ≤ 6 / 5 := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 5 + 1 := by rw [norm_one]; linarith
        _ = 6 / 5 := by norm_num
    have hz_sub1 : ‖riemannZeta₁ z - 1‖ ≤ 1 / 2 := by
      calc ‖riemannZeta₁ z - 1‖ ≤ ‖z - 1‖ * (1 + ‖z‖ / z.re) :=
            riemannZeta₁_sub_one_norm_le_of_re_pos (by linarith)
        _ ≤ (1 / 5) * (1 + (6 / 5) / (4 / 5)) := by gcongr
        _ = 1 / 2 := by norm_num
    calc ‖riemannZeta₁ z - riemannZeta₁ (σ : ℂ)‖
        = ‖(riemannZeta₁ z - 1) - (riemannZeta₁ (σ : ℂ) - 1)‖ := by ring_nf
      _ ≤ ‖riemannZeta₁ z - 1‖ + ‖riemannZeta₁ (σ : ℂ) - 1‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 10 := by linarith
      _ = 3 / 5 := by norm_num
  have hderiv_le : ‖deriv riemannZeta₁ (σ : ℂ)‖ ≤ 18 / 5 := by
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball differentiable_riemannZeta₁.differentiableOn
      hmaps (by norm_num : (0 : ℝ) < 1 / 6)
    linarith [show (3 / 5 : ℝ) / (1 / 6) = 18 / 5 by norm_num]
  have hval_ge : 9 / 10 ≤ ‖riemannZeta₁ (σ : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - riemannZeta₁ (σ : ℂ))
    rw [norm_one, show (1 : ℂ) - (1 - riemannZeta₁ (σ : ℂ)) = riemannZeta₁ (σ : ℂ) by ring,
      norm_sub_rev (1 : ℂ) (riemannZeta₁ (σ : ℂ))] at htri
    linarith
  have hratio_le : ‖deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)‖ ≤ 4 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    linarith
  have hre_pole : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [h_logDeriv, Complex.sub_re, hre_pole]
  have hre_err := Complex.abs_re_le_norm (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ))
  linarith [neg_abs_le (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re]

end

#print axioms log_two_lt_seven_tenths
#print axioms three_four_one_re_unit_nonneg
#print axioms dirichlet_partial_sum_norm_le
#print axioms LFunction_norm_le_of_re_pos
#print axioms riemannZeta_ne_zero_of_norm_sub_one_le_one_fifth
#print axioms riemannZeta_norm_le_of_re_pos_ne_one
#print axioms riemannZeta_norm_ge_of_one_lt_re
#print axioms LFunction_norm_ge_of_one_lt_re
#print axioms re_neg_zeta_logDeriv_le_of_one_lt_le

end ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
