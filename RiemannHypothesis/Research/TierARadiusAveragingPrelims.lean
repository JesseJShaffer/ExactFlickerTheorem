module

public import RiemannHypothesis.Research.FallingWeightDiskEngine
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TierARadiusAveragingPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric intervalIntegral
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research
open FallingWeightDiskEngine

@[expose] public section

/-!
# Tier-A Radius Averaging, Exponential Threshold & Falling-Weight Bound (`GRH59a`)

Provides the exact analytic estimates for the Tier-A effective growing-disk comparison (`d ≥ 88^B`):
1. `thirty_two_mul_exp_lt_88` & `tierA_exp_threshold_lt`: `32 * e < 88` from `Real.exp_one_lt_d9`,
   giving `2^B / d < (16 * e)^{-B}` for all `B ≥ 1` and `d ≥ 88^B`.
2. `tierA_radius_averaging_integral`: `∫ t in Y..(2*Y), max 0 (log (4*Y / |t - s|)) ≤ Y * (1 + log 8)`
   for all `Y > 0` and `s : ℝ`, yielding `tierA_exists_good_radius`.
3. `tierA_subproduct_lower_bound`: simultaneous circle lower bound `min_{|z|=R} ‖F_J z‖ ≥ c₀ * (16e)^{-B}`
   for all partial subproducts `F_J` of a left-cone product (`-Re ρ ≥ ‖ρ‖ / 2`) with `‖F(8Y)‖ ≤ c₀ * 2^B`.
4. `tierA_fallingWeight_poly_diff_le`: `‖H_d[G](z) - G(z)‖ ≤ G(2R) / d` for polynomials `G` with `G.coeff k ≥ 0`.
-/

-- ============================================================================
-- SECTION 1: `32 * e < 88` AND FALLING-WEIGHT TRUNCATION BOUND
-- ============================================================================

/-- Rigorous numeric bound `32 * e < 88` derived from `Real.exp_one_lt_d9`. -/
theorem thirty_two_mul_exp_lt_88 : (32 : ℝ) * Real.exp 1 < 88 := by
  linarith [Real.exp_one_lt_d9]

/-- For `1 ≤ B` and `88 ^ B ≤ d`, `(2 : ℝ)^B / d < (16 * Real.exp 1) ^ (-(B : ℤ))`. -/
theorem tierA_exp_threshold_lt {B d : ℕ} (hB : 1 ≤ B) (hd : 88 ^ B ≤ d) :
    (2 : ℝ) ^ B / (d : ℝ) < (16 * Real.exp 1) ^ (-(B : ℤ)) := by
  have h16e_pos : 0 < 16 * Real.exp 1 := by positivity
  have h32e : 2 * (16 * Real.exp 1) < 88 := by linarith [thirty_two_mul_exp_lt_88]
  have hpow : (2 * (16 * Real.exp 1)) ^ B < (88 : ℝ) ^ B :=
    pow_lt_pow_left₀ h32e (by positivity) (Nat.one_le_iff_ne_zero.mp hB)
  have hd_ge : (88 : ℝ) ^ B ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
  have hmul_lt : (2 : ℝ) ^ B * (16 * Real.exp 1) ^ B < (d : ℝ) := by
    rw [← mul_pow]; exact lt_of_lt_of_le hpow hd_ge
  have hpow_pos : 0 < (16 * Real.exp 1) ^ B := pow_pos h16e_pos B
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_div_iff₀ hd_pos hpow_pos, one_mul]
  exact hmul_lt

private lemma one_sub_fallingWeight_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    1 - fallingWeight d k ≤ (Nat.choose k 2 : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hkd : k ≤ d
  · induction k with
    | zero => simp [fallingWeight]
    | succ k ih =>
      have hfw_le : fallingWeight d k ≤ 1 := by
        unfold fallingWeight
        rw [div_le_one (pow_pos hd_pos k)]
        exact_mod_cast Nat.descFactorial_le_pow d k
      have hfw_step : fallingWeight d (k + 1) =
          (((d - k : ℕ) : ℝ) / (d : ℝ)) * fallingWeight d k := by
        unfold fallingWeight
        rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
        field_simp [hd_pos.ne']
      have hdk : (((d - k : ℕ) : ℝ) / (d : ℝ)) = 1 - (k : ℝ) / (d : ℝ) := by
        have hle : k ≤ d := Nat.le_of_succ_le hkd
        rw [Nat.cast_sub hle]
        field_simp [hd_pos.ne']
      rw [hfw_step, hdk]
      have hchoose : (Nat.choose (k + 1) 2 : ℝ) = (Nat.choose k 2 : ℝ) + (k : ℝ) := by
        have hid : Nat.choose (k + 1) 2 = Nat.choose k 2 + Nat.choose k 1 := by
          rw [Nat.choose_succ_succ k 1, add_comm]
        rw [hid, Nat.choose_one_right, Nat.cast_add]
      have ih' := ih (Nat.le_of_succ_le hkd)
      rw [hchoose]
      have h1 : 1 - (1 - (k : ℝ) / (d : ℝ)) * fallingWeight d k =
          (1 - fallingWeight d k) + ((k : ℝ) / (d : ℝ)) * fallingWeight d k := by ring
      rw [h1, add_div]
      refine add_le_add ih' ?_
      exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg k) hd_pos.le) hfw_le
  · have hgt : d + 1 ≤ k := Nat.lt_of_not_ge hkd
    have hdesc0 : Nat.descFactorial d k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hkd)
    have hfw0 : fallingWeight d k = 0 := by unfold fallingWeight; simp [hdesc0]
    rw [hfw0, sub_zero, le_div_iff₀ hd_pos, one_mul]
    have hch_ge : d ≤ Nat.choose k 2 := by
      have hmono : Nat.choose (d + 1) 2 ≤ Nat.choose k 2 := Nat.choose_le_choose 2 hgt
      have htwo : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (mul_comm (d + 1) d ▸ (Nat.even_mul_succ_self d).two_dvd)
      have hle2 : 2 * d ≤ 2 * Nat.choose (d + 1) 2 := by
        rw [htwo]
        exact Nat.mul_le_mul_right d (by lia)
      exact le_trans (Nat.le_of_mul_le_mul_left hle2 two_pos) hmono
    exact_mod_cast hch_ge

/-- For any polynomial `G : ℝ[X]` with nonnegative coefficients (`0 ≤ G.coeff k`),
    `0 ≤ R`, and `d ≥ 1`, its degree-`d` falling-weight approximant satisfies
    `‖H_d[G](z) - G(z)‖ ≤ G(2R) / d` on `‖z‖ ≤ R`. -/
theorem tierA_fallingWeight_poly_diff_le {G : ℝ[X]} (hG : ∀ k : ℕ, 0 ≤ G.coeff k)
    {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (_hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(∑ k ∈ Finset.range (G.natDegree + 1),
        (G.coeff k : ℂ) * (fallingWeight d k : ℂ) * z ^ k) - Polynomial.aeval z G‖ ≤
      G.eval (2 * R) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hG_eval : Polynomial.aeval z G =
      ∑ k ∈ Finset.range (G.natDegree + 1), (G.coeff k : ℂ) * z ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Algebra.algebraMap_eq_smul_one]
  have hG_2R : G.eval (2 * R) = ∑ k ∈ Finset.range (G.natDegree + 1), G.coeff k * (2 * R) ^ k :=
    Polynomial.eval_eq_sum_range (p := G) (2 * R)
  rw [hG_eval, ← Finset.sum_sub_distrib, hG_2R, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hdiff : (G.coeff k : ℂ) * (fallingWeight d k : ℂ) * z ^ k - (G.coeff k : ℂ) * z ^ k =
      ((G.coeff k * (fallingWeight d k - 1) : ℝ) : ℂ) * z ^ k := by push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hG k), norm_pow]
  have hfw_le : fallingWeight d k ≤ 1 := by
    unfold fallingWeight; rw [div_le_one (pow_pos hd_pos k)]
    exact_mod_cast Nat.descFactorial_le_pow d k
  have habs : |fallingWeight d k - 1| = 1 - fallingWeight d k := by
    rw [abs_of_nonpos (sub_nonpos.mpr hfw_le)]; ring
  rw [habs]
  have hch_le : Nat.choose k 2 ≤ 2 ^ k := by
    rw [← Nat.sum_range_choose k]
    by_cases hk2 : 2 < k + 1
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk2)
    · have hk_lt : k < 2 := by linarith
      rw [Nat.choose_eq_zero_of_lt hk_lt]; exact Nat.zero_le _
  have h1 : 1 - fallingWeight d k ≤ (2 : ℝ) ^ k / (d : ℝ) :=
    (one_sub_fallingWeight_le hd k).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hch_le) hd_pos.le)
  calc G.coeff k * (1 - fallingWeight d k) * ‖z‖ ^ k
      ≤ G.coeff k * ((2 : ℝ) ^ k / (d : ℝ)) * R ^ k := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (hG k))
            (pow_le_pow_left₀ (norm_nonneg z) hz k) (pow_nonneg (norm_nonneg z) k)
            (mul_nonneg (hG k) (by positivity))
    _ = G.coeff k * (2 * R) ^ k / (d : ℝ) := by rw [mul_pow]; ring

-- ============================================================================
-- SECTION 2: `[Y, 2Y]` RADIUS-AVERAGING INTEGRAL (`1 + log 8`)
-- ============================================================================

private lemma mul_one_add_log_mono {C x y : ℝ} (hC : 0 < C) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyC : y ≤ C) :
    x * (1 + Real.log (C / x)) ≤ y * (1 + Real.log (C / y)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [zero_mul]
    rcases eq_or_lt_of_le hxy with rfl | hy_pos
    · simp
    · have hge1 : 1 ≤ C / y := (one_le_div hy_pos).mpr hyC
      have hlog_nn : 0 ≤ Real.log (C / y) := Real.log_nonneg hge1
      nlinarith
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    let g : ℝ → ℝ := fun t => t * (1 + Real.log (C / t))
    have hderiv : ∀ t ∈ Icc x y, HasDerivAt g (Real.log (C / t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
      have heq : g =ᶠ[𝓝 t] (fun u => u * (1 + Real.log C - Real.log u)) := by
        filter_upwards [(isOpen_Ioi.mem_nhds ht_pos)] with u hu
        dsimp only [g]
        rw [Real.log_div hC.ne' (ne_of_gt hu)]
        ring
      have hd1 : HasDerivAt (fun u : ℝ => u * (1 + Real.log C - Real.log u)) (Real.log (C / t)) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 + Real.log C - Real.log u) (-(t⁻¹)) t :=
          ((hasDerivAt_const t (1 + Real.log C)).sub (Real.hasDerivAt_log ht_pos.ne')).congr_deriv (by ring)
        refine ((hasDerivAt_id t).mul hsub).congr_deriv ?_
        rw [Real.log_div hC.ne' ht_pos.ne']
        simp only [id_eq]
        field_simp [ht_pos.ne']; ring
      exact hd1.congr_of_eventuallyEq heq
    have hmono : MonotoneOn g (Icc x y) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) (f' := fun t => Real.log (C / t)) ?_ ?_
      · intro t ht
        exact (hderiv t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have ht_icc : t ∈ Icc x y := interior_subset ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht_icc.1
        exact Real.log_nonneg ((one_le_div ht_pos).mpr (ht_icc.2.trans hyC))
    exact hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

private lemma one_add_log_sum_le {Y L₁ L₂ : ℝ} (hY : 0 < Y) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hsum : L₁ + L₂ ≤ Y) :
    L₁ * (1 + Real.log (4 * Y / L₁)) + L₂ * (1 + Real.log (4 * Y / L₂)) ≤ Y * (1 + Real.log 8) := by
  rcases eq_or_lt_of_le hL₁ with rfl | h1_pos
  · simp only [zero_mul, zero_add]
    have h1 := mul_one_add_log_mono (C := 4 * Y) (x := L₂) (y := Y) (by positivity) hL₂ (by linarith) (by linarith)
    have h48 : 1 + Real.log (4 * Y / Y) ≤ 1 + Real.log 8 := by
      rw [mul_div_cancel_right₀ _ hY.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 8)]
    exact h1.trans (mul_le_mul_of_nonneg_left h48 hY.le)
  · rcases eq_or_lt_of_le hL₂ with rfl | h2_pos
    · simp only [zero_mul, add_zero]
      have h1 := mul_one_add_log_mono (C := 4 * Y) (x := L₁) (y := Y) (by positivity) h1_pos.le (by linarith) (by linarith)
      have h48 : 1 + Real.log (4 * Y / Y) ≤ 1 + Real.log 8 := by
        rw [mul_div_cancel_right₀ _ hY.ne']
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 8)]
      exact h1.trans (mul_le_mul_of_nonneg_left h48 hY.le)
    · let L := L₁ + L₂
      have hL_pos : 0 < L := add_pos h1_pos h2_pos
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := L₁ / L) (w₂ := L₂ / L)
        (p₁ := 4 * Y / L₁) (p₂ := 4 * Y / L₂)
        (div_nonneg h1_pos.le hL_pos.le) (div_nonneg h2_pos.le hL_pos.le)
        (by positivity) (by positivity) (by dsimp only [L]; field_simp [hL_pos.ne'])
      have harith : (L₁ / L) * (4 * Y / L₁) + (L₂ / L) * (4 * Y / L₂) = 8 * Y / L := by
        field_simp [h1_pos.ne', h2_pos.ne', hL_pos.ne']; ring
      rw [harith] at hgm
      have hgm_pos : 0 < (4 * Y / L₁) ^ (L₁ / L) * (4 * Y / L₂) ^ (L₂ / L) := by positivity
      have hlog_le := Real.log_le_log hgm_pos hgm
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow (by positivity)] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hL_pos.le
      have hrew : L * (L₁ / L * Real.log (4 * Y / L₁) + L₂ / L * Real.log (4 * Y / L₂)) =
          L₁ * Real.log (4 * Y / L₁) + L₂ * Real.log (4 * Y / L₂) := by
        field_simp [hL_pos.ne']
      rw [hrew] at hmul
      have hmono := mul_one_add_log_mono (C := 8 * Y) (by positivity) hL_pos.le hsum (by linarith)
      have h8Y : 8 * Y / Y = 8 := mul_div_cancel_right₀ _ hY.ne'
      rw [h8Y] at hmono
      calc L₁ * (1 + Real.log (4 * Y / L₁)) + L₂ * (1 + Real.log (4 * Y / L₂))
          = (L₁ + L₂) + (L₁ * Real.log (4 * Y / L₁) + L₂ * Real.log (4 * Y / L₂)) := by ring
        _ ≤ L * (1 + Real.log (8 * Y / L)) := by dsimp only [L] at hmul ⊢; linarith
        _ ≤ Y * (1 + Real.log 8) := hmono

private lemma log_div_interval_le {c d₁ d₂ : ℝ} (hc : 0 < c) (hd₁ : 0 ≤ d₁) (hd₁₂ : d₁ ≤ d₂)
    (hd₂ : d₂ ≤ c) :
    ∫ u in d₁..d₂, Real.log (c / u) ≤ (d₂ - d₁) * (1 + Real.log (c / (d₂ - d₁))) := by
  rcases eq_or_lt_of_le hd₁₂ with rfl | hlt
  · simp
  · set L : ℝ := d₂ - d₁
    have hL_pos : 0 < L := sub_pos.mpr hlt
    have hshift : ∫ u in d₁..d₂, Real.log (c / u) = ∫ u in 0..L, Real.log (c / (u + d₁)) := by
      have hd₁_eq : (0 : ℝ) + d₁ = d₁ := zero_add d₁
      have hL_eq : L + d₁ = d₂ := by dsimp only [L]; ring
      conv_lhs => rw [← hd₁_eq, ← hL_eq]
      exact (intervalIntegral.integral_comp_add_right (fun u => Real.log (c / u)) d₁).symm
    have hi1 : IntervalIntegrable (fun u => Real.log (c / (u + d₁))) volume 0 L := by
      have hi_sub : IntervalIntegrable (fun u => Real.log (u + d₁)) volume 0 L := by
        simpa [L, sub_self] using (intervalIntegrable_log' (a := d₁) (b := d₂)).comp_add_right d₁
      have hi_log : IntervalIntegrable (fun u => Real.log c - Real.log (u + d₁)) volume 0 L :=
        intervalIntegrable_const.sub hi_sub
      refine hi_log.congr_ae ?_
      change ∀ᵐ u ∂volume.restrict (uIoc 0 L), Real.log c - Real.log (u + d₁) = Real.log (c / (u + d₁))
      rw [MeasureTheory.ae_iff]
      refine measure_mono_null (fun u hu => ?_) (measure_singleton (-d₁))
      by_contra hne
      apply hu
      have hud : u + d₁ ≠ 0 := fun h0 => hne (show u = -d₁ by linarith)
      exact (Real.log_div hc.ne' hud).symm
    have hi2 : IntervalIntegrable (fun u => Real.log (c / u)) volume 0 L := by
      have hi_log : IntervalIntegrable (fun u => Real.log c - Real.log u) volume 0 L :=
        intervalIntegrable_const.sub intervalIntegrable_log'
      refine hi_log.congr_ae ?_
      change ∀ᵐ u ∂volume.restrict (uIoc 0 L), Real.log c - Real.log u = Real.log (c / u)
      rw [MeasureTheory.ae_iff]
      refine measure_mono_null (fun u hu => ?_) (measure_singleton (0 : ℝ))
      by_contra hne
      apply hu
      exact (Real.log_div hc.ne' hne).symm
    have hmono_int : ∫ u in 0..L, Real.log (c / (u + d₁)) ≤ ∫ u in 0..L, Real.log (c / u) := by
      refine intervalIntegral.integral_mono_ae_restrict hL_pos.le hi1 hi2 ?_
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      exact Real.log_le_log (div_pos hc (by linarith [hu.1, hd₁]))
        (div_le_div_of_nonneg_left hc.le hu.1 (by linarith))
    have heval_log : ∫ u in 0..L, Real.log (c / u) = L * (1 + Real.log (c / L)) := by
      have hcongr : ∫ u in 0..L, Real.log (c / u) = ∫ u in 0..L, (Real.log c - Real.log u) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [MeasureTheory.ae_iff]
        refine measure_mono_null (fun u hu => ?_) (measure_singleton (0 : ℝ))
        by_contra hne
        apply hu
        intro _
        exact Real.log_div hc.ne' hne
      rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log,
        zero_mul, sub_zero, add_zero, Real.log_div hc.ne' hL_pos.ne']
      ring
    linarith [hshift, hmono_int, heval_log]

private lemma posLog_abs_intervalIntegrable (c s a b : ℝ) (hc : 0 < c) :
    IntervalIntegrable (fun t : ℝ => max 0 (Real.log (c / |t - s|))) volume a b := by
  have hi_h : IntervalIntegrable (fun t : ℝ => max 0 (Real.log c - Real.log (t - s))) volume a b := by
    have hi_t : IntervalIntegrable (fun t => Real.log (t - s)) volume a b := by
      simpa [sub_add_cancel] using (intervalIntegrable_log' (a := a - s) (b := b - s)).comp_sub_right s
    have hi_sub : IntervalIntegrable (fun t : ℝ => Real.log c - Real.log (t - s)) volume a b :=
      intervalIntegrable_const.sub hi_t
    have hpos : IntervalIntegrable (fun t : ℝ => max (Real.log c - Real.log (t - s)) 0) volume a b :=
      ⟨hi_sub.1.pos_part, hi_sub.2.pos_part⟩
    simpa [max_comm] using hpos
  refine hi_h.congr_ae ?_
  change ∀ᵐ t ∂volume.restrict (uIoc a b),
    max 0 (Real.log c - Real.log (t - s)) = max 0 (Real.log (c / |t - s|))
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_singleton s)
  by_contra hne
  apply ht
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hne
  rw [Real.log_div hc.ne' (abs_ne_zero.mpr hts), Real.log_abs]

/-- **Tier-A Radius Averaging Bound:** For any `Y > 0` and any `s : ℝ`,
    `∫ t in Y..(2*Y), max 0 (log (4*Y / |t - s|)) ≤ Y * (1 + log 8)`. -/
theorem tierA_radius_averaging_integral {Y : ℝ} (hY : 0 < Y) (s : ℝ) :
    ∫ t in Y..(2 * Y), max 0 (Real.log (4 * Y / |t - s|)) ≤ Y * (1 + Real.log 8) := by
  have h4Y : 0 < 4 * Y := by positivity
  have hint : ∀ a b, IntervalIntegrable (fun t : ℝ => max 0 (Real.log (4 * Y / |t - s|))) volume a b :=
    fun a b => posLog_abs_intervalIntegrable (4 * Y) s a b h4Y
  set a₀ : ℝ := min (2 * Y) (max Y (s - 4 * Y))
  set b₀ : ℝ := max a₀ (min (2 * Y) (s + 4 * Y))
  have ha₀_lo : Y ≤ a₀ := le_min (by linarith) (le_max_left _ _)
  have ha₀_hi : a₀ ≤ 2 * Y := min_le_left _ _
  have hb₀_lo : a₀ ≤ b₀ := le_max_left _ _
  have hb₀_hi : b₀ ≤ 2 * Y := max_le ha₀_hi (min_le_left _ _)
  have hzero_left : ∫ t in Y..a₀, max 0 (Real.log (4 * Y / |t - s|)) = 0 := by
    rcases eq_or_lt_of_le ha₀_lo with ha₀_eq | ha₀_gt
    · rw [← ha₀_eq, intervalIntegral.integral_same]
    · have ha₀_le : a₀ ≤ s - 4 * Y := by
        have hmax : max Y (s - 4 * Y) = s - 4 * Y := by
          rcases max_choice Y (s - 4 * Y) with h | h
          · exfalso; dsimp only [a₀] at ha₀_gt; rw [h] at ha₀_gt
            exact absurd (min_le_right (2 * Y) Y) (not_le_of_gt ha₀_gt)
          · exact h
        dsimp only [a₀]; rw [hmax]; exact min_le_right _ _
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht_mem => ?_)
      rw [uIoc_of_le ha₀_lo] at ht_mem
      have hts : 4 * Y ≤ |t - s| := by
        have h1 : t ≤ s - 4 * Y := ht_mem.2.trans ha₀_le
        calc 4 * Y ≤ s - t := by linarith
          _ ≤ |s - t| := le_abs_self _
          _ = |t - s| := abs_sub_comm s t
      have hlog_np : Real.log (4 * Y / |t - s|) ≤ 0 :=
        Real.log_nonpos (div_nonneg h4Y.le (abs_nonneg _)) ((div_le_one (by linarith)).mpr hts)
      exact max_eq_left hlog_np
  have hzero_right : ∫ t in b₀..(2 * Y), max 0 (Real.log (4 * Y / |t - s|)) = 0 := by
    rcases eq_or_lt_of_le hb₀_hi with hb₀_eq | hb₀_lt
    · rw [hb₀_eq, intervalIntegral.integral_same]
    · have hb₀_ge : s + 4 * Y ≤ b₀ := by
        dsimp only [b₀] at hb₀_lt ⊢
        have hmin_lt : min (2 * Y) (s + 4 * Y) < 2 * Y :=
          lt_of_le_of_lt (le_max_right a₀ _) hb₀_lt
        have hmin_eq : min (2 * Y) (s + 4 * Y) = s + 4 * Y := by
          rcases min_choice (2 * Y) (s + 4 * Y) with h | h
          · exfalso; rw [h] at hmin_lt; exact lt_irrefl _ hmin_lt
          · exact h
        calc s + 4 * Y = min (2 * Y) (s + 4 * Y) := hmin_eq.symm
          _ ≤ max a₀ (min (2 * Y) (s + 4 * Y)) := le_max_right _ _
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht_mem => ?_)
      rw [uIoc_of_le hb₀_hi] at ht_mem
      have hts : 4 * Y ≤ |t - s| := by
        have h1 : s + 4 * Y ≤ t := hb₀_ge.trans ht_mem.1.le
        calc 4 * Y ≤ t - s := by linarith
          _ ≤ |t - s| := le_abs_self _
      have hlog_np : Real.log (4 * Y / |t - s|) ≤ 0 :=
        Real.log_nonpos (div_nonneg h4Y.le (abs_nonneg _)) ((div_le_one (by linarith)).mpr hts)
      exact max_eq_left hlog_np
  have hsplit1 : ∫ t in Y..(2 * Y), max 0 (Real.log (4 * Y / |t - s|)) =
      (∫ t in Y..a₀, max 0 (Real.log (4 * Y / |t - s|))) +
      (∫ t in a₀..b₀, max 0 (Real.log (4 * Y / |t - s|))) +
      (∫ t in b₀..(2 * Y), max 0 (Real.log (4 * Y / |t - s|))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint Y a₀) (hint a₀ b₀),
      intervalIntegral.integral_add_adjacent_intervals (hint Y b₀) (hint b₀ (2 * Y))]
  rw [hsplit1, hzero_left, hzero_right, zero_add, add_zero]
  rcases eq_or_lt_of_le hb₀_lo with ha₀_eq | hab_lt
  · rw [ha₀_eq, intervalIntegral.integral_same]; positivity
  · have ha₀_ge : s - 4 * Y ≤ a₀ := by
      have ha₀_lt2Y : a₀ < 2 * Y := lt_of_lt_of_le hab_lt hb₀_hi
      dsimp only [a₀] at ha₀_lt2Y ⊢
      have hmin_eq : min (2 * Y) (max Y (s - 4 * Y)) = max Y (s - 4 * Y) := by
        rcases min_choice (2 * Y) (max Y (s - 4 * Y)) with h | h
        · exfalso; rw [h] at ha₀_lt2Y; exact lt_irrefl _ ha₀_lt2Y
        · exact h
      rw [hmin_eq]; exact le_max_right _ _
    have hb₀_le : b₀ ≤ s + 4 * Y := by
      dsimp only [b₀] at hab_lt ⊢
      have hmax_eq : max a₀ (min (2 * Y) (s + 4 * Y)) = min (2 * Y) (s + 4 * Y) := by
        rcases max_choice a₀ (min (2 * Y) (s + 4 * Y)) with h | h
        · exfalso; rw [h] at hab_lt; exact lt_irrefl _ hab_lt
        · exact h
      rw [hmax_eq]; exact min_le_right _ _
    set s' : ℝ := max a₀ (min b₀ s)
    have hs'_lo : a₀ ≤ s' := le_max_left _ _
    have hs'_hi : s' ≤ b₀ := max_le hab_lt.le (min_le_left _ _)
    have hsplit2 : ∫ t in a₀..b₀, max 0 (Real.log (4 * Y / |t - s|)) =
        (∫ t in a₀..s', max 0 (Real.log (4 * Y / |t - s|))) +
        (∫ t in s'..b₀, max 0 (Real.log (4 * Y / |t - s|))) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint a₀ s') (hint s' b₀)).symm
    have hleft_le : ∫ t in a₀..s', max 0 (Real.log (4 * Y / |t - s|)) ≤
        (s' - a₀) * (1 + Real.log (4 * Y / (s' - a₀))) := by
      rcases eq_or_lt_of_le hs'_lo with h1_eq | h1_lt
      · rw [← h1_eq, intervalIntegral.integral_same]; simp
      · have hs'_le_s : s' ≤ s := by
          dsimp only [s'] at h1_lt ⊢
          rcases max_choice a₀ (min b₀ s) with h | h
          · exfalso; rw [h] at h1_lt; exact lt_irrefl _ h1_lt
          · rw [h]; exact min_le_right _ _
        have hcongr : ∫ t in a₀..s', max 0 (Real.log (4 * Y / |t - s|)) =
            ∫ u in (s - s')..(s - a₀), Real.log (4 * Y / u) := by
          have h1 : ∫ t in a₀..s', max 0 (Real.log (4 * Y / |t - s|)) =
              ∫ t in a₀..s', Real.log (4 * Y / (s - t)) := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [MeasureTheory.ae_iff]
            refine measure_mono_null (fun t ht => ?_) (measure_singleton s')
            by_contra hne
            apply ht
            intro ht_mem
            rw [uIoc_of_le hs'_lo] at ht_mem
            have hts_pos : 0 < s - t := sub_pos.mpr (lt_of_lt_of_le (lt_of_le_of_ne ht_mem.2 hne) hs'_le_s)
            have hle4 : s - t ≤ 4 * Y := by linarith [ht_mem.1]
            rw [abs_sub_comm, abs_of_pos hts_pos, max_eq_right (Real.log_nonneg ((one_le_div hts_pos).mpr hle4))]
          rw [h1, intervalIntegral.integral_comp_sub_left (fun u => Real.log (4 * Y / u)) s]
        rw [hcongr]
        have hres := log_div_interval_le h4Y (sub_nonneg.mpr hs'_le_s) (sub_le_sub_left hs'_lo s)
          (sub_le_iff_le_add.mpr (by linarith [ha₀_ge]))
        simpa [sub_sub_sub_cancel_left] using hres
    have hright_le : ∫ t in s'..b₀, max 0 (Real.log (4 * Y / |t - s|)) ≤
        (b₀ - s') * (1 + Real.log (4 * Y / (b₀ - s'))) := by
      rcases eq_or_lt_of_le hs'_hi with h2_eq | h2_lt
      · rw [h2_eq, intervalIntegral.integral_same]; simp
      · have hs_le_s' : s ≤ s' := by
          dsimp only [s'] at h2_lt ⊢
          have hmin_lt : min b₀ s < b₀ := lt_of_le_of_lt (le_max_right a₀ _) h2_lt
          have hmin_eq : min b₀ s = s := by
            rcases min_choice b₀ s with h | h
            · exfalso; rw [h] at hmin_lt; exact lt_irrefl _ hmin_lt
            · exact h
          calc s = min b₀ s := hmin_eq.symm
            _ ≤ max a₀ (min b₀ s) := le_max_right _ _
        have hcongr : ∫ t in s'..b₀, max 0 (Real.log (4 * Y / |t - s|)) =
            ∫ u in (s' - s)..(b₀ - s), Real.log (4 * Y / u) := by
          have h1 : ∫ t in s'..b₀, max 0 (Real.log (4 * Y / |t - s|)) =
              ∫ t in s'..b₀, Real.log (4 * Y / (t - s)) := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [MeasureTheory.ae_iff]
            refine measure_mono_null (fun t ht => ?_) (measure_singleton s')
            by_contra hne
            apply ht
            intro ht_mem
            rw [uIoc_of_le hs'_hi] at ht_mem
            have hts_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_lt hs_le_s' ht_mem.1)
            have hle4 : t - s ≤ 4 * Y := by linarith [ht_mem.2]
            rw [abs_of_pos hts_pos, max_eq_right (Real.log_nonneg ((one_le_div hts_pos).mpr hle4))]
          rw [h1, intervalIntegral.integral_comp_sub_right (fun u => Real.log (4 * Y / u)) s]
        rw [hcongr]
        have hres := log_div_interval_le h4Y (sub_nonneg.mpr hs_le_s') (sub_le_sub_right hs'_hi s)
          (sub_le_iff_le_add.mpr (by linarith [hb₀_le]))
        simpa [sub_sub_sub_cancel_right] using hres
    have hsum_L : (s' - a₀) + (b₀ - s') ≤ Y := by linarith
    rw [hsplit2]
    exact (add_le_add hleft_le hright_le).trans
      (one_add_log_sum_le hY (sub_nonneg.mpr hs'_lo) (sub_nonneg.mpr hs'_hi) hsum_L)

-- ============================================================================
-- SECTION 3: GOOD INTERIOR RADIUS & SUBPRODUCT BOUND `c₀ * (16 e)^{-B}`
-- ============================================================================

/-- **Good-Radius Existence (`tierA_exists_good_radius`):** Given `Y > 0`, finitely many moduli
    `‖ρ i‖` (`i : Fin M`), and subset `S_near : Finset (Fin M)`, there exists `R ∈ Ioo Y (2*Y)`
    avoiding every `‖ρ i‖` (`i : Fin M`) such that
    `∑ i ∈ S_near, max 0 (log (4*Y / |R - ‖ρ i‖|)) ≤ S_near.card * (1 + log 8)`. -/
theorem tierA_exists_good_radius {Y : ℝ} (hY : 0 < Y) {M : ℕ} (ρ : Fin M → ℂ)
    (S_near : Finset (Fin M)) :
    ∃ R ∈ Ioo Y (2 * Y), (∀ i : Fin M, ‖ρ i‖ ≠ R) ∧
      ∑ i ∈ S_near, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) ≤
        (S_near.card : ℝ) * (1 + Real.log 8) := by
  let normsSet : Set ℝ := Set.range (fun i : Fin M => ‖ρ i‖)
  have hnorms_fin : normsSet.Finite := Set.finite_range _
  let K : ℝ := (S_near.card : ℝ) * (1 + Real.log 8)
  let f : ℝ → ℝ := fun R => ∑ i ∈ S_near, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))
  have hf_int : IntervalIntegrable f volume Y (2 * Y) := by
    have hf_eq : f = ∑ i ∈ S_near, fun R => max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) := by
      ext R; simp [f]
    rw [hf_eq]
    exact IntervalIntegrable.sum S_near fun i _ => posLog_abs_intervalIntegrable (4 * Y) ‖ρ i‖ Y (2 * Y) (by positivity)
  have hf_int_le : ∫ R in Y..(2 * Y), f R ≤ K * Y := by
    have hsum_eq : ∫ R in Y..(2 * Y), f R =
        ∑ i ∈ S_near, ∫ R in Y..(2 * Y), max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) := by
      have hint_sum : ∀ (S : Finset (Fin M)),
          ∫ R in Y..(2 * Y), (∑ i ∈ S, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))) =
            ∑ i ∈ S, ∫ R in Y..(2 * Y), max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hia : IntervalIntegrable (fun R => max 0 (Real.log (4 * Y / |R - ‖ρ a‖|))) volume Y (2 * Y) :=
            posLog_abs_intervalIntegrable (4 * Y) ‖ρ a‖ Y (2 * Y) (by positivity)
          have his : IntervalIntegrable (fun R => ∑ i ∈ s, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))) volume Y (2 * Y) := by
            have hs_eq : (fun R => ∑ i ∈ s, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))) =
                ∑ i ∈ s, fun R => max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) := by ext R; simp
            rw [hs_eq]
            exact IntervalIntegrable.sum s fun i _ => posLog_abs_intervalIntegrable (4 * Y) ‖ρ i‖ Y (2 * Y) (by positivity)
          have hfun : (fun R => ∑ i ∈ insert a s, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))) =
              (fun R => max 0 (Real.log (4 * Y / |R - ‖ρ a‖|)) +
                ∑ i ∈ s, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))) := by
            ext R; exact Finset.sum_insert ha
          rw [hfun, Finset.sum_insert ha, intervalIntegral.integral_add hia his, ih]
      exact hint_sum S_near
    rw [hsum_eq]
    calc ∑ i ∈ S_near, ∫ R in Y..(2 * Y), max 0 (Real.log (4 * Y / |R - ‖ρ i‖|))
        ≤ ∑ _i ∈ S_near, (Y * (1 + Real.log 8)) :=
          Finset.sum_le_sum fun i _ => tierA_radius_averaging_integral hY ‖ρ i‖
      _ = K * Y := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [K]; ring
  by_contra! hbad
  have hbad' : ∀ R ∈ Ioo Y (2 * Y) \ normsSet, K < f R := fun R ⟨hR1, hR2⟩ =>
    hbad R hR1 (fun i hi => hR2 ⟨i, hi⟩)
  have hinf_good : (Ioo Y (2 * Y) \ normsSet).Nonempty :=
    ((Set.Ioo_infinite (by linarith : Y < 2 * Y)).sdiff hnorms_fin).nonempty
  obtain ⟨R₀, hR₀_mem⟩ := hinf_good
  have hopen : IsOpen (Ioo Y (2 * Y) \ normsSet) := isOpen_Ioo.sdiff hnorms_fin.isClosed
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen R₀ hR₀_mem
  have hpos_diff : 0 < ∫ R in Y..(2 * Y), (f R - K) := by
    have hfi : IntervalIntegrable (fun R => f R - K) volume Y (2 * Y) :=
      hf_int.sub intervalIntegrable_const
    refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_ hfi).mpr ⟨by linarith, ?_⟩
    · rw [uIoc_of_le (by linarith : Y ≤ 2 * Y)]
      change ∀ᵐ R ∂volume.restrict (Ioc Y (2 * Y)), 0 ≤ f R - K
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc, MeasureTheory.ae_iff]
      refine measure_mono_null (fun R hR => ?_) ((hnorms_fin.countable.insert (2 * Y)).measure_zero volume)
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hR
      obtain ⟨hR_ioc, hR_lt⟩ := hR
      have hR_oo : R ∈ Ioo Y (2 * Y) \ normsSet :=
        ⟨⟨hR_ioc.1, lt_of_le_of_ne hR_ioc.2 (fun h => hnot (Set.mem_insert_iff.mpr (Or.inl h)))⟩,
          fun hm => hnot (Set.mem_insert_iff.mpr (Or.inr hm))⟩
      linarith [hbad' R hR_oo]
    · have hball_sub : Metric.ball R₀ δ ⊆ Function.support (fun R => f R - K) ∩ Ioc Y (2 * Y) :=
        fun R hR =>
          have hmem := hδ_sub hR
          ⟨Function.mem_support.mpr (sub_ne_zero.mpr (hbad' R hmem).ne'), Ioo_subset_Ioc_self hmem.1⟩
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume R₀ hδ_pos) (measure_mono hball_sub)
  rw [intervalIntegral.integral_sub hf_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show (2 * Y - Y) = Y by ring, mul_comm Y K] at hpos_diff
  linarith

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self _ _)) (hle a (Finset.mem_insert_self _ _)))

private lemma finset_prod_le_prod_of_subset_of_one_le {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    have hind : ∀ (u : Finset ι), (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := fun u hu => by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a w ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hu a (Finset.mem_insert_self _ _))
          (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
    exact hind (t \ s) fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  have hnn : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  calc ∏ i ∈ s, f i ≤ (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i) := le_mul_of_one_le_left hnn h1
    _ = ∏ i ∈ (t \ s) ∪ s, f i := (Finset.prod_union Finset.sdiff_disjoint).symm
    _ = ∏ i ∈ t, f i := by rw [Finset.sdiff_union_of_subset hst]

private lemma cone_factor_lower_bound {ρ : ℂ} (hρ_ne : ρ ≠ 0) (hcone : ‖ρ‖ / 2 ≤ -ρ.re)
    {x : ℝ} (hx : 0 ≤ x) :
    1 + (x / 2) / ‖ρ‖ ≤ ‖1 - (x : ℂ) / ρ‖ := by
  have hns : Complex.normSq ρ = ‖ρ‖ ^ 2 := by rw [sq, Complex.norm_mul_self_eq_normSq]
  have hre_inv : (1 / ρ).re = ρ.re / ‖ρ‖ ^ 2 := by
    rw [one_div, Complex.inv_re, hns]
  have hre_neg : 1 / (2 * ‖ρ‖) ≤ -(1 / ρ).re := by
    rw [hre_inv, ← neg_div]
    have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hnorm_pos)]
    nlinarith
  have hnorm_sq : ‖1 - (x : ℂ) / ρ‖ ^ 2 =
      1 - 2 * x * (1 / ρ).re + x ^ 2 / ‖ρ‖ ^ 2 := by
    have hrew : 1 - (x : ℂ) / ρ = ((1 - x * (1 / ρ).re : ℝ) : ℂ) - ((x * (1 / ρ).im : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_mul_one_div]
      apply Complex.ext <;> simp
    rw [sq, Complex.norm_mul_self_eq_normSq, hrew, Complex.normSq_apply]
    have him2 : (1 / ρ).re ^ 2 + (1 / ρ).im ^ 2 = 1 / ‖ρ‖ ^ 2 := by
      have h1 : Complex.normSq (1 / ρ) = ‖1 / ρ‖ ^ 2 := by rw [sq, Complex.norm_mul_self_eq_normSq]
      rw [Complex.normSq_apply, ← sq, ← sq] at h1
      rw [h1, norm_div, norm_one, div_pow, one_pow]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
      add_zero, sub_self, zero_sub]
    calc (1 - x * (1 / ρ).re) * (1 - x * (1 / ρ).re) + (-(x * (1 / ρ).im)) * (-(x * (1 / ρ).im))
        = 1 - 2 * x * (1 / ρ).re + x ^ 2 * ((1 / ρ).re ^ 2 + (1 / ρ).im ^ 2) := by ring
      _ = 1 - 2 * x * (1 / ρ).re + x ^ 2 / ‖ρ‖ ^ 2 := by rw [him2]; ring
  have hsq_ge : (1 + (x / 2) / ‖ρ‖) ^ 2 ≤ ‖1 - (x : ℂ) / ρ‖ ^ 2 := by
    rw [hnorm_sq]
    have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
    have hcross : x / ‖ρ‖ ≤ -(2 * x * (1 / ρ).re) := by
      have h1 : x / (2 * ‖ρ‖) ≤ -(x * (1 / ρ).re) := by
        have := mul_le_mul_of_nonneg_left hre_neg hx
        linarith [show x * (1 / (2 * ‖ρ‖)) = x / (2 * ‖ρ‖) by ring]
      have h2 : 2 * (x / (2 * ‖ρ‖)) = x / ‖ρ‖ := by ring
      linarith
    have hquad : ((x / 2) / ‖ρ‖) ^ 2 ≤ x ^ 2 / ‖ρ‖ ^ 2 := by
      rw [div_pow, div_pow]; gcongr; nlinarith
    nlinarith [show (1 + (x / 2) / ‖ρ‖) ^ 2 = 1 + x / ‖ρ‖ + ((x / 2) / ‖ρ‖) ^ 2 by ring]
  exact le_of_sq_le_sq hsq_ge (norm_nonneg _)

/-- **Simultaneous Tier-A Circle Lower Bound (`tierA_subproduct_lower_bound`):**
    For a finite left-cone product `F_full(z) = c₀ * ∏ i : Fin M, (1 - z / ρ i)` (`0 < c₀`,
    `-Re(ρ i) ≥ ‖ρ i‖ / 2`) with `‖F_full (8 * Y)‖ ≤ c₀ * 2^B`, there exists `R ∈ Ioo Y (2*Y)`
    avoiding all `‖ρ i‖` such that EVERY subproduct `F_J(z) = c₀ * ∏ i ∈ J, (1 - z / ρ i)`
    satisfies `min_{|z|=R} ‖F_J z‖ ≥ c₀ * (16 * e)^{-B}`. -/
theorem tierA_subproduct_lower_bound {Y c₀ : ℝ} (hY : 0 < Y) (hc₀ : 0 < c₀) (B : ℕ)
    {M : ℕ} (ρ : Fin M → ℂ) (hρ_ne : ∀ i : Fin M, ρ i ≠ 0)
    (hcone : ∀ i : Fin M, ‖ρ i‖ / 2 ≤ -(ρ i).re)
    (hF8Y : ‖(c₀ : ℂ) * ∏ i : Fin M, (1 - ((8 * Y : ℝ) : ℂ) / ρ i)‖ ≤ c₀ * (2 : ℝ) ^ B) :
    ∃ R ∈ Ioo Y (2 * Y), (∀ i : Fin M, ‖ρ i‖ ≠ R) ∧
      ∀ (J : Finset (Fin M)) (z : ℂ), z ∈ Metric.sphere (0 : ℂ) R →
        c₀ * (16 * Real.exp 1) ^ (-(B : ℤ)) ≤ ‖(c₀ : ℂ) * ∏ i ∈ J, (1 - z / ρ i)‖ := by
  let S_near : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => ‖ρ i‖ ≤ 4 * Y)
  have h8Y_all : ∀ i : Fin M, 1 ≤ ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ := fun i => by
    have h := cone_factor_lower_bound (hρ_ne i) (hcone i) (by positivity : 0 ≤ 8 * Y)
    have hnn : 0 ≤ (8 * Y / 2) / ‖ρ i‖ := by positivity
    linarith
  have h8Y_near : ∀ i ∈ S_near, 2 ≤ ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ := fun i hi => by
    have hle : ‖ρ i‖ ≤ 4 * Y := (Finset.mem_filter.mp hi).2
    have h := cone_factor_lower_bound (hρ_ne i) (hcone i) (by positivity : 0 ≤ 8 * Y)
    have hge1 : 1 ≤ (8 * Y / 2) / ‖ρ i‖ :=
      (one_le_div (norm_pos_iff.mpr (hρ_ne i))).mpr (by linarith)
    linarith
  have hprod_8Y : ∏ i : Fin M, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ ≤ (2 : ℝ) ^ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀, norm_prod] at hF8Y
    exact (mul_le_mul_iff_of_pos_left hc₀).mp hF8Y
  have hnear_card : S_near.card ≤ B := by
    have h1 : (2 : ℝ) ^ S_near.card ≤ ∏ i ∈ S_near, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ := by
      calc (2 : ℝ) ^ S_near.card = ∏ _i ∈ S_near, (2 : ℝ) := by simp
        _ ≤ ∏ i ∈ S_near, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ :=
            finset_prod_le_prod_nonneg S_near _ _ (fun _ _ => by norm_num) h8Y_near
    have h2 : ∏ i ∈ S_near, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ ≤
        ∏ i : Fin M, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ :=
      finset_prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) _ fun i _ => h8Y_all i
    have hpow_le : (2 : ℝ) ^ S_near.card ≤ (2 : ℝ) ^ B := h1.trans (h2.trans hprod_8Y)
    by_contra! hgt
    have hpow_gt : (2 : ℝ) ^ B < (2 : ℝ) ^ S_near.card :=
      pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  obtain ⟨R, hR_mem, hR_ne, hR_sum⟩ := tierA_exists_good_radius hY ρ S_near
  refine ⟨R, hR_mem, hR_ne, fun J z hz => ?_⟩
  have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hR_pos : 0 < R := lt_trans hY hR_mem.1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ hc₀.le
  let J_near : Finset (Fin M) := J ∩ S_near
  let J_far : Finset (Fin M) := J \ S_near
  have hdisj : Disjoint J_near J_far := Finset.disjoint_left.mpr fun i hi1 hi2 =>
    (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
  have hunion : J_near ∪ J_far = J := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, J_near, J_far]
    tauto
  have hJ_split : ∏ i ∈ J, ‖1 - z / ρ i‖ =
      (∏ i ∈ J_near, ‖1 - z / ρ i‖) * (∏ i ∈ J_far, ‖1 - z / ρ i‖) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hnear_low : (8 * Real.exp 1) ^ (-(B : ℤ)) ≤ ∏ i ∈ J_near, ‖1 - z / ρ i‖ := by
    have hterm : ∀ i ∈ J_near, Real.exp (-(max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)))) ≤ ‖1 - z / ρ i‖ := by
      intro i hi
      have hi_near : ‖ρ i‖ ≤ 4 * Y := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      have hi_ne : ‖ρ i‖ ≠ R := hR_ne i
      have hdiff_pos : 0 < |R - ‖ρ i‖| := abs_pos.mpr (sub_ne_zero.mpr hi_ne.symm)
      have hfactor_ge : |R - ‖ρ i‖| / (4 * Y) ≤ ‖1 - z / ρ i‖ := by
        have h1 : 1 - z / ρ i = (ρ i - z) / ρ i := by field_simp [hρ_ne i]
        have h2 : |R - ‖ρ i‖| ≤ ‖ρ i - z‖ := by
          rw [abs_sub_comm, ← hz_norm, ← abs_norm]
          simpa using abs_norm_sub_norm_le (ρ i) z
        rw [h1, norm_div]
        exact div_le_div₀ (norm_nonneg _) h2 (norm_pos_iff.mpr (hρ_ne i)) hi_near
      by_cases hlog : 0 ≤ Real.log (4 * Y / |R - ‖ρ i‖|)
      · rw [max_eq_right hlog, Real.exp_neg, Real.exp_log (div_pos (by positivity) hdiff_pos), inv_div]
        exact hfactor_ge
      · have hle1 : 4 * Y / |R - ‖ρ i‖| ≤ 1 := by
          by_contra! hgt1
          exact hlog (Real.log_pos hgt1).le
        have hge1 : 1 ≤ |R - ‖ρ i‖| / (4 * Y) := by
          rw [one_le_div (by positivity : 0 < 4 * Y)]
          exact (div_le_one hdiff_pos).mp hle1
        rw [max_eq_left (not_le.mp hlog).le, neg_zero, Real.exp_zero]
        exact hge1.trans hfactor_ge
    have hprod_ge : Real.exp (-(∑ i ∈ J_near, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)))) ≤
        ∏ i ∈ J_near, ‖1 - z / ρ i‖ := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact finset_prod_le_prod_nonneg J_near _ _ (fun i _ => (Real.exp_pos _).le) hterm
    have hsum_le1 : ∑ i ∈ J_near, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) ≤
        ∑ i ∈ S_near, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ => le_max_left _ _
    have hsum_le2 : ∑ i ∈ S_near, max 0 (Real.log (4 * Y / |R - ‖ρ i‖|)) ≤
        (B : ℝ) * (1 + Real.log 8) := by
      refine hR_sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnear_card) ?_)
      have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_eq : (8 * Real.exp 1) ^ (-(B : ℤ)) = Real.exp (-((B : ℝ) * (1 + Real.log 8))) := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.exp_log (by positivity : 0 < 8 * Real.exp 1),
        ← Real.exp_mul, ← Real.exp_neg, Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      ring_nf
    rw [hexp_eq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hprod_ge
  have hfar_low : (2 : ℝ) ^ (-(B : ℤ)) ≤ ∏ i ∈ J_far, ‖1 - z / ρ i‖ := by
    have hterm : ∀ i ∈ J_far, (‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖)⁻¹ ≤ ‖1 - z / ρ i‖ := by
      intro i hi
      have hfar : 4 * Y < ‖ρ i‖ := lt_of_not_ge fun hle =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hnorm_pos : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ_ne i)
      let v : ℝ := R / ‖ρ i‖
      have hv_nonneg : 0 ≤ v := by positivity
      have hv_le : v ≤ 1 / 2 := (div_le_iff₀ hnorm_pos).mpr (by linarith [hR_mem.2])
      have h1 : 1 - v ≤ ‖1 - z / ρ i‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (z / ρ i)
        rw [norm_one, norm_div, hz_norm] at htri
        exact htri
      have h2 : (1 + 2 * v)⁻¹ ≤ 1 - v := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      have h3 : 1 + 2 * v ≤ ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ := by
        have hcone_i := cone_factor_lower_bound (hρ_ne i) (hcone i) (by positivity : 0 ≤ 8 * Y)
        have hv_eq : 2 * v = (2 * R) / ‖ρ i‖ := by dsimp only [v]; ring
        rw [hv_eq]
        have hnum : 2 * R ≤ 8 * Y / 2 := by linarith [hR_mem.2]
        exact (by gcongr : 1 + 2 * R / ‖ρ i‖ ≤ 1 + (8 * Y / 2) / ‖ρ i‖).trans hcone_i
      exact ((inv_anti₀ (by linarith) h3).trans h2).trans h1
    have hprod_ge : (∏ i ∈ J_far, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖)⁻¹ ≤ ∏ i ∈ J_far, ‖1 - z / ρ i‖ := by
      rw [← Finset.prod_inv_distrib]
      exact finset_prod_le_prod_nonneg J_far _ _ (fun i _ => by positivity) hterm
    have hsub_le : ∏ i ∈ J_far, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ ≤
        ∏ i : Fin M, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ :=
      finset_prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) _ fun i _ => h8Y_all i
    have hprod_pos : 0 < ∏ i ∈ J_far, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖ :=
      Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (h8Y_all i)
    have hinv_le : ((2 : ℝ) ^ B)⁻¹ ≤ (∏ i ∈ J_far, ‖1 - ((8 * Y : ℝ) : ℂ) / ρ i‖)⁻¹ :=
      inv_anti₀ hprod_pos (hsub_le.trans hprod_8Y)
    rw [← zpow_natCast, ← zpow_neg] at hinv_le
    exact hinv_le.trans hprod_ge
  have h16_eq : (16 * Real.exp 1) ^ (-(B : ℤ)) =
      (8 * Real.exp 1) ^ (-(B : ℤ)) * (2 : ℝ) ^ (-(B : ℤ)) := by
    rw [show (16 * Real.exp 1 : ℝ) = (8 * Real.exp 1) * 2 by ring, mul_zpow]
  rw [hJ_split, h16_eq]
  exact mul_le_mul hnear_low hfar_low (by positivity) (by positivity)

end

#print axioms thirty_two_mul_exp_lt_88
#print axioms tierA_exp_threshold_lt
#print axioms tierA_fallingWeight_poly_diff_le
#print axioms tierA_radius_averaging_integral
#print axioms tierA_exists_good_radius
#print axioms tierA_subproduct_lower_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.TierARadiusAveragingPrelims