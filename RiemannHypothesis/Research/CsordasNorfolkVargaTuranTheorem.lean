module

public import RiemannHypothesis.Research.PolyaLogDeriv4Decomposition

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition

@[expose] public section

-- ============================================================================
-- SECTION 1: FAST BINARY-SQUARING `exp` LADDER (ZERO HIGH-POWER `norm_num`)
-- ============================================================================

private theorem exp_one_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, one_pow] at h
  norm_num at h; linarith

private theorem exp_two_gt : (7389 / 1000 : ℝ) ≤ Real.exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [exp_one_gt]

private theorem exp_four_gt : (54597 / 1000 : ℝ) ≤ Real.exp 4 := by
  rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_gt]

private theorem exp_eight_gt : (29808 / 10 : ℝ) ≤ Real.exp 8 := by
  rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]; nlinarith [exp_four_gt]

private theorem exp_sixteen_ge : (8800000 : ℝ) ≤ Real.exp 16 := by
  rw [show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]; nlinarith [exp_eight_gt]

private theorem exp_twelve_ge : (10 : ℝ) ≤ Real.exp 12 := by
  rw [show (12 : ℝ) = 8 + 4 by norm_num, Real.exp_add]; nlinarith [exp_eight_gt, exp_four_gt]

private theorem mul3_ge {a b c A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hD : D ≤ A * B * C) : D ≤ a * b * c :=
  hD.trans (mul_le_mul (mul_le_mul ha hb hB (hA.trans ha)) hc hC (mul_nonneg (hA.trans ha) (hB.trans hb)))

private theorem exp_split3_ge {x₁ x₂ x₃ t A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h1 : A ≤ Real.exp x₁) (h2 : B ≤ Real.exp x₂) (h3 : C ≤ Real.exp x₃)
    (hD : D ≤ A * B * C) (hx : x₁ + x₂ + x₃ ≤ t) : D ≤ Real.exp t :=
  ((by rw [Real.exp_add, Real.exp_add]; exact mul3_ge hA hB hC h1 h2 h3 hD) : D ≤ Real.exp (x₁ + x₂ + x₃)).trans
    (Real.exp_le_exp.mpr hx)

private theorem exp_eleven_ge : (55000 : ℝ) ≤ Real.exp 11 :=
  exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_two_gt exp_one_gt.le (by norm_num) (by norm_num)

private theorem exp_box1_ge : (12000 : ℝ) ≤ Real.exp (3 * 3.1415) := by
  have hf : (1491 / 1000 : ℝ) ≤ Real.exp (2 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  exact exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_one_gt.le hf (by norm_num) (by norm_num)

private theorem exp_box2_ge : (17100 : ℝ) ≤ Real.exp (3 * 3.25) := by
  have hf : (2116 / 1000 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  exact exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_one_gt.le hf (by norm_num) (by norm_num)

private theorem exp_box3_ge : (26900 : ℝ) ≤ Real.exp (3 * 3.40) := by
  have hf : (12214 / 10000 : ℝ) ≤ Real.exp (1 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  exact exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_two_gt hf (by norm_num) (by norm_num)

private theorem exp_box4_ge : (49000 : ℝ) ≤ Real.exp (3 * 3.60) := by
  have hf : (2225 / 1000 : ℝ) ≤ Real.exp (4 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  exact exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_two_gt hf (by norm_num) (by norm_num)

private theorem exp_box5_ge : (103000 : ℝ) ≤ Real.exp (3 * 3.85) := by
  have hf : (1733 / 1000 : ℝ) ≤ Real.exp (11 / 20) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 20) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  have h11 : (59868 : ℝ) ≤ Real.exp 11 :=
    exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_two_gt exp_one_gt.le (by norm_num) (by norm_num)
  exact ((by norm_num : (103000 : ℝ) ≤ 59868 * (1733 / 1000)).trans
    (mul_le_mul h11 hf (by norm_num) (Real.exp_pos _).le)).trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num))

private theorem exp_box6_ge : (296000 : ℝ) ≤ Real.exp (3 * 4.20) := by
  have hf : (1822 / 1000 : ℝ) ≤ Real.exp (3 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  exact exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_four_gt hf (by norm_num) (by norm_num)

private theorem exp_box7_ge : (1320000 : ℝ) ≤ Real.exp (3 * 4.70) := by
  have hf : (11051 / 10000 : ℝ) ≤ Real.exp (1 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  have h14 : (1202500 : ℝ) ≤ Real.exp 14 :=
    exp_split3_ge (by norm_num) (by norm_num) (by norm_num) exp_eight_gt exp_four_gt exp_two_gt (by norm_num) (by norm_num)
  exact ((by norm_num : (1320000 : ℝ) ≤ 1202500 * (11051 / 10000)).trans
    (mul_le_mul h14 hf (by norm_num) (Real.exp_pos _).le)).trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num))

-- ============================================================================
-- SECTION 2: POLYNOMIAL POSITIVITY, SIGN ALTERNATION & UNIFORM TAIL BOUNDS
-- ============================================================================

/-- Uniform `Q_j(x) / y^{j+1}` positivity and upper bounds for ALL `u` with `polyaXVar u > 3.1415`. -/
private theorem qPoly_div_y_bounds {u : ℝ} (hx : (3.1415 : ℝ) < polyaXVar u) :
    0 < polyaQPoly 0 (polyaXVar u) / polyaYVar u ^ 1 ∧ polyaQPoly 0 (polyaXVar u) / polyaYVar u ^ 1 ≤ 1 ∧
    0 < polyaQPoly 1 (polyaXVar u) / polyaYVar u ^ 2 ∧ polyaQPoly 1 (polyaXVar u) / polyaYVar u ^ 2 ≤ 3 ∧
    0 < polyaQPoly 2 (polyaXVar u) / polyaYVar u ^ 3 ∧ polyaQPoly 2 (polyaXVar u) / polyaYVar u ^ 3 ≤ 14 ∧
    0 < polyaQPoly 3 (polyaXVar u) / polyaYVar u ^ 4 ∧ polyaQPoly 3 (polyaXVar u) / polyaYVar u ^ 4 ≤ 108 ∧
    0 < polyaQPoly 4 (polyaXVar u) / polyaYVar u ^ 5 ∧ polyaQPoly 4 (polyaXVar u) / polyaYVar u ^ 5 ≤ 1160 := by
  set x := polyaXVar u; set y := polyaYVar u
  have hy_gt : (1.6415 : ℝ) < y := by unfold y polyaYVar; linarith
  have hy_pos : 0 < y := by linarith
  have hxy : x = y + 3 / 2 := by unfold y polyaYVar; ring
  set v : ℝ := 1 / y
  have hv_pos : 0 < v := by positivity
  have hv_le : v ≤ 6092 / 10000 := by
    dsimp only [v]
    exact (one_div_le_one_div_of_le (by norm_num) hy_gt.le).trans (by norm_num)
  have hp1 : v ^ 1 ≤ (6092 / 10000 : ℝ) ^ 1 := pow_le_pow_left₀ hv_pos.le hv_le 1
  have hp2 : v ^ 2 ≤ (6092 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_le 2
  have hp3 : v ^ 3 ≤ (6092 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hv_pos.le hv_le 3
  have hp4 : v ^ 4 ≤ (6092 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ hv_pos.le hv_le 4
  have hp5 : v ^ 5 ≤ (6092 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ hv_pos.le hv_le 5
  have h0 : polyaQPoly 0 x / y ^ 1 = v := by simp only [polyaQPoly, v]; ring
  have h1 : polyaQPoly 1 x / y ^ 2 = 2 * v + 3 * v ^ 2 := by
    simp only [polyaQPoly, v]; rw [hxy]; field_simp [hy_pos.ne']
  have h2 : polyaQPoly 2 x / y ^ 3 = 4 * v + 18 * v ^ 2 + 18 * v ^ 3 := by
    simp only [polyaQPoly, v]; rw [hxy]; field_simp [hy_pos.ne']; ring
  have h3 : polyaQPoly 3 x / y ^ 4 = 8 * v + 84 * v ^ 2 + 216 * v ^ 3 + 162 * v ^ 4 := by
    simp only [polyaQPoly, v]; rw [hxy]; field_simp [hy_pos.ne']; ring
  have h4 : polyaQPoly 4 x / y ^ 5 = 16 * v + 360 * v ^ 2 + 1800 * v ^ 3 + 3240 * v ^ 4 + 1944 * v ^ 5 := by
    simp only [polyaQPoly, v]; rw [hxy]; field_simp [hy_pos.ne']; ring
  have hc2 : 2 * (6092 / 10000 : ℝ) + 3 * (6092 / 10000) ^ 2 ≤ 3 := by norm_num
  have hc3 : 4 * (6092 / 10000 : ℝ) + 18 * (6092 / 10000) ^ 2 + 18 * (6092 / 10000) ^ 3 ≤ 14 := by norm_num
  have hc4 : 8 * (6092 / 10000 : ℝ) + 84 * (6092 / 10000) ^ 2 + 216 * (6092 / 10000) ^ 3 +
      162 * (6092 / 10000) ^ 4 ≤ 108 := by norm_num
  have hc5 : 16 * (6092 / 10000 : ℝ) + 360 * (6092 / 10000) ^ 2 + 1800 * (6092 / 10000) ^ 3 +
      3240 * (6092 / 10000) ^ 4 + 1944 * (6092 / 10000) ^ 5 ≤ 1160 := by norm_num
  rw [h0, h1, h2, h3, h4]
  refine ⟨hv_pos, by linarith, by positivity, by linarith, by positivity, by linarith,
    by positivity, by linarith, by positivity, by linarith⟩

/-- Strict positivity and `(2z)^j` upper bounds on `polyaEPoly j z` for all `z ≥ 9`. -/
private theorem ePoly_pos_and_le {z : ℝ} (hz : 9 ≤ z) :
    (0 < polyaEPoly 0 z ∧ polyaEPoly 0 z ≤ 1) ∧
    (0 < polyaEPoly 1 z ∧ polyaEPoly 1 z ≤ 2 * z) ∧
    (0 < polyaEPoly 2 z ∧ polyaEPoly 2 z ≤ (2 * z) ^ 2) ∧
    (0 < polyaEPoly 3 z ∧ polyaEPoly 3 z ≤ (2 * z) ^ 3) ∧
    (0 < polyaEPoly 4 z ∧ polyaEPoly 4 z ≤ (2 * z) ^ 4) := by
  simp only [polyaEPoly]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith [sq_nonneg (z - 3)], by nlinarith⟩,
    ⟨by nlinarith [sq_nonneg (z - 6), sq_nonneg z], by nlinarith [sq_nonneg z]⟩⟩

private theorem abs_polyaQTerm_eq (j : ℕ) {u : ℝ} (hpos : 0 < polyaQPoly j (polyaXVar u) / polyaYVar u ^ (j + 1)) :
    |polyaQTerm j u| = polyaQPoly j (polyaXVar u) / polyaYVar u ^ (j + 1) := by
  unfold polyaQTerm
  rw [mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]

private theorem abs_polyaETerm_eq (j : ℕ) {a u : ℝ} (hpos : 0 < polyaEPoly j (a * polyaXVar u)) :
    |polyaETerm j a u| = polyaEPoly j (a * polyaXVar u) * Real.exp (-(a * polyaXVar u)) := by
  unfold polyaETerm
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos, abs_of_pos (Real.exp_pos _)]

private theorem polyaQTerm_bounds {u : ℝ} (hx : (3.1415 : ℝ) < polyaXVar u) :
    |polyaQTerm 0 u| ≤ 1 ∧ |polyaQTerm 1 u| ≤ 3 ∧ |polyaQTerm 2 u| ≤ 14 ∧
    |polyaQTerm 3 u| ≤ 108 ∧ |polyaQTerm 4 u| ≤ 1160 := by
  have hqb := qPoly_div_y_bounds hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_polyaQTerm_eq 0 hqb.1]; exact hqb.2.1
  · rw [abs_polyaQTerm_eq 1 hqb.2.2.1]; exact hqb.2.2.2.1
  · rw [abs_polyaQTerm_eq 2 hqb.2.2.2.2.1]; exact hqb.2.2.2.2.2.1
  · rw [abs_polyaQTerm_eq 3 hqb.2.2.2.2.2.2.1]; exact hqb.2.2.2.2.2.2.2.1
  · rw [abs_polyaQTerm_eq 4 hqb.2.2.2.2.2.2.2.2.1]; exact hqb.2.2.2.2.2.2.2.2.2

/-- Strict sign alternation of `polyaRSeries 0..4` on `u ≥ 0` ⇒
    `polyaLog1RDeriv4 u ≤ polyaRSeries 4 u + 12 * polyaRSeries 2 u * (polyaRSeries 1 u)^2`. -/
private theorem rSeries_signs_and_log1R_ub {u : ℝ} (hu : 0 ≤ u) :
    0 < polyaRSeries 0 u ∧ polyaRSeries 1 u ≤ 0 ∧ 0 ≤ polyaRSeries 2 u ∧
    polyaRSeries 3 u ≤ 0 ∧ 0 ≤ polyaRSeries 4 u ∧
    polyaLog1RDeriv4 u ≤ polyaRSeries 4 u + 12 * polyaRSeries 2 u * (polyaRSeries 1 u) ^ 2 := by
  have hu' : -(1 / 10 : ℝ) < u := by linarith
  have hx := (polyaXVar_ge_pi_d4 hu).1
  have hqb := qPoly_div_y_bounds hx
  have hq0 : 0 < polyaQTerm 0 u := by unfold polyaQTerm; rw [mul_div_assoc]; simpa using hqb.1
  have hq1 : polyaQTerm 1 u < 0 := by unfold polyaQTerm; rw [mul_div_assoc]; norm_num; exact hqb.2.2.1
  have hq2 : 0 < polyaQTerm 2 u := by unfold polyaQTerm; rw [mul_div_assoc]; norm_num; exact hqb.2.2.2.2.1
  have hq3 : polyaQTerm 3 u < 0 := by unfold polyaQTerm; rw [mul_div_assoc]; norm_num; exact hqb.2.2.2.2.2.2.1
  have hq4 : 0 < polyaQTerm 4 u := by unfold polyaQTerm; rw [mul_div_assoc]; norm_num; exact hqb.2.2.2.2.2.2.2.2.1
  have hterm_signs : ∀ k : ℕ,
      polyaRTerm 1 k u ≤ 0 ∧ 0 ≤ polyaRTerm 2 k u ∧ polyaRTerm 3 k u ≤ 0 ∧ 0 ≤ polyaRTerm 4 k u := fun k => by
    have ha := (polyaAShift_ge k).1
    have heb := ePoly_pos_and_le (show 9 ≤ polyaAShift k * polyaXVar u by nlinarith)
    have he0 : 0 < polyaETerm 0 (polyaAShift k) u := by unfold polyaETerm; norm_num; exact mul_pos heb.1.1 (Real.exp_pos _)
    have he1 : polyaETerm 1 (polyaAShift k) u < 0 := by unfold polyaETerm; norm_num; exact mul_pos heb.2.1.1 (Real.exp_pos _)
    have he2 : 0 < polyaETerm 2 (polyaAShift k) u := by unfold polyaETerm; norm_num; exact mul_pos heb.2.2.1.1 (Real.exp_pos _)
    have he3 : polyaETerm 3 (polyaAShift k) u < 0 := by unfold polyaETerm; norm_num; exact mul_pos heb.2.2.2.1.1 (Real.exp_pos _)
    have he4 : 0 < polyaETerm 4 (polyaAShift k) u := by unfold polyaETerm; norm_num; exact mul_pos heb.2.2.2.2.1 (Real.exp_pos _)
    have hc : 0 < (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 * polyaAShift k := by positivity
    have hm4 : 0 < ((k + 2 : ℕ) : ℝ) ^ 4 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [polyaRTerm]
      have hs : polyaQTerm 1 u * polyaETerm 0 (polyaAShift k) u + polyaQTerm 0 u * polyaETerm 1 (polyaAShift k) u < 0 :=
        by linarith only [mul_neg_of_neg_of_pos hq1 he0, mul_neg_of_pos_of_neg hq0 he1]
      linarith only [mul_neg_of_pos_of_neg hm4 he1, mul_neg_of_pos_of_neg hc hs]
    · simp only [polyaRTerm]
      have hs : 0 < polyaQTerm 2 u * polyaETerm 0 (polyaAShift k) u + 2 * polyaQTerm 1 u * polyaETerm 1 (polyaAShift k) u +
          polyaQTerm 0 u * polyaETerm 2 (polyaAShift k) u :=
        by linarith only [mul_pos hq2 he0, mul_pos_of_neg_of_neg hq1 he1, mul_pos hq0 he2]
      linarith only [mul_pos hm4 he2, mul_pos hc hs]
    · simp only [polyaRTerm]
      have hs : polyaQTerm 3 u * polyaETerm 0 (polyaAShift k) u + 3 * polyaQTerm 2 u * polyaETerm 1 (polyaAShift k) u +
          3 * polyaQTerm 1 u * polyaETerm 2 (polyaAShift k) u + polyaQTerm 0 u * polyaETerm 3 (polyaAShift k) u < 0 :=
        by linarith only [mul_neg_of_neg_of_pos hq3 he0, mul_neg_of_pos_of_neg hq2 he1, mul_neg_of_neg_of_pos hq1 he2, mul_neg_of_pos_of_neg hq0 he3]
      linarith only [mul_neg_of_pos_of_neg hm4 he3, mul_neg_of_pos_of_neg hc hs]
    · simp only [polyaRTerm]
      have hs : 0 < polyaQTerm 4 u * polyaETerm 0 (polyaAShift k) u + 4 * polyaQTerm 3 u * polyaETerm 1 (polyaAShift k) u +
          6 * polyaQTerm 2 u * polyaETerm 2 (polyaAShift k) u + 4 * polyaQTerm 1 u * polyaETerm 3 (polyaAShift k) u +
          polyaQTerm 0 u * polyaETerm 4 (polyaAShift k) u :=
        by linarith only [mul_pos hq4 he0, mul_pos_of_neg_of_neg hq3 he1, mul_pos hq2 he2, mul_pos_of_neg_of_neg hq1 he3, mul_pos hq0 he4]
      linarith only [mul_pos hm4 he4, mul_pos hc hs]
  have hR0 : 0 < polyaRSeries 0 u := (polyaKernelPhi_eq_term0_mul_one_add_R hu').2.1
  have hR1 : polyaRSeries 1 u ≤ 0 := tsum_nonpos fun k => (hterm_signs k).1
  have hR2 : 0 ≤ polyaRSeries 2 u := tsum_nonneg fun k => (hterm_signs k).2.1
  have hR3 : polyaRSeries 3 u ≤ 0 := tsum_nonpos fun k => (hterm_signs k).2.2.1
  have hR4 : 0 ≤ polyaRSeries 4 u := tsum_nonneg fun k => (hterm_signs k).2.2.2
  refine ⟨hR0, hR1, hR2, hR3, hR4, ?_⟩
  unfold polyaLog1RDeriv4
  have h1R : 1 ≤ 1 + polyaRSeries 0 u := by linarith
  have h_t1 : polyaRSeries 4 u / (1 + polyaRSeries 0 u) ≤ polyaRSeries 4 u := div_le_self hR4 h1R
  have h_t2 : 0 ≤ (4 * polyaRSeries 3 u * polyaRSeries 1 u + 3 * polyaRSeries 2 u ^ 2) /
      (1 + polyaRSeries 0 u) ^ 2 := div_nonneg (by nlinarith) (sq_nonneg _)
  have h_t3 : 12 * polyaRSeries 2 u * polyaRSeries 1 u ^ 2 / (1 + polyaRSeries 0 u) ^ 3 ≤
      12 * polyaRSeries 2 u * polyaRSeries 1 u ^ 2 := div_le_self (by positivity) (one_le_pow₀ h1R)
  have h_t4 : 0 ≤ 6 * polyaRSeries 1 u ^ 4 / (1 + polyaRSeries 0 u) ^ 4 := div_nonneg (by positivity) (by positivity)
  linarith

private theorem pow_mul_exp_neg_antitone (d : ℕ) {z₀ z : ℝ} (hd : (d : ℝ) ≤ z₀) (hle : z₀ ≤ z) :
    z ^ d * Real.exp (-z) ≤ z₀ ^ d * Real.exp (-z₀) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ d * Real.exp (-t)) (Set.Ici (d : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      ((continuous_pow d).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      (fun t _ => ((hasDerivAt_pow d t).mul ((hasDerivAt_id t).neg.exp)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have hder : HasDerivAt (fun x : ℝ => x ^ d * Real.exp (-x))
        ((d : ℝ) * t ^ (d - 1) * Real.exp (-t) + t ^ d * (Real.exp (-t) * -1)) t := by
      have h1 := (hasDerivAt_pow d t).mul ((hasDerivAt_id t).neg.exp)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    rw [hder.deriv]
    have ht_gt : (d : ℝ) < t := by simpa [interior_Ici] using ht
    cases d with
    | zero => simp; linarith [Real.exp_pos (-t)]
    | succ d =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      push_cast at ht_gt
      have ht0 : 0 ≤ t := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [this, ht_gt]
      have hp : 0 ≤ t ^ d * Real.exp (-t) := mul_nonneg (pow_nonneg ht0 d) (Real.exp_pos _).le
      have hfac : ((d : ℝ) + 1) * t ^ d * Real.exp (-t) + t ^ (d + 1) * (Real.exp (-t) * -1) =
          (((d : ℝ) + 1) - t) * (t ^ d * Real.exp (-t)) := by rw [pow_succ']; ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht_gt]) hp
  exact hanti hd (hd.trans hle) hle

private theorem abs_rTerm_triangle_le (m : ℝ) {a E S : ℝ} {e s : ℝ}
    (ha : 0 ≤ a) (he : |e| ≤ E) (hs : |s| ≤ S) :
    |m ^ 4 * e + (3 / 2 : ℝ) * m ^ 2 * a * s| ≤ m ^ 4 * E + (3 / 2 : ℝ) * m ^ 2 * a * S := by
  have hc : 0 ≤ (3 / 2 : ℝ) * m ^ 2 * a := by positivity
  calc |m ^ 4 * e + (3 / 2 : ℝ) * m ^ 2 * a * s|
      ≤ |m ^ 4 * e| + |(3 / 2 : ℝ) * m ^ 2 * a * s| := abs_add_le _ _
    _ = m ^ 4 * |e| + ((3 / 2 : ℝ) * m ^ 2 * a) * |s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m ^ 4), abs_of_nonneg hc]
    _ ≤ m ^ 4 * E + (3 / 2 : ℝ) * m ^ 2 * a * S :=
        add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left hs hc)

private theorem z0_poly_bounds {z0 : ℝ} (hz : 9 ≤ z0) :
    16 * (2 * z0) + 18 * (3 + 2 * z0) ≤ z0 ^ 3 ∧
    16 * (2 * z0) ^ 2 + 18 * (14 + 12 * z0 + (2 * z0) ^ 2) ≤ 3 * z0 ^ 4 :=
  ⟨by nlinarith [sq_nonneg (z0 - 9)], by nlinarith [sq_nonneg z0, sq_nonneg (z0 - 9)]⟩

private theorem rTerm_m3_pointwise_bounds {u : ℝ} (hx : (3.1415 : ℝ) < polyaXVar u) (k : ℕ) :
    polyaRTerm 4 (k + 1) u ≤ 11 * ((polyaAShift (k + 1) * polyaXVar u) ^ 6 * Real.exp (-(polyaAShift (k + 1) * polyaXVar u))) ∧
    |polyaRTerm 1 (k + 1) u| ≤ (polyaAShift (k + 1) * polyaXVar u) ^ 6 * Real.exp (-(polyaAShift (k + 1) * polyaXVar u)) ∧
    polyaRTerm 2 (k + 1) u ≤ 3 * ((polyaAShift (k + 1) * polyaXVar u) ^ 6 * Real.exp (-(polyaAShift (k + 1) * polyaXVar u))) := by
  have ⟨hq0, hq1, hq2, hq3, hq4⟩ := polyaQTerm_bounds hx
  set m : ℝ := ((k + 3 : ℕ) : ℝ); set a := polyaAShift (k + 1); set z := a * polyaXVar u
  have ha_eq : a = m ^ 2 - 1 := by unfold a polyaAShift m; push_cast; ring
  have ha8 : 8 ≤ a := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    have hexp : a = (k : ℝ) ^ 2 + 6 * (k : ℝ) + 8 := by unfold a polyaAShift; push_cast; ring
    linarith only [hk, hsq, hexp]
  have ha0 : 0 ≤ a := by linarith only [ha8]
  have hm2_le : m ^ 2 ≤ (9 / 8 : ℝ) * a := by linarith only [ha_eq, ha8]
  have hm4 : m ^ 4 ≤ 2 * a ^ 2 := by
    have h1 := mul_le_mul hm2_le hm2_le (sq_nonneg m) (by linarith only [ha8])
    have h2 : m ^ 4 = m ^ 2 * m ^ 2 := by ring
    have h3 : (9 / 8 : ℝ) * a * ((9 / 8 : ℝ) * a) = (81 / 64 : ℝ) * a ^ 2 := by ring
    have h4 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith only [h1, h2, h3, h4]
  have hm2a : (3 / 2 : ℝ) * m ^ 2 * a ≤ 2 * a ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm2_le ha0
    have h2 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith only [h1, h2]
  have hz25 : 25 ≤ z := by
    have h1 := mul_le_mul ha8 hx.le (by norm_num) ha0
    change 8 * 3.1415 ≤ z at h1; linarith only [h1]
  have hz0 : 0 ≤ z := by linarith only [hz25]
  have ha_le : a ≤ z / 3 := by
    have h1 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ polyaXVar u by linarith only [hx]) ha0
    change a * 3 ≤ z at h1; linarith only [h1]
  have ha2_le : a ^ 2 ≤ z ^ 2 / 9 := by
    have h1 := mul_le_mul ha_le ha_le ha0 (by linarith only [hz25])
    have h2 : a ^ 2 = a * a := sq a
    have h3 : z / 3 * (z / 3) = z ^ 2 / 9 := by ring
    linarith only [h1, h2, h3]
  have heb := ePoly_pos_and_le (show 9 ≤ z by linarith only [hz25])
  have hEx_pos : 0 < Real.exp (-z) := Real.exp_pos _
  have he0 : |polyaETerm 0 a u| ≤ Real.exp (-z) := by
    rw [abs_polyaETerm_eq 0 heb.1.1]
    exact (mul_le_mul_of_nonneg_right heb.1.2 hEx_pos.le).trans (by rw [one_mul])
  have he1 : |polyaETerm 1 a u| ≤ (2 * z) * Real.exp (-z) := by
    rw [abs_polyaETerm_eq 1 heb.2.1.1]; exact mul_le_mul_of_nonneg_right heb.2.1.2 hEx_pos.le
  have he2 : |polyaETerm 2 a u| ≤ (2 * z) ^ 2 * Real.exp (-z) := by
    rw [abs_polyaETerm_eq 2 heb.2.2.1.1]; exact mul_le_mul_of_nonneg_right heb.2.2.1.2 hEx_pos.le
  have he3 : |polyaETerm 3 a u| ≤ (2 * z) ^ 3 * Real.exp (-z) := by
    rw [abs_polyaETerm_eq 3 heb.2.2.2.1.1]; exact mul_le_mul_of_nonneg_right heb.2.2.2.1.2 hEx_pos.le
  have he4 : |polyaETerm 4 a u| ≤ (2 * z) ^ 4 * Real.exp (-z) := by
    rw [abs_polyaETerm_eq 4 heb.2.2.2.2.1]; exact mul_le_mul_of_nonneg_right heb.2.2.2.2.2 hEx_pos.le
  have hpow_z : ∀ j : ℕ, j ≤ 4 → (2 * z) ^ (4 - j) ≤ (2 * z) ^ 4 / (50 : ℝ) ^ j := fun j hj => by
    rw [le_div_iff₀ (pow_pos (by norm_num) j)]
    calc (2 * z) ^ (4 - j) * 50 ^ j ≤ (2 * z) ^ (4 - j) * (2 * z) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith only [hz25]) j) (by positivity)
      _ = (2 * z) ^ 4 := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hm_eq : ((k + 1 + 2 : ℕ) : ℝ) = m := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (le_abs_self _).trans ?_
    simp only [polyaRTerm]; rw [hm_eq]
    have hs : |polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u +
          6 * polyaQTerm 2 u * polyaETerm 2 a u + 4 * polyaQTerm 1 u * polyaETerm 3 a u +
          polyaQTerm 0 u * polyaETerm 4 a u| ≤ 2 * ((2 * z) ^ 4 * Real.exp (-z)) := by
      have ht0 : |polyaQTerm 4 u * polyaETerm 0 a u| ≤ 1160 * ((2 * z) ^ 4 / 50 ^ 4 * Real.exp (-z)) := by
        rw [abs_mul]; refine mul_le_mul hq4 (he0.trans ?_) (abs_nonneg _) (by norm_num)
        have hp := hpow_z 4 (by norm_num); simp only [Nat.sub_self, pow_zero] at hp
        simpa using mul_le_mul_of_nonneg_right hp hEx_pos.le
      have ht1 : |4 * polyaQTerm 3 u * polyaETerm 1 a u| ≤ 4 * 108 * ((2 * z) ^ 4 / 50 ^ 3 * Real.exp (-z)) := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_assoc]
        have hp := hpow_z 3 (by norm_num); simp only [show 4 - 3 = 1 by norm_num, pow_one] at hp
        exact mul_le_mul (by linarith only [hq3]) (he1.trans (mul_le_mul_of_nonneg_right hp hEx_pos.le)) (abs_nonneg _) (by norm_num)
      have ht2 : |6 * polyaQTerm 2 u * polyaETerm 2 a u| ≤ 6 * 14 * ((2 * z) ^ 4 / 50 ^ 2 * Real.exp (-z)) := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), ← mul_assoc]
        have hp := hpow_z 2 (by norm_num); simp only [show 4 - 2 = 2 by norm_num] at hp
        exact mul_le_mul (by linarith only [hq2]) (he2.trans (mul_le_mul_of_nonneg_right hp hEx_pos.le)) (abs_nonneg _) (by norm_num)
      have ht3 : |4 * polyaQTerm 1 u * polyaETerm 3 a u| ≤ 4 * 3 * ((2 * z) ^ 4 / 50 ^ 1 * Real.exp (-z)) := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_assoc]
        have hp := hpow_z 1 (by norm_num); simp only [show 4 - 1 = 3 by norm_num] at hp
        exact mul_le_mul (by linarith only [hq1]) (he3.trans (mul_le_mul_of_nonneg_right hp hEx_pos.le)) (abs_nonneg _) (by norm_num)
      have ht4 : |polyaQTerm 0 u * polyaETerm 4 a u| ≤ 1 * ((2 * z) ^ 4 * Real.exp (-z)) := by
        rw [abs_mul]; exact mul_le_mul hq0 he4 (abs_nonneg _) (by norm_num)
      have hposz : 0 ≤ (2 * z) ^ 4 * Real.exp (-z) := by positivity
      linarith only [ht0, ht1, ht2, ht3, ht4, hposz,
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u +
            6 * polyaQTerm 2 u * polyaETerm 2 a u + 4 * polyaQTerm 1 u * polyaETerm 3 a u)
          (polyaQTerm 0 u * polyaETerm 4 a u),
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u +
            6 * polyaQTerm 2 u * polyaETerm 2 a u) (4 * polyaQTerm 1 u * polyaETerm 3 a u),
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u)
          (6 * polyaQTerm 2 u * polyaETerm 2 a u),
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u) (4 * polyaQTerm 3 u * polyaETerm 1 a u)]
    have h1 := abs_rTerm_triangle_le m ha0 he4 hs
    have hposz : 0 ≤ (2 * z) ^ 4 * Real.exp (-z) := by positivity
    have h2a := mul_le_mul_of_nonneg_right hm4 hposz
    have h2b := mul_le_mul_of_nonneg_right hm2a (by linarith only [hposz] : 0 ≤ 2 * ((2 * z) ^ 4 * Real.exp (-z)))
    have h96 : 6 * a ^ 2 * (2 * z) ^ 4 ≤ 11 * z ^ 6 := by
      have hz6 : 0 ≤ z ^ 6 := pow_nonneg hz0 6
      calc 6 * a ^ 2 * (2 * z) ^ 4 ≤ 6 * (z ^ 2 / 9) * (2 * z) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (by norm_num)) (by positivity)
        _ = (32 / 3 : ℝ) * z ^ 6 := by ring
        _ ≤ 11 * z ^ 6 := by linarith only [hz6]
    have h96e := mul_le_mul_of_nonneg_right h96 hEx_pos.le
    linarith only [h1, h2a, h2b, h96e]
  · simp only [polyaRTerm]; rw [hm_eq]
    have hs : |polyaQTerm 1 u * polyaETerm 0 a u + polyaQTerm 0 u * polyaETerm 1 a u| ≤
        (2 * z + 3) * Real.exp (-z) := by
      have ht1 : |polyaQTerm 1 u * polyaETerm 0 a u| ≤ 3 * Real.exp (-z) := by
        rw [abs_mul]; exact mul_le_mul hq1 he0 (abs_nonneg _) (by norm_num)
      have ht2 : |polyaQTerm 0 u * polyaETerm 1 a u| ≤ 1 * ((2 * z) * Real.exp (-z)) := by
        rw [abs_mul]; exact mul_le_mul hq0 he1 (abs_nonneg _) (by norm_num)
      linarith only [ht1, ht2, abs_add_le (polyaQTerm 1 u * polyaETerm 0 a u) (polyaQTerm 0 u * polyaETerm 1 a u)]
    have h1 := abs_rTerm_triangle_le m ha0 he1 hs
    have hpoly : (2 * a ^ 2) * (2 * z) + (2 * a ^ 2) * (2 * z + 3) ≤ z ^ 6 := by
      have hlin : (2 * z) + (2 * z + 3) ≤ 5 * z := by linarith only [hz25]
      have hz3 : 2 * z ^ 3 ≤ z ^ 6 := by
        have h25 : (2 : ℝ) ≤ z ^ 3 := (by norm_num : (2 : ℝ) ≤ 25 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hz25 3)
        calc 2 * z ^ 3 ≤ z ^ 3 * z ^ 3 := mul_le_mul_of_nonneg_right h25 (pow_nonneg hz0 3)
          _ = z ^ 6 := by ring
      have hsub : (2 * a ^ 2) * (2 * z) + (2 * a ^ 2) * (2 * z + 3) ≤ (2 * (z ^ 2 / 9)) * (5 * z) := by
        calc (2 * a ^ 2) * (2 * z) + (2 * a ^ 2) * (2 * z + 3) = (2 * a ^ 2) * ((2 * z) + (2 * z + 3)) := by ring
          _ ≤ (2 * (z ^ 2 / 9)) * (5 * z) := mul_le_mul (by linarith only [ha2_le]) hlin (by linarith only [hz25]) (by positivity)
      have h3 : (2 * (z ^ 2 / 9)) * (5 * z) = (10 / 9 : ℝ) * z ^ 3 := by ring
      have hz3_nn : 0 ≤ z ^ 3 := pow_nonneg hz0 3
      linarith only [hsub, h3, hz3, hz3_nn]
    have h2a := mul_le_mul_of_nonneg_right hm4 (mul_nonneg (by linarith only [hz0] : 0 ≤ 2 * z) hEx_pos.le)
    have h2b := mul_le_mul_of_nonneg_right hm2a (mul_nonneg (by linarith only [hz0] : 0 ≤ 2 * z + 3) hEx_pos.le)
    have hpe := mul_le_mul_of_nonneg_right hpoly hEx_pos.le
    linarith only [h1, h2a, h2b, hpe]
  · refine (le_abs_self _).trans ?_
    simp only [polyaRTerm]; rw [hm_eq]
    have hs : |polyaQTerm 2 u * polyaETerm 0 a u + 2 * polyaQTerm 1 u * polyaETerm 1 a u +
          polyaQTerm 0 u * polyaETerm 2 a u| ≤ (4 * z ^ 2 + 12 * z + 14) * Real.exp (-z) := by
      have ht1 : |polyaQTerm 2 u * polyaETerm 0 a u| ≤ 14 * Real.exp (-z) := by
        rw [abs_mul]; exact mul_le_mul hq2 he0 (abs_nonneg _) (by norm_num)
      have ht2 : |2 * polyaQTerm 1 u * polyaETerm 1 a u| ≤ 6 * ((2 * z) * Real.exp (-z)) := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
        exact mul_le_mul (by linarith only [hq1]) he1 (abs_nonneg _) (by norm_num)
      have ht3 : |polyaQTerm 0 u * polyaETerm 2 a u| ≤ 1 * ((2 * z) ^ 2 * Real.exp (-z)) := by
        rw [abs_mul]; exact mul_le_mul hq0 he2 (abs_nonneg _) (by norm_num)
      linarith only [ht1, ht2, ht3,
        abs_add_le (polyaQTerm 2 u * polyaETerm 0 a u + 2 * polyaQTerm 1 u * polyaETerm 1 a u)
          (polyaQTerm 0 u * polyaETerm 2 a u),
        abs_add_le (polyaQTerm 2 u * polyaETerm 0 a u) (2 * polyaQTerm 1 u * polyaETerm 1 a u)]
    have h1 := abs_rTerm_triangle_le m ha0 he2 hs
    have hpoly : (2 * a ^ 2) * (2 * z) ^ 2 + (2 * a ^ 2) * (4 * z ^ 2 + 12 * z + 14) ≤ 3 * z ^ 6 := by
      have h25z : 25 * z ≤ z ^ 2 := by
        have := mul_le_mul_of_nonneg_right hz25 hz0; rw [← sq] at this; exact this
      have hq : (2 * z) ^ 2 + (4 * z ^ 2 + 12 * z + 14) ≤ 9 * z ^ 2 := by linarith only [h25z, hz25]
      have hz4 : z ^ 4 ≤ z ^ 6 := by
        have h1z : (1 : ℝ) ≤ z ^ 2 := one_le_pow₀ (by linarith only [hz25])
        calc z ^ 4 = z ^ 4 * 1 := (mul_one _).symm
          _ ≤ z ^ 4 * z ^ 2 := mul_le_mul_of_nonneg_left h1z (pow_nonneg hz0 4)
          _ = z ^ 6 := by ring
      have hsub : (2 * a ^ 2) * (2 * z) ^ 2 + (2 * a ^ 2) * (4 * z ^ 2 + 12 * z + 14) ≤ (2 * (z ^ 2 / 9)) * (9 * z ^ 2) := by
        calc _ = (2 * a ^ 2) * ((2 * z) ^ 2 + (4 * z ^ 2 + 12 * z + 14)) := by ring
          _ ≤ (2 * (z ^ 2 / 9)) * (9 * z ^ 2) := mul_le_mul (by linarith only [ha2_le]) hq (by positivity) (by positivity)
      have h3 : (2 * (z ^ 2 / 9)) * (9 * z ^ 2) = 2 * z ^ 4 := by ring
      have hz4_nn : 0 ≤ z ^ 4 := pow_nonneg hz0 4
      linarith only [hsub, h3, hz4, hz4_nn]
    have h2a := mul_le_mul_of_nonneg_right hm4 (mul_nonneg (by positivity : 0 ≤ (2 * z) ^ 2) hEx_pos.le)
    have h2b := mul_le_mul_of_nonneg_right hm2a (mul_nonneg (by positivity : 0 ≤ 4 * z ^ 2 + 12 * z + 14) hEx_pos.le)
    have hpe := mul_le_mul_of_nonneg_right hpoly hEx_pos.le
    linarith only [h1, h2a, h2b, hpe]

/-- Uniform `m ≥ 3` (`k ≥ 1`) tail bound AND `12 * R'' * (R')^2 ≤ 1` bound for ALL `u ≥ 0`. -/
private theorem tail_m3_and_quadratic_bounds {u : ℝ} (hu : 0 ≤ u) :
    (∑' k : ℕ, polyaRTerm 4 (k + 1) u) ≤ 1 ∧
    12 * polyaRSeries 2 u * (polyaRSeries 1 u) ^ 2 ≤ 1 := by
  have hu' : -(1 / 10 : ℝ) < u := by linarith
  have hx := (polyaXVar_ge_pi_d4 hu).1
  have ⟨hq0, hq1, hq2, _, _⟩ := polyaQTerm_bounds hx
  have hsum := (polyaRSeries_summable_and_hasDerivAt hu').1
  -- Step 1: Uniform `∑_{k≥0} z_{k+1}^6 exp(-z_{k+1}) ≤ 1 / 11` via `8 + 6k ≤ a_{k+1}` and `e^12 ≥ 10`
  have htail_z6_term : ∀ k : ℕ,
      let z := polyaAShift (k + 1) * polyaXVar u
      z ^ 6 * Real.exp (-z) ≤ (3 ^ 6 * (Nat.factorial 6 : ℝ)) *
        Real.exp (-16) * (Real.exp (-12)) ^ k := fun k => by
    dsimp only
    set z := polyaAShift (k + 1) * polyaXVar u
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ha_k : 8 + 6 * (k : ℝ) ≤ polyaAShift (k + 1) := by unfold polyaAShift; push_cast; nlinarith
    have hz_ge : 0 ≤ z := by dsimp only [z]; nlinarith
    have hsplit : Real.exp (-z) = Real.exp (-(z / 3)) * Real.exp (-(2 * z / 3)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(2 * z / 3)) ≤ Real.exp (-16) * (Real.exp (-12)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_; dsimp only [z]; nlinarith
    rw [hsplit, ← mul_assoc, mul_assoc (3 ^ 6 * (Nat.factorial 6 : ℝ))]
    exact mul_le_mul (pow_mul_exp_neg_third_le 6 hz_ge) hexp_le (Real.exp_pos _).le (by positivity)
  have hgeo12 : Summable (fun k : ℕ => (Real.exp (-12)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hgeo_val : ∑' k : ℕ, (Real.exp (-12)) ^ k ≤ 10 / 9 := by
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
    have h1 : Real.exp (-12) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 12) (by norm_num)]; linarith [exp_twelve_ge]
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hmaj : Summable (fun k : ℕ => (3 ^ 6 * (Nat.factorial 6 : ℝ) * Real.exp (-16)) * (Real.exp (-12)) ^ k) :=
    hgeo12.mul_left _
  have hsum_z6 : Summable (fun k : ℕ => (polyaAShift (k + 1) * polyaXVar u) ^ 6 *
      Real.exp (-(polyaAShift (k + 1) * polyaXVar u))) :=
    Summable.of_nonneg_of_le (fun k => by have := (polyaAShift_ge (k + 1)).1; positivity) htail_z6_term hmaj
  have htail_z6 : ∑' k : ℕ, (polyaAShift (k + 1) * polyaXVar u) ^ 6 *
      Real.exp (-(polyaAShift (k + 1) * polyaXVar u)) ≤ 1 / 11 := by
    refine (Summable.tsum_le_tsum htail_z6_term hsum_z6 hmaj).trans ?_
    rw [tsum_mul_left]
    have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    have he16_ub : Real.exp (-16) ≤ 1 / 8800000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 16) (by norm_num)]; linarith [exp_sixteen_ge]
    rw [hfac6]
    calc 3 ^ 6 * 720 * Real.exp (-16) * ∑' k : ℕ, Real.exp (-12) ^ k
        ≤ 3 ^ 6 * 720 * (1 / 8800000) * (10 / 9) := by gcongr
      _ ≤ 1 / 11 := by norm_num
  have hm3_point := fun k => rTerm_m3_pointwise_bounds hx k
  -- Result 1: `∑' k, polyaRTerm 4 (k + 1) u ≤ 1`
  have hm3_r4 : ∑' k : ℕ, polyaRTerm 4 (k + 1) u ≤ 1 := by
    have h1 := Summable.tsum_le_tsum (fun k => (hm3_point k).1)
      ((summable_nat_add_iff 1).mpr (hsum 4)) (hsum_z6.mul_left 11)
    rw [tsum_mul_left] at h1; linarith
  -- Result 2: `m = 2` (`k = 0`) bounds `|r_0'| ≤ 1/10`, `r_0'' ≤ 2` ⇒ `12 * R'' * (R')^2 ≤ 1`
  set z0 := 3 * polyaXVar u
  have ha0 : polyaAShift 0 = 3 := by unfold polyaAShift; norm_num
  have hz0_ge : 3 * 3.1415 ≤ z0 := by dsimp only [z0]; linarith
  have heb0 := ePoly_pos_and_le (show 9 ≤ z0 by linarith)
  have he0_0 : |polyaETerm 0 3 u| ≤ Real.exp (-z0) := by
    rw [abs_polyaETerm_eq 0 heb0.1.1]
    exact (mul_le_mul_of_nonneg_right heb0.1.2 (Real.exp_pos _).le).trans (by rw [one_mul])
  have he1_0 : |polyaETerm 1 3 u| ≤ (2 * z0) * Real.exp (-z0) := by
    rw [abs_polyaETerm_eq 1 heb0.2.1.1]; exact mul_le_mul_of_nonneg_right heb0.2.1.2 (Real.exp_pos _).le
  have he2_0 : |polyaETerm 2 3 u| ≤ (2 * z0) ^ 2 * Real.exp (-z0) := by
    rw [abs_polyaETerm_eq 2 heb0.2.2.1.1]; exact mul_le_mul_of_nonneg_right heb0.2.2.1.2 (Real.exp_pos _).le
  have hm2_r1 : |polyaRTerm 1 0 u| ≤ 1 / 10 := by
    have hbound : |polyaRTerm 1 0 u| ≤ z0 ^ 3 * Real.exp (-z0) := by
      simp only [polyaRTerm]; rw [ha0]
      have hs : |polyaQTerm 1 u * polyaETerm 0 3 u + polyaQTerm 0 u * polyaETerm 1 3 u| ≤
          (3 + 2 * z0) * Real.exp (-z0) := by
        have ht1 : |polyaQTerm 1 u * polyaETerm 0 3 u| ≤ 3 * Real.exp (-z0) := by
          rw [abs_mul]; exact mul_le_mul hq1 he0_0 (abs_nonneg _) (by norm_num)
        have ht2 : |polyaQTerm 0 u * polyaETerm 1 3 u| ≤ 1 * ((2 * z0) * Real.exp (-z0)) := by
          rw [abs_mul]; exact mul_le_mul hq0 he1_0 (abs_nonneg _) (by norm_num)
        linarith [abs_add_le (polyaQTerm 1 u * polyaETerm 0 3 u) (polyaQTerm 0 u * polyaETerm 1 3 u)]
      have h1 := abs_rTerm_triangle_le ((0 + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) ≤ 3) he1_0 hs
      have hpoly := (z0_poly_bounds (show 9 ≤ z0 by linarith)).1
      have hnorm : ((0 + 2 : ℕ) : ℝ) ^ 4 = 16 ∧ (3 / 2 : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ 2 * 3 = 18 := by norm_num
      rw [hnorm.1, hnorm.2] at h1
      have hpe := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-z0)).le
      linarith only [h1, hpe]
    refine hbound.trans ((pow_mul_exp_neg_antitone 3 (by norm_num) hz0_ge).trans ?_)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (3 * 3.1415 : ℝ) ^ 3 ≤ (1 / 10 : ℝ) * 12000 := by norm_num
      _ ≤ (1 / 10 : ℝ) * Real.exp (3 * 3.1415) := mul_le_mul_of_nonneg_left exp_box1_ge (by norm_num)
  have hm2_r2 : polyaRTerm 2 0 u ≤ 2 := by
    have hbound : polyaRTerm 2 0 u ≤ 3 * z0 ^ 4 * Real.exp (-z0) := by
      refine (le_abs_self _).trans ?_
      simp only [polyaRTerm]; rw [ha0]
      have hs : |polyaQTerm 2 u * polyaETerm 0 3 u + 2 * polyaQTerm 1 u * polyaETerm 1 3 u +
            polyaQTerm 0 u * polyaETerm 2 3 u| ≤ (14 + 12 * z0 + (2 * z0) ^ 2) * Real.exp (-z0) := by
        have ht1 : |polyaQTerm 2 u * polyaETerm 0 3 u| ≤ 14 * Real.exp (-z0) := by
          rw [abs_mul]; exact mul_le_mul hq2 he0_0 (abs_nonneg _) (by norm_num)
        have ht2 : |2 * polyaQTerm 1 u * polyaETerm 1 3 u| ≤ 6 * ((2 * z0) * Real.exp (-z0)) := by
          rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
          exact mul_le_mul (by linarith) he1_0 (abs_nonneg _) (by norm_num)
        have ht3 : |polyaQTerm 0 u * polyaETerm 2 3 u| ≤ 1 * ((2 * z0) ^ 2 * Real.exp (-z0)) := by
          rw [abs_mul]; exact mul_le_mul hq0 he2_0 (abs_nonneg _) (by norm_num)
        linarith [abs_add_le (polyaQTerm 2 u * polyaETerm 0 3 u + 2 * polyaQTerm 1 u * polyaETerm 1 3 u)
            (polyaQTerm 0 u * polyaETerm 2 3 u),
          abs_add_le (polyaQTerm 2 u * polyaETerm 0 3 u) (2 * polyaQTerm 1 u * polyaETerm 1 3 u)]
      have h1 := abs_rTerm_triangle_le ((0 + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) ≤ 3) he2_0 hs
      have hpoly := (z0_poly_bounds (show 9 ≤ z0 by linarith)).2
      have hnorm : ((0 + 2 : ℕ) : ℝ) ^ 4 = 16 ∧ (3 / 2 : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ 2 * 3 = 18 := by norm_num
      rw [hnorm.1, hnorm.2] at h1
      have hpe := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-z0)).le
      linarith only [h1, hpe]
    refine hbound.trans ?_
    have hmul : 3 * z0 ^ 4 * Real.exp (-z0) ≤ 3 * ((3 * 3.1415) ^ 4 * Real.exp (-(3 * 3.1415))) := by
      linarith [pow_mul_exp_neg_antitone 4 (by norm_num) hz0_ge]
    refine hmul.trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
    calc 3 * (3 * 3.1415 : ℝ) ^ 4 ≤ 2 * 12000 := by norm_num
      _ ≤ 2 * Real.exp (3 * 3.1415) := mul_le_mul_of_nonneg_left exp_box1_ge (by norm_num)
  have hR1_ub : |polyaRSeries 1 u| ≤ 1 / 10 + 1 / 11 := by
    unfold polyaRSeries; rw [(hsum 1).tsum_eq_zero_add]
    refine (abs_add_le _ _).trans (add_le_add hm2_r1 ?_)
    have h1 := (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr (hsum 1)).norm).trans
      (Summable.tsum_le_tsum (fun k => (hm3_point k).2.1) ((summable_nat_add_iff 1).mpr (hsum 1)).norm hsum_z6)
    simpa [Real.norm_eq_abs] using h1.trans htail_z6
  have hR2_ub : polyaRSeries 2 u ≤ 2 + 3 / 11 := by
    unfold polyaRSeries; rw [(hsum 2).tsum_eq_zero_add]
    have h1 := Summable.tsum_le_tsum (fun k => (hm3_point k).2.2)
      ((summable_nat_add_iff 1).mpr (hsum 2)) (hsum_z6.mul_left 3)
    rw [tsum_mul_left] at h1; linarith
  have hsq : polyaRSeries 1 u ^ 2 ≤ (1 / 10 + 1 / 11 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR1_ub 2
  refine ⟨hm3_r4, ?_⟩
  calc 12 * polyaRSeries 2 u * polyaRSeries 1 u ^ 2
      ≤ (12 * (2 + 3 / 11)) * (1 / 10 + 1 / 11) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
    _ ≤ 1 := by norm_num

-- ============================================================================
-- SECTION 3: MONOTONE-BOX VERIFIER & GLOBAL `L''''(u) ≤ 0` FOR ALL `u ≥ 0`
-- ============================================================================

private theorem polyaRTerm_4_0_eq (u : ℝ) :
    polyaRTerm 4 0 u =
      (16 * polyaEPoly 4 (3 * polyaXVar u) + 18 * (
        polyaQPoly 4 (polyaXVar u) / polyaYVar u ^ 5 * polyaEPoly 0 (3 * polyaXVar u) +
        4 * (polyaQPoly 3 (polyaXVar u) / polyaYVar u ^ 4) * polyaEPoly 1 (3 * polyaXVar u) +
        6 * (polyaQPoly 2 (polyaXVar u) / polyaYVar u ^ 3) * polyaEPoly 2 (3 * polyaXVar u) +
        4 * (polyaQPoly 1 (polyaXVar u) / polyaYVar u ^ 2) * polyaEPoly 3 (3 * polyaXVar u) +
        (polyaQPoly 0 (polyaXVar u) / polyaYVar u ^ 1) * polyaEPoly 4 (3 * polyaXVar u))) *
      Real.exp (-(3 * polyaXVar u)) := by
  simp only [polyaRTerm, polyaQTerm, polyaETerm]
  have ha0 : polyaAShift 0 = 3 := by unfold polyaAShift; norm_num
  have h2 : ((0 + 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [ha0, h2]; ring

private theorem polyaQPoly_nonneg_and_mono {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) (j : ℕ) :
    0 ≤ polyaQPoly j x₁ ∧ 0 ≤ polyaQPoly j x₂ ∧ polyaQPoly j x₁ ≤ polyaQPoly j x₂ := by
  have hx₂ : 0 ≤ x₂ := hx₁.trans hle
  have hp2 := pow_le_pow_left₀ hx₁ hle 2
  have hp3 := pow_le_pow_left₀ hx₁ hle 3
  have hp4 := pow_le_pow_left₀ hx₁ hle 4
  match j with
  | 0 => simp only [polyaQPoly]; exact ⟨by norm_num, by norm_num, le_refl _⟩
  | 1 => simp only [polyaQPoly]; exact ⟨by positivity, by positivity, by linarith⟩
  | 2 => simp only [polyaQPoly]; exact ⟨by positivity, by positivity, by linarith⟩
  | 3 => simp only [polyaQPoly]; exact ⟨by positivity, by positivity, by linarith⟩
  | _ + 4 => simp only [polyaQPoly]; exact ⟨by positivity, by positivity, by linarith⟩

private theorem ePoly_mono_on_ge_nine {z zhi : ℝ} (hz : 9 ≤ z) (hzhi : z ≤ zhi) :
    polyaEPoly 0 z ≤ polyaEPoly 0 zhi ∧ polyaEPoly 1 z ≤ polyaEPoly 1 zhi ∧
    polyaEPoly 2 z ≤ polyaEPoly 2 zhi ∧ polyaEPoly 3 z ≤ polyaEPoly 3 zhi ∧
    polyaEPoly 4 z ≤ polyaEPoly 4 zhi := by
  simp only [polyaEPoly]
  refine ⟨le_refl _, by linarith, by nlinarith, ?_, ?_⟩
  · have hd3 : (8 * zhi ^ 3 - 24 * zhi ^ 2 + 8 * zhi) - (8 * z ^ 3 - 24 * z ^ 2 + 8 * z) =
        (zhi - z) * (8 * (zhi ^ 2 + zhi * z + z ^ 2) - 24 * (zhi + z) + 8) := by ring
    have hf3 : 0 ≤ 8 * (zhi ^ 2 + zhi * z + z ^ 2) - 24 * (zhi + z) + 8 := by nlinarith
    linarith [mul_nonneg (by linarith : 0 ≤ zhi - z) hf3]
  · have hd4 : (16 * zhi ^ 4 - 96 * zhi ^ 3 + 112 * zhi ^ 2 - 16 * zhi) -
        (16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z) =
        (zhi - z) * (16 * (zhi ^ 3 + zhi ^ 2 * z + zhi * z ^ 2 + z ^ 3) -
          96 * (zhi ^ 2 + zhi * z + z ^ 2) + 112 * (zhi + z) - 16) := by ring
    have hf4 : 0 ≤ 16 * (zhi ^ 3 + zhi ^ 2 * z + zhi * z ^ 2 + z ^ 3) -
        96 * (zhi ^ 2 + zhi * z + z ^ 2) + 112 * (zhi + z) - 16 := by
      have h1 : 0 ≤ zhi ^ 2 * (zhi - 6) := by nlinarith
      have h2 : 0 ≤ zhi ^ 2 * (z - 6) := by nlinarith
      have h3 : 0 ≤ zhi * z * (z - 6) := by nlinarith
      have h4 : 0 ≤ z ^ 2 * (z - 6) := by nlinarith
      nlinarith
    linarith [mul_nonneg (by linarith : 0 ≤ zhi - z) hf4]

/-- Monotone-box verifier for `polyaRTerm 4 0 u + 2 ≤ -polyaL1Deriv4 u` on `[xlo, xhi]`. -/
private theorem r0_box_check {u xlo xhi C : ℝ}
    (hxlo : (3.1415 : ℝ) ≤ xlo) (hlo : xlo ≤ polyaXVar u) (hhi : polyaXVar u ≤ xhi)
    (hC_pos : 0 < C) (heC_lo : C ≤ Real.exp (3 * xlo))
    (hmargin :
      (16 * polyaEPoly 4 (3 * xhi) + 18 * (
        polyaQPoly 4 xhi / (xlo - 3 / 2) ^ 5 * polyaEPoly 0 (3 * xhi) +
        4 * (polyaQPoly 3 xhi / (xlo - 3 / 2) ^ 4) * polyaEPoly 1 (3 * xhi) +
        6 * (polyaQPoly 2 xhi / (xlo - 3 / 2) ^ 3) * polyaEPoly 2 (3 * xhi) +
        4 * (polyaQPoly 1 xhi / (xlo - 3 / 2) ^ 2) * polyaEPoly 3 (3 * xhi) +
        (polyaQPoly 0 xhi / (xlo - 3 / 2) ^ 1) * polyaEPoly 4 (3 * xhi))) / C + 2 ≤
      16 * xlo + 24 / (xhi - 3 / 2) + 252 / (xhi - 3 / 2) ^ 2 +
        648 / (xhi - 3 / 2) ^ 3 + 486 / (xhi - 3 / 2) ^ 4) :
    polyaRTerm 4 0 u + 2 ≤ -polyaL1Deriv4 u := by
  set x := polyaXVar u; set y := polyaYVar u
  have hx_pos : 0 ≤ x := by linarith only [hxlo, hlo]
  have hy_eq : y = x - 3 / 2 := rfl
  have hylo_pos : 0 < xlo - 3 / 2 := by linarith only [hxlo]
  have hy_ge : xlo - 3 / 2 ≤ y := by linarith only [hy_eq, hlo]
  have hy_le : y ≤ xhi - 3 / 2 := by linarith only [hy_eq, hhi]
  have hy_pos : 0 < y := by linarith only [hylo_pos, hy_ge]
  have hL_eq : -polyaL1Deriv4 u = 16 * x + 24 / y + 252 / y ^ 2 + 648 / y ^ 3 + 486 / y ^ 4 := by
    unfold polyaL1Deriv4
    have hx_eq : x = y + 3 / 2 := by linarith only [hy_eq]
    change -(-16 * x - 24 * x * (x ^ 2 + 6 * x + 9 / 4) / y ^ 4) = _
    rw [hx_eq]; field_simp [hy_pos.ne']; ring
  have hL_lb : 16 * xlo + 24 / (xhi - 3 / 2) + 252 / (xhi - 3 / 2) ^ 2 +
      648 / (xhi - 3 / 2) ^ 3 + 486 / (xhi - 3 / 2) ^ 4 ≤ -polyaL1Deriv4 u := by
    rw [hL_eq]
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 24) hy_pos hy_le
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 252) (pow_pos hy_pos 2) (pow_le_pow_left₀ hy_pos.le hy_le 2)
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 648) (pow_pos hy_pos 3) (pow_le_pow_left₀ hy_pos.le hy_le 3)
    have h4 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 486) (pow_pos hy_pos 4) (pow_le_pow_left₀ hy_pos.le hy_le 4)
    linarith only [hlo, h1, h2, h3, h4]
  have heC : Real.exp (-(3 * x)) ≤ 1 / C := by
    have h1 : C ≤ Real.exp (3 * x) := heC_lo.trans (Real.exp_le_exp.mpr (by linarith only [hlo]))
    rw [Real.exp_neg, one_div]; exact inv_anti₀ hC_pos h1
  set z := 3 * x; set zhi := 3 * xhi
  have hz_ge : 9 ≤ z := by dsimp only [z]; linarith only [hxlo, hlo]
  have he_inc := ePoly_mono_on_ge_nine hz_ge (show z ≤ zhi by dsimp only [z, zhi]; linarith only [hhi])
  have hq_inc : ∀ j : ℕ, polyaQPoly j x / y ^ (j + 1) ≤ polyaQPoly j xhi / (xlo - 3 / 2) ^ (j + 1) := fun j =>
    div_le_div₀ (polyaQPoly_nonneg_and_mono hx_pos hhi j).2.1 (polyaQPoly_nonneg_and_mono hx_pos hhi j).2.2
      (pow_pos hylo_pos _) (pow_le_pow_left₀ hylo_pos.le hy_ge _)
  have heb := ePoly_pos_and_le hz_ge
  have hq_nn_x : ∀ j : ℕ, 0 ≤ polyaQPoly j x / y ^ (j + 1) := fun j =>
    div_nonneg (polyaQPoly_nonneg_and_mono hx_pos hhi j).1 (pow_nonneg hy_pos.le _)
  have hpref_le :
      16 * polyaEPoly 4 z + 18 * (
        polyaQPoly 4 x / y ^ 5 * polyaEPoly 0 z + 4 * (polyaQPoly 3 x / y ^ 4) * polyaEPoly 1 z +
        6 * (polyaQPoly 2 x / y ^ 3) * polyaEPoly 2 z + 4 * (polyaQPoly 1 x / y ^ 2) * polyaEPoly 3 z +
        (polyaQPoly 0 x / y ^ 1) * polyaEPoly 4 z) ≤
      16 * polyaEPoly 4 zhi + 18 * (
        polyaQPoly 4 xhi / (xlo - 3 / 2) ^ 5 * polyaEPoly 0 zhi +
        4 * (polyaQPoly 3 xhi / (xlo - 3 / 2) ^ 4) * polyaEPoly 1 zhi +
        6 * (polyaQPoly 2 xhi / (xlo - 3 / 2) ^ 3) * polyaEPoly 2 zhi +
        4 * (polyaQPoly 1 xhi / (xlo - 3 / 2) ^ 2) * polyaEPoly 3 zhi +
        (polyaQPoly 0 xhi / (xlo - 3 / 2) ^ 1) * polyaEPoly 4 zhi) := by
    have ht4 := mul_le_mul (hq_inc 4) he_inc.1 heb.1.1.le ((hq_nn_x 4).trans (hq_inc 4))
    have ht3 := mul_le_mul (hq_inc 3) he_inc.2.1 heb.2.1.1.le ((hq_nn_x 3).trans (hq_inc 3))
    have ht2 := mul_le_mul (hq_inc 2) he_inc.2.2.1 heb.2.2.1.1.le ((hq_nn_x 2).trans (hq_inc 2))
    have ht1 := mul_le_mul (hq_inc 1) he_inc.2.2.2.1 heb.2.2.2.1.1.le ((hq_nn_x 1).trans (hq_inc 1))
    have ht0 := mul_le_mul (hq_inc 0) he_inc.2.2.2.2 heb.2.2.2.2.1.le ((hq_nn_x 0).trans (hq_inc 0))
    have h4e := he_inc.2.2.2.2
    linarith only [ht4, ht3, ht2, ht1, ht0, h4e]
  have hpref_nn : 0 ≤ 16 * polyaEPoly 4 zhi + 18 * (
        polyaQPoly 4 xhi / (xlo - 3 / 2) ^ 5 * polyaEPoly 0 zhi +
        4 * (polyaQPoly 3 xhi / (xlo - 3 / 2) ^ 4) * polyaEPoly 1 zhi +
        6 * (polyaQPoly 2 xhi / (xlo - 3 / 2) ^ 3) * polyaEPoly 2 zhi +
        4 * (polyaQPoly 1 xhi / (xlo - 3 / 2) ^ 2) * polyaEPoly 3 zhi +
        (polyaQPoly 0 xhi / (xlo - 3 / 2) ^ 1) * polyaEPoly 4 zhi) := by
    have h0 := mul_nonneg (hq_nn_x 4) heb.1.1.le
    have h1 := mul_nonneg (hq_nn_x 3) heb.2.1.1.le
    have h2 := mul_nonneg (hq_nn_x 2) heb.2.2.1.1.le
    have h3 := mul_nonneg (hq_nn_x 1) heb.2.2.2.1.1.le
    have h4 := mul_nonneg (hq_nn_x 0) heb.2.2.2.2.1.le
    linarith only [h0, h1, h2, h3, h4, heb.2.2.2.2.1, hpref_le]
  have hr0_ub : polyaRTerm 4 0 u ≤
      (16 * polyaEPoly 4 zhi + 18 * (
        polyaQPoly 4 xhi / (xlo - 3 / 2) ^ 5 * polyaEPoly 0 zhi +
        4 * (polyaQPoly 3 xhi / (xlo - 3 / 2) ^ 4) * polyaEPoly 1 zhi +
        6 * (polyaQPoly 2 xhi / (xlo - 3 / 2) ^ 3) * polyaEPoly 2 zhi +
        4 * (polyaQPoly 1 xhi / (xlo - 3 / 2) ^ 2) * polyaEPoly 3 zhi +
        (polyaQPoly 0 xhi / (xlo - 3 / 2) ^ 1) * polyaEPoly 4 zhi)) / C := by
    rw [polyaRTerm_4_0_eq u]
    have h1 := mul_le_mul hpref_le heC (Real.exp_pos _).le hpref_nn
    rwa [mul_one_div] at h1
  linarith only [hL_lb, hr0_ub, hmargin]

/-- **`GRH4b.1` (Global Strict 4th-Order Log-Concavity):** `L''''(u) ≤ 0` for EVERY `u ≥ 0`. -/
private theorem logPhi_deriv4_nonpos {u : ℝ} (hu : 0 ≤ u) :
    polyaL1Deriv4 u + polyaLog1RDeriv4 u ≤ 0 := by
  have hu' : -(1 / 10 : ℝ) < u := by linarith
  have hlog_ub := (rSeries_signs_and_log1R_ub hu).2.2.2.2.2
  have ⟨hm3, hquad⟩ := tail_m3_and_quadratic_bounds hu
  have hR4_split : polyaRSeries 4 u = polyaRTerm 4 0 u + ∑' k : ℕ, polyaRTerm 4 (k + 1) u :=
    ((polyaRSeries_summable_and_hasDerivAt hu').1 4).tsum_eq_zero_add
  have hr0_main : polyaRTerm 4 0 u + 2 ≤ -polyaL1Deriv4 u := by
    have hx_gt := (polyaXVar_ge_pi_d4 hu).1
    by_cases h1 : polyaXVar u ≤ 3.25
    · exact r0_box_check (xlo := 3.1415) (xhi := 3.25) (C := 12000)
        (le_refl _) hx_gt.le h1 (by norm_num) exp_box1_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
    · by_cases h2 : polyaXVar u ≤ 3.40
      · exact r0_box_check (xlo := 3.25) (xhi := 3.40) (C := 17100)
          (by norm_num) (le_of_not_ge h1) h2 (by norm_num) exp_box2_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
      · by_cases h3 : polyaXVar u ≤ 3.60
        · exact r0_box_check (xlo := 3.40) (xhi := 3.60) (C := 26900)
            (by norm_num) (le_of_not_ge h2) h3 (by norm_num) exp_box3_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
        · by_cases h4 : polyaXVar u ≤ 3.85
          · exact r0_box_check (xlo := 3.60) (xhi := 3.85) (C := 49000)
              (by norm_num) (le_of_not_ge h3) h4 (by norm_num) exp_box4_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
          · by_cases h5 : polyaXVar u ≤ 4.20
            · exact r0_box_check (xlo := 3.85) (xhi := 4.20) (C := 103000)
                (by norm_num) (le_of_not_ge h4) h5 (by norm_num) exp_box5_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
            · by_cases h6 : polyaXVar u ≤ 4.70
              · exact r0_box_check (xlo := 4.20) (xhi := 4.70) (C := 296000)
                  (by norm_num) (le_of_not_ge h5) h6 (by norm_num) exp_box6_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
              · by_cases h7 : polyaXVar u ≤ 5.5
                · exact r0_box_check (xlo := 4.70) (xhi := 5.5) (C := 1320000)
                    (by norm_num) (le_of_not_ge h6) h7 (by norm_num) exp_box7_ge (by simp only [polyaEPoly, polyaQPoly]; norm_num)
                · -- Tail `x ≥ 5.5`: `|L1''''| ≥ 16x ≥ 88`, while `r_0'''' ≤ 114048 * 22 / 55000 < 46 < 86`
                  have hx55 : (5.5 : ℝ) ≤ polyaXVar u := le_of_not_ge h7
                  set x := polyaXVar u; set y := polyaYVar u; set z := 3 * x
                  have hqb := qPoly_div_y_bounds hx_gt
                  have heb := ePoly_pos_and_le (show 9 ≤ z by linarith)
                  have hL_lb : 88 ≤ -polyaL1Deriv4 u := by
                    unfold polyaL1Deriv4
                    have hy_pos : 0 < y := by unfold y polyaYVar; linarith
                    have hpos : 0 ≤ 24 * x * (x ^ 2 + 6 * x + 9 / 4) / y ^ 4 := by positivity
                    linarith
                  have hpow_z : ∀ j : ℕ, j ≤ 4 → (2 * z) ^ (4 - j) ≤ (2 * z) ^ 4 / (10 : ℝ) ^ j := fun j hj => by
                    rw [le_div_iff₀ (pow_pos (by norm_num) j)]
                    calc (2 * z) ^ (4 - j) * 10 ^ j ≤ (2 * z) ^ (4 - j) * (2 * z) ^ j :=
                          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) j) (by positivity)
                      _ = (2 * z) ^ 4 := by rw [← pow_add, Nat.sub_add_cancel hj]
                  have hpref : 16 * polyaEPoly 4 z + 18 * (
                        polyaQPoly 4 x / y ^ 5 * polyaEPoly 0 z + 4 * (polyaQPoly 3 x / y ^ 4) * polyaEPoly 1 z +
                        6 * (polyaQPoly 2 x / y ^ 3) * polyaEPoly 2 z + 4 * (polyaQPoly 1 x / y ^ 2) * polyaEPoly 3 z +
                        (polyaQPoly 0 x / y ^ 1) * polyaEPoly 4 z) ≤ 114048 * x ^ 4 := by
                    have ht4 : polyaQPoly 4 x / y ^ 5 * polyaEPoly 0 z ≤ 1160 * ((2 * z) ^ 4 / 10 ^ 4) := by
                      have hp := hpow_z 4 (by norm_num); simp only [Nat.sub_self, pow_zero] at hp
                      exact mul_le_mul hqb.2.2.2.2.2.2.2.2.2 (heb.1.2.trans hp) heb.1.1.le (by norm_num)
                    have ht3 : 4 * (polyaQPoly 3 x / y ^ 4) * polyaEPoly 1 z ≤ 4 * 108 * ((2 * z) ^ 4 / 10 ^ 3) := by
                      have hp := hpow_z 3 (by norm_num); simp only [show 4 - 3 = 1 by norm_num, pow_one] at hp
                      exact mul_le_mul (by linarith [hqb.2.2.2.2.2.2.2.1]) (heb.2.1.2.trans hp) heb.2.1.1.le (by norm_num)
                    have ht2 : 6 * (polyaQPoly 2 x / y ^ 3) * polyaEPoly 2 z ≤ 6 * 14 * ((2 * z) ^ 4 / 10 ^ 2) := by
                      have hp := hpow_z 2 (by norm_num); simp only [show 4 - 2 = 2 by norm_num] at hp
                      exact mul_le_mul (by linarith [hqb.2.2.2.2.2.1]) (heb.2.2.1.2.trans hp) heb.2.2.1.1.le (by norm_num)
                    have ht1 : 4 * (polyaQPoly 1 x / y ^ 2) * polyaEPoly 3 z ≤ 4 * 3 * ((2 * z) ^ 4 / 10 ^ 1) := by
                      have hp := hpow_z 1 (by norm_num); simp only [show 4 - 1 = 3 by norm_num] at hp
                      exact mul_le_mul (by linarith [hqb.2.2.2.1]) (heb.2.2.2.1.2.trans hp) heb.2.2.2.1.1.le (by norm_num)
                    have ht0 : polyaQPoly 0 x / y ^ 1 * polyaEPoly 4 z ≤ 1 * (2 * z) ^ 4 :=
                      mul_le_mul hqb.2.1 heb.2.2.2.2.2 heb.2.2.2.2.1.le (by norm_num)
                    have h2z4 : (2 * z) ^ 4 = 1296 * x ^ 4 := by dsimp only [z]; ring
                    have hx4_nn : 0 ≤ x ^ 4 := by positivity
                    have he4 := heb.2.2.2.2.2
                    nlinarith
                  have hx4e : x ^ 4 * Real.exp (-x) ≤ 22 := by
                    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 6
                    have hm := Finset.single_le_sum (f := fun j => x ^ j / (Nat.factorial j : ℝ))
                      (fun j _ => div_nonneg (pow_nonneg (by linarith) j) (Nat.cast_nonneg _))
                      (Finset.mem_range.mpr (by norm_num : 5 < 6))
                    have h5 : x ^ 5 / 120 ≤ Real.exp x := by
                      have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
                      rw [← hfac5]; exact hm.trans hs
                    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
                    have hx4 : 0 ≤ x ^ 4 := by positivity
                    nlinarith [show x ^ 5 = x * x ^ 4 by rw [pow_succ']]
                  have he2x : Real.exp (-(2 * x)) ≤ 1 / 55000 := by
                    have h11 : (55000 : ℝ) ≤ Real.exp (2 * x) :=
                      exp_eleven_ge.trans (Real.exp_le_exp.mpr (by linarith))
                    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h11
                  have hsplit_e : Real.exp (-z) = Real.exp (-x) * Real.exp (-(2 * x)) := by
                    rw [← Real.exp_add]; congr 1; dsimp only [z]; ring
                  have hr0_lt : polyaRTerm 4 0 u ≤ 46 := by
                    rw [polyaRTerm_4_0_eq u]
                    calc _ ≤ (114048 * x ^ 4) * Real.exp (-z) := mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
                      _ = (114048 * (x ^ 4 * Real.exp (-x))) * Real.exp (-(2 * x)) := by rw [hsplit_e]; ring
                      _ ≤ (114048 * 22) * (1 / 55000) :=
                          mul_le_mul (mul_le_mul_of_nonneg_left hx4e (by norm_num)) he2x (Real.exp_pos _).le (by norm_num)
                      _ ≤ 46 := by norm_num
                  linarith
  linarith

-- ============================================================================
-- SECTION 4: RADIAL LOG-SLOPE MONOTONICITY & MAIN CSORDAS–NORFOLK–VARGA THEOREM
-- ============================================================================

/-- **`GRH4b.2`:** The radial log-slope `F(u) = -polyaKernelPhiDeriv u / (u * polyaKernelPhi u)`
    is monotone non-decreasing on `(0, ∞)`. -/
theorem polyaKernelPhi_radial_logSlope_monotone :
    MonotoneOn (fun u : ℝ => -polyaKernelPhiDeriv u / (u * polyaKernelPhi u)) (Set.Ioi 0) := by
  let L : ℝ → ℝ := fun u => Real.log (polyaKernelPhi u)
  have hL_d1 : ∀ u : ℝ, HasDerivAt L (polyaKernelPhiDeriv u / polyaKernelPhi u) u := fun u =>
    (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u).log (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).ne'
  have hchain : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (deriv L) (iteratedDeriv 2 L u) u ∧
      HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u ∧
      HasDerivAt (iteratedDeriv 3 L) (polyaL1Deriv4 u + polyaLog1RDeriv4 u) u := fun u hu =>
    hasDerivAt_log_polyaKernelPhi_chain (by linarith [Set.mem_Ici.mp hu])
  have hL3_anti : AntitoneOn (iteratedDeriv 3 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u hu).2.2.continuousAt)
      (fun u hu => (hchain u (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hu))).2.2.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u hu0).2.2.deriv]; exact logPhi_deriv4_nonpos hu0
  have hL3_nonpos : ∀ u ∈ Set.Ici (0 : ℝ), iteratedDeriv 3 L u ≤ 0 := fun u hu =>
    (hL3_anti (le_refl (0 : ℝ)) hu hu).trans_eq polyaKernelPhi_pos_even_and_zero_derivs.2.2.2.2.2
  have hL2_anti : AntitoneOn (iteratedDeriv 2 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u hu).2.1.continuousAt)
      (fun u hu => (hchain u (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hu))).2.1.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u hu0).2.1.deriv]; exact hL3_nonpos u hu0
  have huL2_le_L1 : ∀ u ∈ Set.Ioi (0 : ℝ), u * iteratedDeriv 2 L u ≤ deriv L u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv L) (iteratedDeriv 2 L) hu_pos
      (continuousOn_of_forall_continuousAt fun t ht => (hchain t ht.1).1.continuousAt)
      (fun t ht => (hchain t ht.1.le).1)
    rw [polyaKernelPhi_pos_even_and_zero_derivs.2.2.2.2.1, sub_zero, sub_zero] at hξ_eq
    have hanti : iteratedDeriv 2 L u ≤ iteratedDeriv 2 L ξ := hL2_anti hξ_mem.1.le hu_pos.le hξ_mem.2.le
    rw [hξ_eq] at hanti
    have hmul := mul_le_mul_of_nonneg_left hanti hu_pos.le
    rw [mul_div_cancel₀ _ hu_pos.ne'] at hmul
    exact hmul
  have hF_eq : (fun u : ℝ => -polyaKernelPhiDeriv u / (u * polyaKernelPhi u)) =
      fun u : ℝ => -(deriv L u) / u := by
    ext u; rw [(hL_d1 u).deriv]; ring
  rw [hF_eq]
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(deriv L t) / t) ((deriv L u - u * iteratedDeriv 2 L u) / u ^ 2) u := fun u hu => by
    refine ((hchain u (Set.mem_Ioi.mp hu).le).1.neg.div (hasDerivAt_id u) (Set.mem_Ioi.mp hu).ne').congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (continuousOn_of_forall_continuousAt fun u hu => (hF_deriv u hu).continuousAt)
    (fun u hu => (hF_deriv u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  have hu_pos : u ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hu
  rw [(hF_deriv u hu_pos).deriv]; exact div_nonneg (by linarith [huL2_le_L1 u hu_pos]) (sq_nonneg u)

/-- **`GRH4b.3` (MAIN UNCONDITIONAL THEOREM — Csordas–Norfolk–Varga 1986, Wired to `#122` & `#123`):**
    For EVERY `n : ℕ`, the exact Pólya–Jensen coefficient sequence `xiPolyaJensenGamma` of `#122`'s
    `completedXiAbsorber` is strictly positive, satisfies Turán's log-concavity inequality
    `γ_n * γ_{n+2} ≤ γ_{n+1}^2`, and renders `#123`'s degree-2 Jensen polynomial `jensenPoly γ 2 n`
    unconditionally hyperbolic (all real roots)! -/
theorem csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    0 < xiPolyaJensenGamma n ∧
    xiPolyaJensenGamma n * xiPolyaJensenGamma (n + 2) ≤ xiPolyaJensenGamma (n + 1) ^ 2 ∧
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 2 n) :=
  turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone
    (fun u _ => polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
    (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 0).continuousAt.continuousWithinAt
    (fun u _ => polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u)
    (fun k => (polyaKernelPhi_integrable_and_tendsto (2 * k)).1)
    (fun k => (polyaKernelPhi_integrable_and_tendsto (2 * k + 1)).2.1)
    (fun k => (polyaKernelPhi_integrable_and_tendsto (2 * k + 1)).2.2.1)
    polyaKernelPhi_radial_logSlope_monotone n

end

#print axioms polyaKernelPhi_radial_logSlope_monotone
#print axioms csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
