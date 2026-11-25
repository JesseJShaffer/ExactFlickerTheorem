module

public import RiemannHypothesis.Research.RealQuadDedekindBesselKernelBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindMainLogHelpers

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers

@[expose] public section

/-!
# `GRH25.2a` — Real Quadratic Dedekind Main Bessel Log-Derivative Engine

Factored module providing `realQuadZ`, `realQuadMainTerm`, `realQuadTailTerm`,
`realQuadTailSeries`, `realQuadB0/B1/B2`, `exp_neg_bounds`, `realQuadZ_bounds`,
`main_L0_derivs`, and `realQuadMainTerm_log_derivs` (`z ≥ 36` rational sandwiches).
-/

/-- Half-scale Bessel argument `z(w) = 2 π e^{2w} / √D`. -/
noncomputable def realQuadZ (D : ℕ) (w : ℝ) : ℝ :=
  2 * Real.pi * Real.exp (2 * w) / Real.sqrt (D : ℝ)

/-- Main `k = 1` profile of `realQuadDedekindHalfKernel D χZ w`, namely `4 e^w F₀(z(w))`. -/
noncomputable def realQuadMainTerm (D : ℕ) (w : ℝ) : ℝ :=
  4 * Real.exp w * besselKernelF0 (realQuadZ D w)

/-- `j`-th `w`-derivative (`j ∈ {0, 1, 2}`) of the `(k + 2)`-th Bessel tail term. -/
noncomputable def realQuadTailTerm (D : ℕ) (χZ : ℤ → ℤ) (j k : ℕ) (w : ℝ) : ℝ :=
  let m : ℝ := ((k + 2 : ℕ) : ℝ)
  let y : ℝ := m * realQuadZ D w
  match j with
  | 0 => quadDivisorSum χZ (k + 2) * besselKernelF0 y
  | 1 => quadDivisorSum χZ (k + 2) * (2 * y * besselKernelF0Deriv1 y)
  | _ => quadDivisorSum χZ (k + 2) *
      (4 * y * besselKernelF0Deriv1 y + 4 * y ^ 2 * besselKernelF0Deriv2 y)

/-- Summed Bessel tail series `∑_{k ≥ 0} realQuadTailTerm D χZ j k w`. -/
noncomputable def realQuadTailSeries (D : ℕ) (χZ : ℤ → ℤ) (j : ℕ) (w : ℝ) : ℝ :=
  ∑' k : ℕ, realQuadTailTerm D χZ j k w

noncomputable def realQuadB0 (D : ℕ) (w : ℝ) : ℝ :=
  besselKernelF0 (realQuadZ D w)

noncomputable def realQuadB1 (D : ℕ) (w : ℝ) : ℝ :=
  2 * realQuadZ D w * besselKernelF0Deriv1 (realQuadZ D w)

noncomputable def realQuadB2 (D : ℕ) (w : ℝ) : ℝ :=
  4 * realQuadZ D w * besselKernelF0Deriv1 (realQuadZ D w) +
    4 * (realQuadZ D w) ^ 2 * besselKernelF0Deriv2 (realQuadZ D w)

theorem exp_neg_bounds :
    Real.exp (-6) ≤ (1 / 300 : ℝ) ∧ Real.exp (-18) ≤ (1 / 27000000 : ℝ) := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he6 : (300 : ℝ) ≤ Real.exp 6 := by
    have hp := pow_le_pow_left₀ (by norm_num) he1 6
    rw [← Real.exp_natCast_mul, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at hp
    linarith [hp]
  have hm6 : Real.exp (-6) ≤ (1 / 300 : ℝ) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he6
  have hm18 : Real.exp (-18) ≤ (1 / 27000000 : ℝ) := by
    rw [show (-18 : ℝ) = ((3 : ℕ) : ℝ) * (-6) by norm_num, Real.exp_natCast_mul]
    calc Real.exp (-6) ^ 3 ≤ (1 / 300 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hm6 3
      _ = (1 / 27000000 : ℝ) := by norm_num
  exact ⟨hm6, hm18⟩

theorem realQuadZ_pos {D : ℕ} (hD2 : 2 ≤ D) (w : ℝ) : 0 < realQuadZ D w := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  unfold realQuadZ; positivity

theorem realQuadZ_hasDerivAt (D : ℕ) (w : ℝ) :
    HasDerivAt (realQuadZ D) (2 * realQuadZ D w) w := by
  unfold realQuadZ
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 w := by simpa using (hasDerivAt_id w).const_mul 2
  refine ((h2.exp.const_mul (2 * Real.pi)).div_const (Real.sqrt (D : ℝ))).congr_deriv ?_
  ring

private theorem realQuadZ_at_seam {D : ℕ} (hD2 : 2 ≤ D) :
    realQuadZ D (realQuadSeamW1 D) = 36 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  unfold realQuadZ realQuadSeamW1
  rw [show 2 * ((1 / 2 : ℝ) * Real.log (18 * Real.sqrt (D : ℝ) / Real.pi)) =
      Real.log (18 * Real.sqrt (D : ℝ) / Real.pi) by ring,
    Real.exp_log (by positivity)]
  field_simp; norm_num

theorem realQuadZ_bounds {D : ℕ} (hD2 : 2 ≤ D) :
    (∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w → 12 < realQuadZ D w) ∧
    (∀ w : ℝ, realQuadSeamW1 D ≤ w → 36 ≤ realQuadZ D w) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h12 : (12 : ℝ) < 36 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 1)]; linarith
    have hexp_gt : 36 * Real.exp (-1) < realQuadZ D w := by
      calc 36 * Real.exp (-1) = realQuadZ D (realQuadSeamW1 D) * Real.exp (-1) := by
            rw [realQuadZ_at_seam hD2]
        _ = 2 * Real.pi * Real.exp (2 * realQuadSeamW1 D - 1) / Real.sqrt (D : ℝ) := by
            unfold realQuadZ; rw [show 2 * realQuadSeamW1 D - 1 = 2 * realQuadSeamW1 D + (-1) by ring, Real.exp_add]; ring
        _ < 2 * Real.pi * Real.exp (2 * w) / Real.sqrt (D : ℝ) := by gcongr; linarith
    exact h12.trans hexp_gt
  · calc (36 : ℝ) = realQuadZ D (realQuadSeamW1 D) := (realQuadZ_at_seam hD2).symm
      _ ≤ realQuadZ D w := by unfold realQuadZ; gcongr

theorem main_L0_derivs {D : ℕ} {w : ℝ} (hz12 : 12 ≤ realQuadZ D w) :
    let z := realQuadZ D w
    let r := besselK0Ratio z
    0 < realQuadB0 D w ∧
    HasDerivAt (realQuadB0 D) (realQuadB1 D w) w ∧
    HasDerivAt (realQuadB1 D) (realQuadB2 D w) w ∧
    1 + realQuadB1 D w / realQuadB0 D w = -(2 * z ^ 2 * r + r - 7 * z) / (z - r) ∧
    (realQuadB2 D w * realQuadB0 D w - (realQuadB1 D w) ^ 2) / (realQuadB0 D w) ^ 2 =
      -4 * z * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) / (z - r) ^ 2 ∧
    |realQuadB1 D w / realQuadB0 D w| ≤ 5 * z ∧
    |realQuadB2 D w / realQuadB0 D w| ≤ 25 * z ^ 2 := by
  dsimp only
  set z : ℝ := realQuadZ D w
  set r : ℝ := besselK0Ratio z
  have hz_pos : 0 < z := by linarith
  have hk := besselK0_pos_and_derivs hz_pos
  have hf := besselKernelF0_derivs_and_pos_bounds.2 (by linarith : 3 ≤ z)
  have hd_b0 : HasDerivAt (realQuadB0 D) (realQuadB1 D w) w := by
    have hcomp := (besselKernelF0_derivs_and_pos_bounds.1 hz_pos).1.comp w (realQuadZ_hasDerivAt D w)
    exact hcomp.congr_deriv (by unfold realQuadB1; ring)
  have hd_b1 : HasDerivAt (realQuadB1 D) (realQuadB2 D w) w := by
    have h2z : HasDerivAt (fun t => 2 * realQuadZ D t) (4 * z) w :=
      ((realQuadZ_hasDerivAt D w).const_mul 2).congr_deriv (by ring)
    have hf1 := (besselKernelF0_derivs_and_pos_bounds.1 hz_pos).2.comp w (realQuadZ_hasDerivAt D w)
    exact (h2z.mul hf1).congr_deriv (by unfold realQuadB2; dsimp only [z]; simp only [Function.comp_apply]; ring)
  have hK1_eq : besselK0Deriv1 z = -(r * besselK0 z) := by
    dsimp only [r]; unfold besselK0Ratio; field_simp [hk.1.ne']
  have hode := besselK0_exact_ode_and_ratio_sandwich.1 hz_pos
  have hK2_eq : besselK0Deriv2 z = ((z + r) / z) * besselK0 z := by
    have h : z * besselK0Deriv2 z = z * besselK0 z - besselK0Deriv1 z := by linarith
    rw [hK1_eq] at h
    field_simp [hz_pos.ne']; linarith
  have hB0_eq : realQuadB0 D w = z * (z - r) * besselK0 z := by
    unfold realQuadB0 besselKernelF0; change (z ^ 2 * besselK0 z + z * besselK0Deriv1 z) = _; rw [hK1_eq]; ring
  have hB1_eq : realQuadB1 D w = -2 * z ^ 2 * (z * r - 3) * besselK0 z := by
    unfold realQuadB1 besselKernelF0Deriv1
    change 2 * z * (3 * z * besselK0 z + z ^ 2 * besselK0Deriv1 z) = _; rw [hK1_eq]; ring
  have hB2_eq : realQuadB2 D w = 4 * z ^ 2 * (z ^ 2 - 5 * z * r + 6) * besselK0 z := by
    unfold realQuadB2 besselKernelF0Deriv1 besselKernelF0Deriv2
    change 4 * z * (3 * z * besselK0 z + z ^ 2 * besselK0Deriv1 z) +
      4 * z ^ 2 * ((z ^ 2 + 3) * besselK0 z + 4 * z * besselK0Deriv1 z) = _
    rw [hK1_eq]; ring
  have hr2 : r ≤ 2 := (besselK0_exact_ode_and_ratio_sandwich.2.1 (by linarith)).trans
    ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hzr : z - r ≠ 0 := by linarith
  have hL1_eq : 1 + realQuadB1 D w / realQuadB0 D w = -(2 * z ^ 2 * r + r - 7 * z) / (z - r) := by
    rw [hB0_eq, hB1_eq]; field_simp [hz_pos.ne', hk.1.ne', hzr]; ring
  have hL2_eq : (realQuadB2 D w * realQuadB0 D w - (realQuadB1 D w) ^ 2) / (realQuadB0 D w) ^ 2 =
      -4 * z * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) / (z - r) ^ 2 := by
    rw [hB0_eq, hB1_eq, hB2_eq]; field_simp [hz_pos.ne', hk.1.ne', hzr]; ring
  have hB0_pos : 0 < realQuadB0 D w := hf.1
  have hA_bd : |realQuadB1 D w / realQuadB0 D w| ≤ 5 * z := by
    rw [abs_div, abs_of_pos hB0_pos, div_le_iff₀ hB0_pos]
    have hnum : |realQuadB1 D w| ≤ 4 * z ^ 3 * besselK0 z := by
      unfold realQuadB1
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * z)]
      change (2 * z) * |besselKernelF0Deriv1 z| ≤ 4 * z ^ 3 * besselK0 z
      nlinarith [hf.2.2.2.2.1]
    have h1 := mul_le_mul_of_nonneg_left hf.2.1 (by positivity : 0 ≤ 5 * z)
    have h45 : 4 * z ^ 3 * besselK0 z ≤ 5 * z * (z * (z - 2) * besselK0 z) := by
      have hg : 0 ≤ z ^ 2 * (z - 10) * besselK0 z := mul_nonneg (mul_nonneg (sq_nonneg z) (by linarith)) hk.1.le
      linarith
    exact hnum.trans (h45.trans h1)
  have hQ_bd : |realQuadB2 D w / realQuadB0 D w| ≤ 25 * z ^ 2 := by
    rw [abs_div, abs_of_pos hB0_pos, div_le_iff₀ hB0_pos]
    have hnum : |realQuadB2 D w| ≤ (8 * z ^ 3 + 20 * z ^ 4) * besselK0 z := by
      unfold realQuadB2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * realQuadZ D w),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * realQuadZ D w ^ 2)]
      change (4 * z) * |besselKernelF0Deriv1 z| + (4 * z ^ 2) * |besselKernelF0Deriv2 z| ≤ _
      have ha := mul_le_mul_of_nonneg_left hf.2.2.2.2.1 (by positivity : 0 ≤ 4 * z)
      have hb := mul_le_mul_of_nonneg_left hf.2.2.2.2.2 (by positivity : 0 ≤ 4 * z ^ 2)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hf.2.1 (by positivity : 0 ≤ 25 * z ^ 2)
    have h58 : (8 * z ^ 3 + 20 * z ^ 4) * besselK0 z ≤ 25 * z ^ 2 * (z * (z - 2) * besselK0 z) := by
      have hg : 0 ≤ z ^ 3 * (5 * z - 58) * besselK0 z :=
        mul_nonneg (mul_nonneg (pow_nonneg hz_pos.le 3) (by linarith)) hk.1.le
      linarith
    exact hnum.trans (h58.trans h1)
  exact ⟨hB0_pos, hd_b0, hd_b1, hL1_eq, hL2_eq, hA_bd, hQ_bd⟩

private theorem rat_L1_bounds {z r : ℝ} (hz36 : 36 ≤ z) (hr1 : 1 < r) (hr_hi : r ≤ 2 * z / (2 * z - 1)) :
    (185 / 100 : ℝ) * z ≤ (2 * z ^ 2 * r + r - 7 * z) / (z - r) ∧
    (2 * z ^ 2 * r + r - 7 * z) / (z - r) ≤ 2 * z := by
  set t : ℝ := z - 36
  have ht : 0 ≤ t := by linarith
  have hz1 : 0 < 2 * z - 1 := by linarith
  have hr2 : r ≤ 2 := hr_hi.trans ((div_le_iff₀ hz1).mpr (by linarith))
  have hzr_pos : 0 < z - r := by linarith
  have hlo : (185 / 100 : ℝ) * z ≤ (2 * z ^ 2 * r + r - 7 * z) / (z - r) := by
    rw [le_div_iff₀ hzr_pos]
    have hnum_ge : 2 * z ^ 2 + 1 - 7 * z ≤ 2 * z ^ 2 * r + r - 7 * z := by nlinarith
    have hden_le : (185 / 100 : ℝ) * z * (z - r) ≤ (185 / 100 : ℝ) * z * (z - 1) := by nlinarith
    have hpoly : 200 * (2 * z ^ 2 + 1 - 7 * z) - 370 * z * (z - 1) = 2000 + 1130 * t + 30 * t ^ 2 := by
      dsimp only [t]; ring
    nlinarith [show 0 ≤ 2000 + 1130 * t + 30 * t ^ 2 by positivity]
  have hhi : (2 * z ^ 2 * r + r - 7 * z) / (z - r) ≤ 2 * z := by
    rw [div_le_iff₀ hzr_pos]
    have hr_num : (2 * z - 1) * r ≤ 2 * z := by linarith [(le_div_iff₀ hz1).mp hr_hi]
    have hmul_eq : (2 * z - 1) * (2 * z * (z - r) - (2 * z ^ 2 * r + r - 7 * z)) =
        (2 * z - 1) * (2 * z ^ 2 + 7 * z) - (2 * z ^ 2 + 2 * z + 1) * ((2 * z - 1) * r) := by ring
    have hge : (2 * z - 1) * (2 * z ^ 2 + 7 * z) - (2 * z ^ 2 + 2 * z + 1) * (2 * z) ≤
        (2 * z - 1) * (2 * z * (z - r) - (2 * z ^ 2 * r + r - 7 * z)) := by
      have hnonneg : 0 ≤ 2 * z ^ 2 + 2 * z + 1 := by positivity
      nlinarith
    have hsimp : (2 * z - 1) * (2 * z ^ 2 + 7 * z) - (2 * z ^ 2 + 2 * z + 1) * (2 * z) = 8 * z ^ 2 - 9 * z := by ring
    nlinarith
  exact ⟨hlo, hhi⟩

private theorem rat_L2_lo {z r : ℝ} (hz36 : 36 ≤ z) (hr1 : 1 < r)
    (hr_lo : (2 * z - 2) / (z * (4 * z - 1)) < r - 1) (hr_hi : r ≤ 2 * z / (2 * z - 1)) :
    (39 / 10 : ℝ) * z ≤ 4 * z * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) / (z - r) ^ 2 := by
  set t : ℝ := z - 36
  have ht : 0 ≤ t := by linarith
  have hz_pos : 0 < z := by linarith
  have hz1 : 0 < 2 * z - 1 := by linarith
  have h4z1 : 0 < 4 * z - 1 := by linarith
  have hr2 : r ≤ 2 := hr_hi.trans ((div_le_iff₀ hz1).mpr (by linarith))
  have hzr_pos : 0 < z - r := by linarith
  rw [le_div_iff₀ (sq_pos_of_pos hzr_pos)]
  have hr2_ge : 2 * ((2 * z - 2) / (z * (4 * z - 1))) ≤ r ^ 2 - 1 := by
    have h1 : (2 : ℝ) * (r - 1) ≤ (r + 1) * (r - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hr_lo.le (by norm_num : (0 : ℝ) ≤ 2)]
  have hden_sq : (z - r) ^ 2 ≤ (z - 1) ^ 2 := pow_le_pow_left₀ hzr_pos.le (by linarith) 2
  have hnum_ge : z * (z ^ 2 - 5) * (2 * ((2 * z - 2) / (z * (4 * z - 1)))) - 2 * z + 6 ≤
      z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r := by
    have hz5 : 0 ≤ z * (z ^ 2 - 5) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr2_ge hz5]
  have hpoly : 80 * (z ^ 2 - 5) * (2 * z - 2) + 40 * (-2 * z + 6) * (4 * z - 1) -
      39 * (z - 1) ^ 2 * (4 * z - 1) = 20255 + 6270 * t + 303 * t ^ 2 + 4 * t ^ 3 := by
    dsimp only [t]; ring
  have hclear : 40 * (4 * z - 1) * (z * (z ^ 2 - 5) * (2 * ((2 * z - 2) / (z * (4 * z - 1)))) - 2 * z + 6) =
      80 * (z ^ 2 - 5) * (2 * z - 2) + 40 * (-2 * z + 6) * (4 * z - 1) := by
    field_simp [hz_pos.ne', h4z1.ne']; ring
  have hstep1 : 39 * (z - 1) ^ 2 * (4 * z - 1) ≤
      40 * (4 * z - 1) * (z * (z ^ 2 - 5) * (2 * ((2 * z - 2) / (z * (4 * z - 1)))) - 2 * z + 6) := by
    rw [hclear]; linarith [show 0 ≤ 20255 + 6270 * t + 303 * t ^ 2 + 4 * t ^ 3 by positivity]
  have hstep2 : 39 * (z - r) ^ 2 ≤ 40 * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) := by
    have h1 : 39 * (z - r) ^ 2 * (4 * z - 1) ≤ 39 * (z - 1) ^ 2 * (4 * z - 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hnum_ge (by positivity : 0 ≤ 40 * (4 * z - 1))
    nlinarith
  nlinarith

private theorem rat_L2_hi {z r : ℝ} (hz36 : 36 ≤ z) (hr1 : 1 < r) (hr_hi : r ≤ 2 * z / (2 * z - 1)) :
    4 * z * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) / (z - r) ^ 2 ≤ (42 / 10 : ℝ) * z := by
  set t : ℝ := z - 36
  have ht : 0 ≤ t := by linarith
  have hz_pos : 0 < z := by linarith
  have hz1 : 0 < 2 * z - 1 := by linarith
  have hr2 : r ≤ 2 := hr_hi.trans ((div_le_iff₀ hz1).mpr (by linarith))
  have hzr_pos : 0 < z - r := by linarith
  have h2z_r : (2 * z ^ 2 - 3 * z) / (2 * z - 1) ≤ z - r := by
    rw [div_le_iff₀ hz1]; have := (le_div_iff₀ hz1).mp hr_hi; linarith
  have hzr_pos_num : 0 < (2 * z ^ 2 - 3 * z) / (2 * z - 1) := div_pos (by nlinarith) hz1
  rw [div_le_iff₀ (sq_pos_of_pos hzr_pos)]
  have hr2_le : r ^ 2 - 1 ≤ (4 * z - 1) / (2 * z - 1) ^ 2 := by
    have hr_sq : r ^ 2 ≤ (2 * z / (2 * z - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hr_hi 2
    have hsub : (2 * z / (2 * z - 1)) ^ 2 - 1 = (4 * z - 1) / (2 * z - 1) ^ 2 := by
      field_simp [hz1.ne']; ring
    linarith
  have hnum_le : z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r ≤
      z * (z ^ 2 - 5) * ((4 * z - 1) / (2 * z - 1) ^ 2) - 2 * z + 6 * (2 * z / (2 * z - 1)) := by
    have hz5 : 0 ≤ z * (z ^ 2 - 5) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr2_le hz5]
  have hden_sq : ((2 * z ^ 2 - 3 * z) / (2 * z - 1)) ^ 2 ≤ (z - r) ^ 2 :=
    pow_le_pow_left₀ hzr_pos_num.le h2z_r 2
  have hpoly : 21 * (2 * z ^ 2 - 3 * z) ^ 2 -
      20 * (z * (z ^ 2 - 5) * (4 * z - 1) + (-2 * z + 12) * (2 * z - 1) ^ 2) =
      2703216 + 429228 * t + 22797 * t ^ 2 + 504 * t ^ 3 + 4 * t ^ 4 := by
    dsimp only [t]; ring
  have hnum_clear : 20 * (2 * z - 1) ^ 2 *
      (z * (z ^ 2 - 5) * ((4 * z - 1) / (2 * z - 1) ^ 2) - 2 * z + 6 * (2 * z / (2 * z - 1))) =
      20 * (z * (z ^ 2 - 5) * (4 * z - 1) + (-2 * z) * (2 * z - 1) ^ 2 + 12 * z * (2 * z - 1)) := by
    field_simp [hz1.ne']; ring
  have hnum_clear2 : 20 * (2 * z - 1) ^ 2 *
      (z * (z ^ 2 - 5) * ((4 * z - 1) / (2 * z - 1) ^ 2) - 2 * z + 6 * (2 * z / (2 * z - 1))) ≤
      20 * (z * (z ^ 2 - 5) * (4 * z - 1) + (-2 * z + 12) * (2 * z - 1) ^ 2) := by
    rw [hnum_clear]
    have h12 : 12 * z * (2 * z - 1) ≤ 12 * (2 * z - 1) ^ 2 := by
      have hd : 12 * (2 * z - 1) ^ 2 - 12 * z * (2 * z - 1) = 12 * (2 * z - 1) * (z - 1) := by ring
      nlinarith
    linarith
  have hden_clear : 21 * (2 * z - 1) ^ 2 * ((2 * z ^ 2 - 3 * z) / (2 * z - 1)) ^ 2 = 21 * (2 * z ^ 2 - 3 * z) ^ 2 := by
    field_simp [hz1.ne']
  have hstep1 : 20 * (2 * z - 1) ^ 2 * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) ≤
      21 * (2 * z - 1) ^ 2 * (z - r) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnum_le (by positivity : 0 ≤ 20 * (2 * z - 1) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hden_sq (by positivity : 0 ≤ 21 * (2 * z - 1) ^ 2)
    rw [hden_clear] at h2
    linarith [show 0 ≤ 2703216 + 429228 * t + 22797 * t ^ 2 + 504 * t ^ 3 + 4 * t ^ 4 by positivity]
  have hstep2 : 20 * (z * (z ^ 2 - 5) * (r ^ 2 - 1) - 2 * z + 6 * r) ≤ 21 * (z - r) ^ 2 := by
    have hpos2 : 0 < (2 * z - 1) ^ 2 := sq_pos_of_pos hz1
    nlinarith
  nlinarith

/-- **Main-Term Log-Derivative Engine on `w ≥ realQuadSeamW1 D` (`z ≥ 36`):**
    Establishes exact positivity, `C²` log-derivatives of `realQuadMainTerm D`,
    and sharp sandwiches `-L₀'(w) ∈ [(185/100) z, 2 z]`, `-L₀''(w) ∈ [(39/10) z, (42/10) z]`. -/
theorem realQuadMainTerm_log_derivs {D : ℕ} (hD2 : 2 ≤ D) {w : ℝ} (hw : realQuadSeamW1 D ≤ w) :
    let z := realQuadZ D w
    0 < realQuadMainTerm D w ∧
    HasDerivAt (fun t => Real.log (realQuadMainTerm D t)) (1 + realQuadB1 D w / realQuadB0 D w) w ∧
    (185 / 100 : ℝ) * z ≤ -(1 + realQuadB1 D w / realQuadB0 D w) ∧
    -(1 + realQuadB1 D w / realQuadB0 D w) ≤ 2 * z ∧
    (39 / 10 : ℝ) * z ≤ -((realQuadB2 D w * realQuadB0 D w - (realQuadB1 D w) ^ 2) / (realQuadB0 D w) ^ 2) ∧
    -((realQuadB2 D w * realQuadB0 D w - (realQuadB1 D w) ^ 2) / (realQuadB0 D w) ^ 2) ≤ (42 / 10 : ℝ) * z := by
  dsimp only
  have hz36 : 36 ≤ realQuadZ D w := (realQuadZ_bounds hD2).2 w hw
  have hm := main_L0_derivs (D := D) (by linarith : 12 ≤ realQuadZ D w)
  have hk := besselK0_pos_and_derivs (by linarith : 0 < realQuadZ D w)
  have hode := besselK0_exact_ode_and_ratio_sandwich
  have hr1 := rat_L1_bounds hz36 hk.2.2.2.1 (hode.2.1 (by linarith))
  have hr2lo := rat_L2_lo hz36 hk.2.2.2.1 (hode.2.2 (by linarith)) (hode.2.1 (by linarith))
  have hr2hi := rat_L2_hi hz36 hk.2.2.2.1 (hode.2.1 (by linarith))
  have hM_pos : 0 < realQuadMainTerm D w := by
    unfold realQuadMainTerm; exact mul_pos (by positivity) hm.1
  have hd_M : HasDerivAt (realQuadMainTerm D) (4 * Real.exp w * (realQuadB0 D w + realQuadB1 D w)) w := by
    have h4e : HasDerivAt (fun t => 4 * Real.exp t) (4 * Real.exp w) w := (Real.hasDerivAt_exp w).const_mul 4
    exact (h4e.mul hm.2.1).congr_deriv (by unfold realQuadB0; ring)
  have hd_log : HasDerivAt (fun t => Real.log (realQuadMainTerm D t)) (1 + realQuadB1 D w / realQuadB0 D w) w := by
    refine (hd_M.log hM_pos.ne').congr_deriv ?_
    unfold realQuadMainTerm
    have h0 : realQuadB0 D w ≠ 0 := hm.1.ne'
    have he : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    change (4 * Real.exp w * (realQuadB0 D w + realQuadB1 D w)) / (4 * Real.exp w * realQuadB0 D w) = _
    field_simp [h0, he]
  have hL1_neg : -(1 + realQuadB1 D w / realQuadB0 D w) =
      (2 * realQuadZ D w ^ 2 * besselK0Ratio (realQuadZ D w) + besselK0Ratio (realQuadZ D w) - 7 * realQuadZ D w) /
        (realQuadZ D w - besselK0Ratio (realQuadZ D w)) := by
    rw [hm.2.2.2.1, neg_div, neg_neg]
  have hL2_neg : -((realQuadB2 D w * realQuadB0 D w - (realQuadB1 D w) ^ 2) / (realQuadB0 D w) ^ 2) =
      4 * realQuadZ D w * (realQuadZ D w * (realQuadZ D w ^ 2 - 5) * (besselK0Ratio (realQuadZ D w) ^ 2 - 1) -
        2 * realQuadZ D w + 6 * besselK0Ratio (realQuadZ D w)) /
        (realQuadZ D w - besselK0Ratio (realQuadZ D w)) ^ 2 := by
    rw [hm.2.2.2.2.1]; ring
  refine ⟨hM_pos, hd_log, ?_, ?_, ?_, ?_⟩
  · rw [hL1_neg]; exact hr1.1
  · rw [hL1_neg]; exact hr1.2
  · rw [hL2_neg]; exact hr2lo
  · rw [hL2_neg]; exact hr2hi

end

#print axioms realQuadMainTerm_log_derivs

end ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindMainLogHelpers
