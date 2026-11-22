module

public import RiemannHypothesis.Research.FixedPoint12SimpsonEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine

@[expose] public section

-- SECTION 1: ELEMENTARY EXPONENTIAL BOUNDS, `x^d e^{-cx}`, & LEIBNIZ 4-RULE
-- ============================================================================

theorem exp_one_ge_2718 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith

theorem exp_neg_one_le : Real.exp (-1) ≤ 1000 / 2718 := by
  rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) exp_one_ge_2718).trans (by norm_num)

theorem exp_9div20_le : Real.exp (9 / 20 : ℝ) ≤ 157 / 100 := by
  have hbd := Real.exp_bound (x := (9 / 20 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hbd
  have h1 := (abs_le.mp hbd).2
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)] at h1
  norm_num at h1; linarith

theorem exp_9div5_ge : (604 / 100 : ℝ) ≤ Real.exp (9 / 5 : ℝ) := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith

theorem exp_neg_le_pow {a : ℝ} (m : ℕ) (hm : (m : ℝ) ≤ a) :
    Real.exp (-a) ≤ (1000 / 2718 : ℝ) ^ m := by
  have h1 : Real.exp (-a) ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(m : ℝ)) = (Real.exp (-1)) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le m)

/-- Universal zero-calculus peak bound `x^d e^{-c x} ≤ (d / (2.718 * c))^d` for `d ≥ 1, c > 0, x ≥ 0`. -/
theorem pow_mul_exp_neg_le_max (d : ℕ) (hd : 1 ≤ d) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ d * Real.exp (-(c * x)) ≤ ((d : ℝ) / (c * (2718 / 1000 : ℝ))) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by linarith)
  set y := c * x
  have hy : 0 ≤ y := mul_nonneg hc.le hx
  have h1 : y / (d : ℝ) ≤ Real.exp (y / (d : ℝ) - 1) := by
    have := Real.add_one_le_exp (y / (d : ℝ) - 1); linarith
  have hpow : (y / (d : ℝ)) ^ d ≤ Real.exp (y - (d : ℝ)) := by
    have h2 := pow_le_pow_left₀ (div_nonneg hy hd_pos.le) h1 d
    rw [← Real.exp_natCast_mul] at h2
    refine h2.trans_eq (congrArg Real.exp ?_); field_simp [hd_pos.ne']
  have hyd : y ^ d * Real.exp (-y) ≤ ((d : ℝ) / Real.exp 1) ^ d := by
    rw [div_pow] at hpow ⊢
    have hmul : y ^ d ≤ (d : ℝ) ^ d * Real.exp (y - (d : ℝ)) := by
      have := (div_le_iff₀ (pow_pos hd_pos d)).mp hpow; linarith
    have hinv : Real.exp (y - (d : ℝ)) * Real.exp (-y) = ((Real.exp 1) ^ d)⁻¹ := by
      rw [← Real.exp_add, show y - (d : ℝ) + -y = (d : ℕ) * (-1 : ℝ) by ring,
        Real.exp_natCast_mul, Real.exp_neg, inv_pow]
    calc y ^ d * Real.exp (-y)
        ≤ ((d : ℝ) ^ d * Real.exp (y - (d : ℝ))) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (d : ℝ) ^ d * (Real.exp (y - (d : ℝ)) * Real.exp (-y)) := by ring
      _ = (d : ℝ) ^ d / (Real.exp 1) ^ d := by rw [hinv, div_eq_mul_inv]
  have hstep : y ^ d * Real.exp (-y) ≤ ((d : ℝ) / (2718 / 1000 : ℝ)) ^ d :=
    hyd.trans (pow_le_pow_left₀ (div_nonneg hd_pos.le (Real.exp_pos 1).le)
      (div_le_div_of_nonneg_left hd_pos.le (by norm_num) exp_one_ge_2718) d)
  have hrew : x ^ d * Real.exp (-(c * x)) = (y ^ d * Real.exp (-y)) / c ^ d := by
    dsimp only [y]; rw [mul_pow]; field_simp [(pow_pos hc d).ne']
  rw [hrew]
  calc (y ^ d * Real.exp (-y)) / c ^ d
      ≤ ((d : ℝ) / (2718 / 1000 : ℝ)) ^ d / c ^ d := div_le_div_of_nonneg_right hstep (pow_nonneg hc.le d)
    _ = ((d : ℝ) / (c * (2718 / 1000 : ℝ))) ^ d := by rw [← div_pow, div_div, mul_comm (2718 / 1000 : ℝ) c]

/-- Leibniz 4th-derivative envelope for `u^{2k} * φ(u)` on `[0, B]`. -/
def leibnizM4 (B C0 C1 C2 C3 C4 : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => C4
  | 1 => 12 * C2 + 8 * B * C3 + B ^ 2 * C4
  | 2 => 24 * C0 + 96 * B * C1 + 72 * B ^ 2 * C2 + 16 * B ^ 3 * C3 + B ^ 4 * C4
  | _ => 360 * B ^ 2 * C0 + 480 * B ^ 3 * C1 + 180 * B ^ 4 * C2 + 24 * B ^ 5 * C3 + B ^ 6 * C4

/-- Composite Simpson error bound for `u^{2k} * f0 u` (`k ≤ 3`) from 4-derivative bounds on `f0`. -/
theorem uPow_simpson_error_of_deriv4 {f0 f1 f2 f3 f4 : ℝ → ℝ} {B C0 C1 C2 C3 C4 M4 : ℝ} {N k : ℕ}
    (hB : 0 ≤ B) (hN : 1 ≤ N) (hk : k ≤ 3)
    (_hC0 : 0 ≤ C0) (_hC1 : 0 ≤ C1) (_hC2 : 0 ≤ C2) (_hC3 : 0 ≤ C3) (_hC4 : 0 ≤ C4)
    (hd1 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f0 (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f3 (f4 u) u)
    (hb0 : ∀ u ∈ Set.Icc (0 : ℝ) B, |f0 u| ≤ C0)
    (hb1 : ∀ u ∈ Set.Icc (0 : ℝ) B, |f1 u| ≤ C1)
    (hb2 : ∀ u ∈ Set.Icc (0 : ℝ) B, |f2 u| ≤ C2)
    (hb3 : ∀ u ∈ Set.Icc (0 : ℝ) B, |f3 u| ≤ C3)
    (hb4 : ∀ u ∈ Set.Icc (0 : ℝ) B, |f4 u| ≤ C4)
    (hM4 : leibnizM4 B C0 C1 C2 C3 C4 k ≤ M4) :
    |(∫ u in (0 : ℝ)..B, u ^ (2 * k) * f0 u) -
      compositeSimpson (fun u => u ^ (2 * k) * f0 u) B N| ≤ M4 * B * (B / (2 * (N : ℝ))) ^ 4 / 180 := by
  have hp_bd : ∀ (u : ℝ) (m : ℕ), u ∈ Set.Icc (0 : ℝ) B → u ^ m ≤ B ^ m := fun u m hu =>
    pow_le_pow_left₀ hu.1 hu.2 m
  rcases k with _ | _ | _ | _ | k
  · simp only [Nat.mul_zero, pow_zero, one_mul]
    exact composite_simpson_error_bound hB hN hd1 hd2 hd3 hd4
      (fun u hu => (hb4 u hu).trans (by simpa [leibnizM4] using hM4))
  · let g1 : ℝ → ℝ := fun u => 2 * u * f0 u + u ^ 2 * f1 u
    let g2 : ℝ → ℝ := fun u => 2 * f0 u + 4 * u * f1 u + u ^ 2 * f2 u
    let g3 : ℝ → ℝ := fun u => 6 * f1 u + 6 * u * f2 u + u ^ 2 * f3 u
    let g4 : ℝ → ℝ := fun u => 12 * f2 u + 8 * u * f3 u + u ^ 2 * f4 u
    refine composite_simpson_error_bound (f1 := g1) (f2 := g2) (f3 := g3) (f4 := g4) hB hN
      (fun u hu => (((hasDerivAt_pow 2 u).mul (hd1 u hu)).congr_deriv (by dsimp only [g1]; ring)))
      (fun u hu => ((((hasDerivAt_id u).const_mul 2).mul (hd1 u hu)).add
        ((hasDerivAt_pow 2 u).mul (hd2 u hu))).congr_deriv (by dsimp only [g2]; simp only [id_eq]; ring))
      (fun u hu => (((((hd1 u hu).const_mul 2).add (((hasDerivAt_id u).const_mul 4).mul (hd2 u hu))).add
        ((hasDerivAt_pow 2 u).mul (hd3 u hu)))).congr_deriv (by dsimp only [g3]; simp only [id_eq]; ring))
      (fun u hu => (((((hd2 u hu).const_mul 6).add (((hasDerivAt_id u).const_mul 6).mul (hd3 u hu))).add
        ((hasDerivAt_pow 2 u).mul (hd4 u hu)))).congr_deriv (by dsimp only [g4]; simp only [id_eq]; ring))
      (fun u hu => ?_)
    dsimp only [g4]
    have htri : |12 * f2 u + 8 * u * f3 u + u ^ 2 * f4 u| ≤ 12 * |f2 u| + 8 * u * |f3 u| + u ^ 2 * |f4 u| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hu.1]
      · rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    have hle : 12 * |f2 u| + 8 * u * |f3 u| + u ^ 2 * |f4 u| ≤ 12 * C2 + 8 * B * C3 + B ^ 2 * C4 := by
      have h1 : 8 * u * |f3 u| ≤ 8 * B * C3 := mul_le_mul (by linarith [hu.2]) (hb3 u hu) (abs_nonneg _) (by positivity)
      have h2 : u ^ 2 * |f4 u| ≤ B ^ 2 * C4 := mul_le_mul (hp_bd u 2 hu) (hb4 u hu) (abs_nonneg _) (by positivity)
      linarith [hb2 u hu]
    exact (htri.trans hle).trans (by simpa [leibnizM4] using hM4)
  · let g1 : ℝ → ℝ := fun u => 4 * u ^ 3 * f0 u + u ^ 4 * f1 u
    let g2 : ℝ → ℝ := fun u => 12 * u ^ 2 * f0 u + 8 * u ^ 3 * f1 u + u ^ 4 * f2 u
    let g3 : ℝ → ℝ := fun u => 24 * u * f0 u + 36 * u ^ 2 * f1 u + 12 * u ^ 3 * f2 u + u ^ 4 * f3 u
    let g4 : ℝ → ℝ := fun u => 24 * f0 u + 96 * u * f1 u + 72 * u ^ 2 * f2 u + 16 * u ^ 3 * f3 u + u ^ 4 * f4 u
    refine composite_simpson_error_bound (f1 := g1) (f2 := g2) (f3 := g3) (f4 := g4) hB hN
      (fun u hu => (((hasDerivAt_pow 4 u).mul (hd1 u hu)).congr_deriv (by dsimp only [g1]; ring)))
      (fun u hu => ((((hasDerivAt_pow 3 u).const_mul 4).mul (hd1 u hu)).add
        ((hasDerivAt_pow 4 u).mul (hd2 u hu))).congr_deriv (by dsimp only [g2]; ring))
      (fun u hu => ((((((hasDerivAt_pow 2 u).const_mul 12).mul (hd1 u hu)).add
        (((hasDerivAt_pow 3 u).const_mul 8).mul (hd2 u hu))).add
        ((hasDerivAt_pow 4 u).mul (hd3 u hu)))).congr_deriv (by dsimp only [g3]; ring))
      (fun u hu => (((((((hasDerivAt_id u).const_mul 24).mul (hd1 u hu)).add
        (((hasDerivAt_pow 2 u).const_mul 36).mul (hd2 u hu))).add
        (((hasDerivAt_pow 3 u).const_mul 12).mul (hd3 u hu))).add
        ((hasDerivAt_pow 4 u).mul (hd4 u hu)))).congr_deriv (by dsimp only [g4]; simp only [id_eq]; ring))
      (fun u hu => ?_)
    dsimp only [g4]
    have htri : |24 * f0 u + 96 * u * f1 u + 72 * u ^ 2 * f2 u + 16 * u ^ 3 * f3 u + u ^ 4 * f4 u| ≤
        24 * |f0 u| + 96 * u * |f1 u| + 72 * u ^ 2 * |f2 u| + 16 * u ^ 3 * |f3 u| + u ^ 4 * |f4 u| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 96), abs_of_nonneg hu.1]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 72), abs_of_nonneg (pow_nonneg hu.1 2)]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_nonneg (pow_nonneg hu.1 3)]
      · rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 4)]
    have h1 : 96 * u * |f1 u| ≤ 96 * B * C1 := mul_le_mul (by linarith [hu.2]) (hb1 u hu) (abs_nonneg _) (by positivity)
    have h2 : 72 * u ^ 2 * |f2 u| ≤ 72 * B ^ 2 * C2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd u 2 hu) (by norm_num)) (hb2 u hu) (abs_nonneg _) (by positivity)
    have h3 : 16 * u ^ 3 * |f3 u| ≤ 16 * B ^ 3 * C3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd u 3 hu) (by norm_num)) (hb3 u hu) (abs_nonneg _) (by positivity)
    have h4 : u ^ 4 * |f4 u| ≤ B ^ 4 * C4 := mul_le_mul (hp_bd u 4 hu) (hb4 u hu) (abs_nonneg _) (by positivity)
    have hle : 24 * |f0 u| + 96 * u * |f1 u| + 72 * u ^ 2 * |f2 u| + 16 * u ^ 3 * |f3 u| + u ^ 4 * |f4 u| ≤
        24 * C0 + 96 * B * C1 + 72 * B ^ 2 * C2 + 16 * B ^ 3 * C3 + B ^ 4 * C4 := by
      linarith [hb0 u hu, h1, h2, h3, h4]
    exact (htri.trans hle).trans (by simpa [leibnizM4] using hM4)
  · let g1 : ℝ → ℝ := fun u => 6 * u ^ 5 * f0 u + u ^ 6 * f1 u
    let g2 : ℝ → ℝ := fun u => 30 * u ^ 4 * f0 u + 12 * u ^ 5 * f1 u + u ^ 6 * f2 u
    let g3 : ℝ → ℝ := fun u => 120 * u ^ 3 * f0 u + 90 * u ^ 4 * f1 u + 18 * u ^ 5 * f2 u + u ^ 6 * f3 u
    let g4 : ℝ → ℝ := fun u => 360 * u ^ 2 * f0 u + 480 * u ^ 3 * f1 u + 180 * u ^ 4 * f2 u + 24 * u ^ 5 * f3 u + u ^ 6 * f4 u
    refine composite_simpson_error_bound (f1 := g1) (f2 := g2) (f3 := g3) (f4 := g4) hB hN
      (fun u hu => (((hasDerivAt_pow 6 u).mul (hd1 u hu)).congr_deriv (by dsimp only [g1]; ring)))
      (fun u hu => ((((hasDerivAt_pow 5 u).const_mul 6).mul (hd1 u hu)).add
        ((hasDerivAt_pow 6 u).mul (hd2 u hu))).congr_deriv (by dsimp only [g2]; ring))
      (fun u hu => ((((((hasDerivAt_pow 4 u).const_mul 30).mul (hd1 u hu)).add
        (((hasDerivAt_pow 5 u).const_mul 12).mul (hd2 u hu))).add
        ((hasDerivAt_pow 6 u).mul (hd3 u hu)))).congr_deriv (by dsimp only [g3]; ring))
      (fun u hu => (((((((hasDerivAt_pow 3 u).const_mul 120).mul (hd1 u hu)).add
        (((hasDerivAt_pow 4 u).const_mul 90).mul (hd2 u hu))).add
        (((hasDerivAt_pow 5 u).const_mul 18).mul (hd3 u hu))).add
        ((hasDerivAt_pow 6 u).mul (hd4 u hu)))).congr_deriv (by dsimp only [g4]; ring))
      (fun u hu => ?_)
    dsimp only [g4]
    have htri : |360 * u ^ 2 * f0 u + 480 * u ^ 3 * f1 u + 180 * u ^ 4 * f2 u + 24 * u ^ 5 * f3 u + u ^ 6 * f4 u| ≤
        360 * u ^ 2 * |f0 u| + 480 * u ^ 3 * |f1 u| + 180 * u ^ 4 * |f2 u| + 24 * u ^ 5 * |f3 u| + u ^ 6 * |f4 u| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360), abs_of_nonneg (pow_nonneg hu.1 2)]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 480), abs_of_nonneg (pow_nonneg hu.1 3)]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180), abs_of_nonneg (pow_nonneg hu.1 4)]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg (pow_nonneg hu.1 5)]
      · rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 6)]
    have h0 : 360 * u ^ 2 * |f0 u| ≤ 360 * B ^ 2 * C0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd u 2 hu) (by norm_num)) (hb0 u hu) (abs_nonneg _) (by positivity)
    have h1 : 480 * u ^ 3 * |f1 u| ≤ 480 * B ^ 3 * C1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd u 3 hu) (by norm_num)) (hb1 u hu) (abs_nonneg _) (by positivity)
    have h2 : 180 * u ^ 4 * |f2 u| ≤ 180 * B ^ 4 * C2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd u 4 hu) (by norm_num)) (hb2 u hu) (abs_nonneg _) (by positivity)
    have h3 : 24 * u ^ 5 * |f3 u| ≤ 24 * B ^ 5 * C3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd u 5 hu) (by norm_num)) (hb3 u hu) (abs_nonneg _) (by positivity)
    have h4 : u ^ 6 * |f4 u| ≤ B ^ 6 * C4 := mul_le_mul (hp_bd u 6 hu) (hb4 u hu) (abs_nonneg _) (by positivity)
    have hle : 360 * u ^ 2 * |f0 u| + 480 * u ^ 3 * |f1 u| + 180 * u ^ 4 * |f2 u| + 24 * u ^ 5 * |f3 u| + u ^ 6 * |f4 u| ≤
        360 * B ^ 2 * C0 + 480 * B ^ 3 * C1 + 180 * B ^ 4 * C2 + 24 * B ^ 5 * C3 + B ^ 6 * C4 := by
      linarith [h0, h1, h2, h3, h4]
    exact (htri.trans hle).trans (by simpa [leibnizM4] using hM4)
  · exfalso; linarith

/-- Splitting an improper integral on `(0, ∞)` at a cutoff `B ≥ 0`. -/
theorem integral_Ioi_split_at {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : IntegrableOn f (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), f u) = (∫ u in (0 : ℝ)..B, f u) + ∫ u in Set.Ioi B, f u := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 B ∪ Set.Ioi B := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hu => (le_or_gt u B).imp (fun h => ⟨hu, h⟩) id, fun h => h.elim And.left (fun hu => by linarith)⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) B) (Set.Ioi B) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set (by rw [hunion]; exact Set.subset_union_left))
    (hf.mono_set (by rw [hunion]; exact Set.subset_union_right)),
    intervalIntegral.integral_of_le hB]

theorem summable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
    (summable_geometric_of_lt_one (r := Real.exp (-c)) (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith

theorem pow_mul_exp_neg_half_fact (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ d * Real.exp (-(x / 2)) ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
  have h1 : (x / 2) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (x / 2) :=
    Real.pow_div_factorial_le_exp (x / 2) (by linarith) d
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  rw [div_pow, div_div, div_le_iff₀ (mul_pos h2pos hfac_pos)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

-- ============================================================================

end

#print axioms pow_mul_exp_neg_le_max
#print axioms uPow_simpson_error_of_deriv4
#print axioms integral_Ioi_split_at

end ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
