module

public import RiemannHypothesis.Research.AbelSummationGrowthEngine
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators Interval

@[expose] public section

/-!
# Order-4 Riesz–Perron Mellin Kernel, Decay & Contour-Shift Engine (`GRH57b`)

Provides `riesz4`, its Mellin transform `riesz4Mellin`, Mellin inversion, coupled vertical
`L¹` bounds on `[-1/2, -1/3]`, the `LSeries` Perron identity, and unbounded rectangular
contour shifting (holomorphic and simple-pole residue peeling via partial fractions).
-/

noncomputable section

-- Section 1: Riesz-4 kernel, Mellin transform & Mellin inversion

/-- Order-4 Riesz weight `y ↦ (1 - y)^4` on `(0, 1)` and `0` elsewhere. -/
def riesz4 (y : ℝ) : ℝ := if 0 < y ∧ y < 1 then (1 - y) ^ 4 else 0

/-- Exact Mellin transform of `riesz4`: `24 / (w (w + 1) (w + 2) (w + 3) (w + 4))`. -/
def riesz4Mellin (w : ℂ) : ℂ := 24 / (w * (w + 1) * (w + 2) * (w + 3) * (w + 4))

private lemma riesz4Mellin_denom_ne_zero {w : ℂ} (h1 : -1 < w.re) (h0 : w.re ≠ 0) :
    w * (w + 1) * (w + 2) * (w + 3) * (w + 4) ≠ 0 := by
  have hw0 : w ≠ 0 := fun h => h0 (by rw [h, Complex.zero_re])
  have hwk : ∀ k : ℕ, 1 ≤ k → w + k ≠ 0 := fun k hk h => by
    have := congrArg Complex.re h; simp at this; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 (by simpa using hwk 1 le_rfl))
    (by simpa using hwk 2 (by norm_num))) (by simpa using hwk 3 (by norm_num))) (by simpa using hwk 4 (by norm_num))

private lemma continuous_riesz4Mellin_vertical {σ : ℝ} (h1 : -1 < σ) (h0 : σ ≠ 0) :
    Continuous (fun t : ℝ => riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
  continuous_const.div (by fun_prop) fun _ => riesz4Mellin_denom_ne_zero (by simp [h1]) (by simp [h0])

private lemma norm_sq_add_ofReal_mul_I (a t : ℝ) : ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma riesz4_eq_indicator_poly :
    (fun y : ℝ => (riesz4 y : ℂ)) = fun y : ℝ =>
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) y -
        (4 : ℂ) • Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) y +
        (6 : ℂ) • Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) y -
        (4 : ℂ) • Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (3 : ℂ)) y +
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (4 : ℂ)) y := funext fun y => by
  by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hy, smul_eq_mul, Complex.cpow_one, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, riesz4]
    split_ifs with hlt
    · push_cast; ring
    · have h1 : y = 1 := le_antisymm hy.2 (not_lt.mp fun h => hlt ⟨hy.1, h⟩)
      subst h1; norm_num
  · simp only [riesz4, Set.indicator_of_notMem hy, smul_zero, sub_zero, add_zero]
    split_ifs with h
    · exact absurd ⟨h.1, h.2.le⟩ hy
    · rfl

/-- `HasMellin` statement for `riesz4` on the right half-plane `0 < w.re`. -/
theorem hasMellin_riesz4 {w : ℂ} (hw : 0 < w.re) :
    HasMellin (fun y => (riesz4 y : ℂ)) w (riesz4Mellin w) := by
  have h0 := hasMellin_one_Ioc hw
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (by simpa using by linarith : 0 < w.re + (1 : ℂ).re)
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (by simpa using by linarith : 0 < w.re + (2 : ℂ).re)
  have h3 := hasMellin_cpow_Ioc (3 : ℂ) (by simpa using by linarith : 0 < w.re + (3 : ℂ).re)
  have h4 := hasMellin_cpow_Ioc (4 : ℂ) (by simpa using by linarith : 0 < w.re + (4 : ℂ).re)
  have h01 := hasMellin_sub h0.1 (h1.1.const_smul (4 : ℂ))
  have h012 := hasMellin_add h01.1 (h2.1.const_smul (6 : ℂ))
  have h0123 := hasMellin_sub h012.1 (h3.1.const_smul (4 : ℂ))
  have h_eq := hasMellin_add h0123.1 h4.1
  rw [← riesz4_eq_indicator_poly] at h_eq
  refine ⟨h_eq.1, ?_⟩
  rw [h_eq.2, h0123.2, h012.2, h01.2]
  simp only [mellin_const_smul, h0.2, h1.2, h2.2, h3.2, h4.2, riesz4Mellin]
  simp only [smul_eq_mul]
  have hwk : ∀ k : ℕ, w + k ≠ 0 := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [show (0 : ℝ) ≤ k by exact_mod_cast k.zero_le]
  field_simp [show w ≠ 0 by simpa using hwk 0, show w + 1 ≠ 0 by simpa using hwk 1,
    show w + 2 ≠ 0 by simpa using hwk 2, show w + 3 ≠ 0 by simpa using hwk 3, show w + 4 ≠ 0 by simpa using hwk 4]
  ring

/-- Exact Mellin transform evaluation for `riesz4` on `0 < w.re`. -/
theorem mellin_riesz4_eq {w : ℂ} (hw : 0 < w.re) :
    mellin (fun y => (riesz4 y : ℂ)) w = riesz4Mellin w := (hasMellin_riesz4 hw).2

/-- Pointwise vertical decay of `riesz4Mellin (σ + t * I)` on any right half-plane `σ > 0`. -/
theorem riesz4Mellin_norm_le_of_re_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 / σ) * (1 + t ^ 2)⁻¹ := by
  set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h_re_norm : ∀ k : ℝ, 0 ≤ k → σ + k ≤ ‖w + (k : ℂ)‖ := fun k hk => by
    have := Complex.abs_re_le_norm (w + (k : ℂ))
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    linarith [le_abs_self (σ + k)]
  have hw0 : σ ≤ ‖w‖ := by simpa using h_re_norm 0 le_rfl
  have hw3 : 3 ≤ ‖w + 3‖ := by linarith [show σ + 3 ≤ ‖w + 3‖ by simpa using h_re_norm 3 (by norm_num)]
  have hw4 : 4 ≤ ‖w + 4‖ := by linarith [show σ + 4 ≤ ‖w + 4‖ by simpa using h_re_norm 4 (by norm_num)]
  have hw1_sq : 1 + t ^ 2 ≤ ‖w + 1‖ ^ 2 := by
    rw [show w + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, norm_sq_add_ofReal_mul_I]; nlinarith
  have hw2_sq : 1 + t ^ 2 ≤ ‖w + 2‖ ^ 2 := by
    rw [show w + 2 = ((σ + 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, norm_sq_add_ofReal_mul_I]; nlinarith
  have hw12 : 1 + t ^ 2 ≤ ‖w + 1‖ * ‖w + 2‖ := by
    have hsq : (1 + t ^ 2) ^ 2 ≤ (‖w + 1‖ * ‖w + 2‖) ^ 2 := by
      rw [sq, mul_pow]; exact mul_le_mul hw1_sq hw2_sq (by positivity) (by positivity)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hden_ge : 12 * σ * (1 + t ^ 2) ≤ ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ := by
    simp only [norm_mul]
    calc 12 * σ * (1 + t ^ 2) = σ * (1 + t ^ 2) * 3 * 4 := by ring
      _ ≤ ‖w‖ * (‖w + 1‖ * ‖w + 2‖) * ‖w + 3‖ * ‖w + 4‖ := by gcongr
      _ = _ := by ring
  rw [riesz4Mellin, norm_div, show ‖(24 : ℂ)‖ = 24 by norm_num]
  calc 24 / ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖
      ≤ 24 / (12 * σ * (1 + t ^ 2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    _ = (2 / σ) * (1 + t ^ 2)⁻¹ := by field_simp [hσ.ne']; ring

/-- Vertical integrability of `riesz4Mellin` on any vertical line `Re(w) = σ > 0`. -/
theorem riesz4Mellin_verticalIntegrable {σ : ℝ} (hσ : 0 < σ) : VerticalIntegrable riesz4Mellin σ :=
  (integrable_inv_one_add_sq.const_mul (2 / σ)).mono'
    (continuous_riesz4Mellin_vertical (by linarith) hσ.ne').aestronglyMeasurable
    (Eventually.of_forall (riesz4Mellin_norm_le_of_re_pos hσ))

/-- Exact Mellin inversion identity for `riesz4` along any vertical line `σ > 0`. -/
theorem riesz4_mellinInv_eq {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (riesz4 (1 / x) : ℂ) := by
  have hy : 0 < 1 / x := div_pos one_pos hx
  have h_conv : MellinConvergent (fun y => (riesz4 y : ℂ)) σ := (hasMellin_riesz4 (by simpa using hσ : 0 < (σ : ℂ).re)).1
  have h_vert : VerticalIntegrable (mellin (fun y => (riesz4 y : ℂ))) σ :=
    (riesz4Mellin_verticalIntegrable hσ).congr (Eventually.of_forall fun t => (mellin_riesz4_eq (by simp [hσ])).symm)
  have h_cont : ContinuousAt (fun y => (riesz4 y : ℂ)) (1 / x) := by
    refine ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt (fun y : ℝ => ((max (1 - y) 0 : ℝ) ^ 4 : ℂ)) _) ?_
    filter_upwards [isOpen_Ioi.mem_nhds hy] with y (hy0 : y ∈ Set.Ioi 0)
    simp only [riesz4]; split_ifs with h
    · simp [max_eq_left (sub_nonneg.mpr h.2.le)]
    · have hge : 1 ≤ y := not_lt.mp fun hlt => h ⟨hy0, hlt⟩
      simp [max_eq_right (sub_nonpos.mpr hge)]
  have h_inv := mellinInv_mellin_eq σ (fun y => (riesz4 y : ℂ)) hy h_conv h_vert h_cont
  rw [mellinInv] at h_inv
  have h_congr :
      (∫ t : ℝ, ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) •
          mellin (fun y => (riesz4 y : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hpow : ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) = (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hx.le, one_div, Real.log_inv]
      push_cast; ring_nf
    rw [smul_eq_mul, hpow, mellin_riesz4_eq (by simp [hσ]), mul_comm]
  rw [h_congr, Complex.real_smul] at h_inv
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using h_inv

-- Section 2: Coupled vertical bound for `riesz4Mellin` on `[-1/2, -1/3]`

private lemma poly_sos_bound_80 (u : ℝ) :
    576 * (u + 3) ^ 4 * (1 + u ^ 2) ^ 2 ≤
      6400 * (4 / 81 + 1 / 2 * u ^ 2 + u ^ 4) * (9 / 4 + u ^ 2) * (25 / 4 + u ^ 2) * (49 / 4 + u ^ 2) := by
  rw [← sub_nonneg, show 6400 * (4 / 81 + 1 / 2 * u ^ 2 + u ^ 4) * (9 / 4 + u ^ 2) *
      (25 / 4 + u ^ 2) * (49 / 4 + u ^ 2) - 576 * (u + 3) ^ 4 * (1 + u ^ 2) ^ 2 =
    3888 * (8 * u - 1) ^ 2 + 65664 * u ^ 2 * (u - 1) ^ 2 + 38016 * u ^ 4 * (u - 1) ^ 2 +
      3456 * u ^ 6 * (u - 1) ^ 2 + (35104 / 9 : ℝ) + (12124978 / 81 : ℝ) * u ^ 2 +
      (103205180 / 81 : ℝ) * u ^ 4 + (60700432 / 81 : ℝ) * u ^ 6 + 131968 * u ^ 8 + 6400 * u ^ 10 by ring]
  positivity

/-- Sharp rational vertical bound `‖riesz4Mellin (σ + t * I)‖ * (|t| + 3)^2 ≤ 80 / (1 + t^2)`
    uniformly for `σ ∈ [-1/2, -1/3]`. -/
theorem riesz4Mellin_norm_mul_sq_le {σ : ℝ} (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ)) (t : ℝ) :
    ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2 ≤ 80 / (1 + t ^ 2) := by
  set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hσ_lo := hσ.1; have hσ_hi := hσ.2
  have hprod_re : (4 / 81 : ℝ) ≤ σ ^ 2 * (σ + 1) ^ 2 := by
    have hsq : (σ + 1 / 2) ^ 2 ≤ (1 / 6) ^ 2 := by nlinarith
    have hneg : σ * (σ + 1) ≤ -2 / 9 := by linarith [show σ * (σ + 1) = (σ + 1 / 2) ^ 2 - 1 / 4 by ring]
    have hsq2 : (2 / 9 : ℝ) ^ 2 ≤ (σ * (σ + 1)) ^ 2 := by nlinarith
    linarith [show σ ^ 2 * (σ + 1) ^ 2 = (σ * (σ + 1)) ^ 2 by ring]
  have hsum_re : (1 / 2 : ℝ) ≤ σ ^ 2 + (σ + 1) ^ 2 := by
    linarith [sq_nonneg (σ + 1 / 2), show σ ^ 2 + (σ + 1) ^ 2 = 2 * (σ + 1 / 2) ^ 2 + 1 / 2 by ring]
  have hw01_sq : 4 / 81 + 1 / 2 * t ^ 2 + t ^ 4 ≤ ‖w‖ ^ 2 * ‖w + 1‖ ^ 2 := by
    rw [norm_sq_add_ofReal_mul_I, show w + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring,
      norm_sq_add_ofReal_mul_I, show (σ ^ 2 + t ^ 2) * ((σ + 1) ^ 2 + t ^ 2) =
        σ ^ 2 * (σ + 1) ^ 2 + (σ ^ 2 + (σ + 1) ^ 2) * t ^ 2 + t ^ 4 by ring]
    nlinarith [sq_nonneg t]
  have hw_sq_shift : ∀ c k : ℝ, 0 ≤ c → c ≤ σ + k → c ^ 2 + t ^ 2 ≤ ‖w + (k : ℂ)‖ ^ 2 := fun c k hc hck => by
    rw [show w + (k : ℂ) = ((σ + k : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, norm_sq_add_ofReal_mul_I]
    have hsq : c ^ 2 ≤ (σ + k) ^ 2 := by nlinarith
    linarith
  have hw2_sq : 9 / 4 + t ^ 2 ≤ ‖w + 2‖ ^ 2 := by simpa [show ((3 / 2 : ℝ) ^ 2) = 9 / 4 by norm_num] using hw_sq_shift (3 / 2) 2 (by norm_num) (by linarith)
  have hw3_sq : 25 / 4 + t ^ 2 ≤ ‖w + 3‖ ^ 2 := by simpa [show ((5 / 2 : ℝ) ^ 2) = 25 / 4 by norm_num] using hw_sq_shift (5 / 2) 3 (by norm_num) (by linarith)
  have hw4_sq : 49 / 4 + t ^ 2 ≤ ‖w + 4‖ ^ 2 := by simpa [show ((7 / 2 : ℝ) ^ 2) = 49 / 4 by norm_num] using hw_sq_shift (7 / 2) 4 (by norm_num) (by linarith)
  have hnorm_sq_ge : (4 / 81 + 1 / 2 * t ^ 2 + t ^ 4) * (9 / 4 + t ^ 2) * (25 / 4 + t ^ 2) * (49 / 4 + t ^ 2) ≤
      ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ ^ 2 := by
    simp only [norm_mul, mul_pow]
    calc _ ≤ (‖w‖ ^ 2 * ‖w + 1‖ ^ 2) * ‖w + 2‖ ^ 2 * ‖w + 3‖ ^ 2 * ‖w + 4‖ ^ 2 := by gcongr
      _ = _ := by ring
  have h_poly := poly_sos_bound_80 |t|
  rw [show |t| ^ 4 = t ^ 4 by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring, sq_abs] at h_poly
  have hsq_le : (24 * (|t| + 3) ^ 2 * (1 + t ^ 2)) ^ 2 ≤ (80 * ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖) ^ 2 := by
    calc (24 * (|t| + 3) ^ 2 * (1 + t ^ 2)) ^ 2 = 576 * (|t| + 3) ^ 4 * (1 + t ^ 2) ^ 2 := by ring
      _ ≤ 6400 * (4 / 81 + 1 / 2 * t ^ 2 + t ^ 4) * (9 / 4 + t ^ 2) * (25 / 4 + t ^ 2) * (49 / 4 + t ^ 2) := h_poly
      _ = 6400 * ((4 / 81 + 1 / 2 * t ^ 2 + t ^ 4) * (9 / 4 + t ^ 2) * (25 / 4 + t ^ 2) * (49 / 4 + t ^ 2)) := by ring
      _ ≤ 6400 * ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq_ge (by positivity)
      _ = _ := by ring
  have hlin : 24 * (|t| + 3) ^ 2 * (1 + t ^ 2) ≤ 80 * ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have hden_pos : 0 < ‖w * (w + 1) * (w + 2) * (w + 3) * (w + 4)‖ := by
    have := lt_of_lt_of_le (by positivity) hnorm_sq_ge; nlinarith [norm_nonneg (w * (w + 1) * (w + 2) * (w + 3) * (w + 4))]
  rw [riesz4Mellin, norm_div, show ‖(24 : ℂ)‖ = 24 by norm_num, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by positivity)]
  linarith

/-- Uniform vertical `L¹` bound for `‖riesz4Mellin (σ + t * I)‖ * (|t| + 3)^2` on `[-1/2, -1/3]`. -/
theorem riesz4Mellin_vertical_integral_bound {σ : ℝ} (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ)) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2 ≤ 50 := by
  have hcont := (continuous_riesz4Mellin_vertical (by linarith [hσ.1]) (by linarith [hσ.2])).norm.mul
    (by fun_prop : Continuous fun t : ℝ => (|t| + 3) ^ 2)
  have hdom : Integrable (fun t : ℝ => 80 * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul 80
  have hint : Integrable (fun t : ℝ => ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) :=
    hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      simpa only [div_eq_mul_inv] using riesz4Mellin_norm_mul_sq_le hσ t)
  have h_le_int : (∫ t : ℝ, ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) ≤ 80 * Real.pi := by
    calc _ ≤ ∫ t : ℝ, 80 * (1 + t ^ 2)⁻¹ := integral_mono hint hdom fun t => by
            simpa only [div_eq_mul_inv] using riesz4Mellin_norm_mul_sq_le hσ t
      _ = 80 * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  calc (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖riesz4Mellin ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2
      ≤ (1 / (2 * Real.pi)) * (80 * Real.pi) := mul_le_mul_of_nonneg_left h_le_int (by positivity)
    _ = 40 := by field_simp [Real.pi_ne_zero]; norm_num
    _ ≤ 50 := by norm_num

-- Section 3: Exact Perron formula for `LSeries` with `riesz4` weight

/-- Exact `riesz4`-weighted Perron identity for an `LSeries` inside its half-plane of
    absolute convergence (`LSeries.abscissaOfAbsConv a < s₀.re + 3`). -/
theorem riesz4_LSeries_perron_eq_vertical_integral {a : ℕ → ℂ} {s₀ : ℂ} {X : ℝ}
    (hX : 1 ≤ X) (ha : LSeries.abscissaOfAbsConv a < (s₀.re + 3 : ℝ)) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, LSeries a (s₀ + (3 + (t : ℂ) * Complex.I)) *
          riesz4Mellin (3 + (t : ℂ) * Complex.I) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (n : ℂ) ^ (-s₀) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hs_base : LSeriesSummable a (s₀ + 3) := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using ha)
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a (s₀ + (3 + (t : ℂ) * Complex.I)) n *
      riesz4Mellin (3 + (t : ℂ) * Complex.I) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I)
  have hF_norm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ ≤ (‖LSeries.term a (s₀ + 3) n‖ * X ^ 3 * (2 / 3)) * (1 + t ^ 2)⁻¹ := fun n t => by
    dsimp only [F]; rw [norm_mul, norm_mul]
    rw [(show ‖LSeries.term a (s₀ + (3 + (t : ℂ) * Complex.I)) n‖ = ‖LSeries.term a (s₀ + 3) n‖ by simp [LSeries.norm_term_eq]),
      (show ‖(X : ℂ) ^ (3 + (t : ℂ) * Complex.I)‖ = X ^ 3 by rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simp)]
    have hM_le : ‖riesz4Mellin (3 + (t : ℂ) * Complex.I)‖ ≤ (2 / 3) * (1 + t ^ 2)⁻¹ := by
      simpa using riesz4Mellin_norm_le_of_re_pos (by norm_num : (0 : ℝ) < 3) t
    calc ‖LSeries.term a (s₀ + 3) n‖ * ‖riesz4Mellin (3 + (t : ℂ) * Complex.I)‖ * X ^ 3
        ≤ ‖LSeries.term a (s₀ + 3) n‖ * ((2 / 3) * (1 + t ^ 2)⁻¹) * X ^ 3 := by gcongr
      _ = (‖LSeries.term a (s₀ + 3) n‖ * X ^ 3 * (2 / 3)) * (1 + t ^ 2)⁻¹ := by ring
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    have hcont : Continuous (F n) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [F, LSeries.term_zero, zero_mul]; exact continuous_const
      · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have h_term : Continuous (fun t : ℝ => LSeries.term a (s₀ + (3 + (t : ℂ) * Complex.I)) n) := by
          simp_rw [LSeries.term_of_ne_zero hn]
          exact continuous_const.div (continuous_iff_continuousAt.mpr fun t => (continuousAt_const_cpow hnC).comp (by fun_prop))
            fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
        have hM_cont := continuous_riesz4Mellin_vertical (σ := 3) (by norm_num) (by norm_num)
        simp only [Complex.ofReal_ofNat] at hM_cont
        exact (h_term.mul hM_cont).mul
          (continuous_iff_continuousAt.mpr fun t => (continuousAt_const_cpow hX0).comp (by fun_prop))
    exact (integrable_inv_one_add_sq.const_mul (‖LSeries.term a (s₀ + 3) n‖ * X ^ 3 * (2 / 3))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall (hF_norm n))
  have hF_sum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ t : ℝ, ‖F n t‖ ≤ ∫ t : ℝ, (‖LSeries.term a (s₀ + 3) n‖ * X ^ 3 * (2 / 3)) * (1 + t ^ 2)⁻¹ :=
            integral_mono (hF_int n).norm (integrable_inv_one_add_sq.const_mul _) (hF_norm n)
        _ = ‖LSeries.term a (s₀ + 3) n‖ * (X ^ 3 * (2 / 3) * Real.pi) := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring)
      ((summable_norm_iff.mpr hs_base).mul_right _)
  rw [show (fun t : ℝ => LSeries a (s₀ + (3 + (t : ℂ) * Complex.I)) * riesz4Mellin (3 + (t : ℂ) * Complex.I) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I)) =
      fun t : ℝ => ∑' n : ℕ, F n t from funext fun t => by unfold LSeries; rw [← tsum_mul_right, ← tsum_mul_right],
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have h_term_eval : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ Finset.Icc 1 ⌊X⌋₊ then a n * (n : ℂ) ^ (-s₀) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ) else 0 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero]
    · have hn_pos := Nat.pos_of_ne_zero hn; have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn; have h_Xn_pos : 0 < X / n := div_pos hX_pos hnR_pos
      have hFn : ∀ t : ℝ, F n t = (a n * (n : ℂ) ^ (-s₀)) *
          (riesz4Mellin (3 + (t : ℂ) * Complex.I) * ((X / (n : ℝ) : ℝ) : ℂ) ^ (3 + (t : ℂ) * Complex.I)) := fun t => by
        dsimp only [F]; rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        have h_split : (n : ℂ) ^ (-(s₀ + (3 + (t : ℂ) * Complex.I))) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I) =
            (n : ℂ) ^ (-s₀) * ((X / (n : ℝ) : ℝ) : ℂ) ^ (3 + (t : ℂ) * Complex.I) := by
          rw [show -(s₀ + (3 + (t : ℂ) * Complex.I)) = -s₀ + -(3 + (t : ℂ) * Complex.I) by ring, Complex.cpow_add _ _ hnC, mul_assoc]; congr 1
          rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hX0,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h_Xn_pos.ne'), ← Complex.exp_add,
            ← Complex.ofReal_natCast n, ← Complex.ofReal_log hnR_pos.le, ← Complex.ofReal_log hX_pos.le,
            ← Complex.ofReal_log h_Xn_pos.le, Real.log_div hX_pos.ne' hnR_pos.ne']
          congr 1; push_cast; ring
        calc _ = a n * riesz4Mellin (3 + (t : ℂ) * Complex.I) *
              ((n : ℂ) ^ (-(s₀ + (3 + (t : ℂ) * Complex.I))) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [h_split]; ring
      simp_rw [hFn]; rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc]
      have h_inv := riesz4_mellinInv_eq h_Xn_pos (by norm_num : (0 : ℝ) < 3)
      rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num] at h_inv
      rw [h_inv, (show 1 / (X / (n : ℝ)) = (n : ℝ) / X by field_simp [hX_pos.ne', hnR_pos.ne'])]
      split_ifs with hmem
      · rfl
      · have hgt : ⌊X⌋₊ < n := by rw [Finset.mem_Icc, not_and, not_le] at hmem; exact hmem (Nat.succ_le_of_lt hn_pos)
        have h_ge1 : 1 ≤ (n : ℝ) / X := (one_le_div hX_pos).mpr (Nat.lt_of_floor_lt hgt).le
        simp [riesz4, show ¬ (0 < (n : ℝ) / X ∧ (n : ℝ) / X < 1) from fun h => not_lt.mpr h_ge1 h.2]
  simp_rw [h_term_eval]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => by simp only [hn, ↓reduceIte])]
  exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]

-- Section 4: Unbounded contour shift (holomorphic & simple-pole peeling)

private lemma integrable_of_continuous_of_tail_inv_one_add_sq {f : ℝ → ℂ} {C T₀ : ℝ}
    (_hC : 0 ≤ C) (_hT₀ : 0 ≤ T₀) (hf_cont : Continuous f)
    (hf_tail : ∀ t : ℝ, T₀ ≤ |t| → ‖f t‖ ≤ C / (1 + t ^ 2)) : Integrable f := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.continuousOn (s := Set.Icc (-T₀) T₀))
  set K : ℝ := max C (max M 0 * (1 + T₀ ^ 2))
  refine (integrable_inv_one_add_sq.const_mul K).mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rcases le_or_gt T₀ |t| with ht | ht
  · exact (hf_tail t ht).trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have ht_mem : t ∈ Set.Icc (-T₀) T₀ := abs_le.mp ht.le
    have ht2 : t ^ 2 ≤ T₀ ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
    have h1t : 1 + t ^ 2 ≤ 1 + T₀ ^ 2 := by linarith
    calc ‖f t‖ ≤ max M 0 := (hM t ht_mem).trans (le_max_left _ _)
      _ = (max M 0 * (1 + t ^ 2)) / (1 + t ^ 2) := by field_simp [show (1 + t ^ 2) ≠ 0 by positivity]
      _ ≤ (max M 0 * (1 + T₀ ^ 2)) / (1 + t ^ 2) := by gcongr
      _ ≤ K / (1 + t ^ 2) := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = K * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

private lemma integrable_vertical_of_tail {f : ℂ → ℂ} {x₁ x₂ σ C T₀ : ℝ}
    (hC : 0 ≤ C) (hT₀ : 0 ≤ T₀) (hσm : σ ∈ Set.Icc x₁ x₂)
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂})
    (hf_tail : ∀ (s t : ℝ), s ∈ Set.Icc x₁ x₂ → T₀ ≤ |t| → ‖f ((s : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
  integrable_of_continuous_of_tail_inv_one_add_sq hC hT₀
    (hf_diff.continuousOn.comp_continuous (by fun_prop) fun _ => by simpa using hσm)
    (fun t ht => hf_tail σ t hσm ht)

private lemma tendsto_zero_strip_im_atTop_of_tail {f : ℂ → ℂ} {x₁ x₂ C T₀ : ℝ}
    (hx : x₁ ≤ x₂) (_hT₀ : 0 ≤ T₀)
    (hf_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc x₁ x₂ → T₀ ≤ |t| → ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    Tendsto f (comap Complex.im atTop ⊓ 𝓟 ([[x₁, x₂]] ×ℂ univ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_bound_lim : Tendsto (fun t : ℝ => C / (1 + t ^ 2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h_bound_lim.comp (tendsto_comap.mono_left inf_le_left))
  have h_re : ∀ᶠ z : ℂ in comap Complex.im atTop ⊓ 𝓟 ([[x₁, x₂]] ×ℂ univ), z.re ∈ Set.Icc x₁ x₂ :=
    mem_inf_of_right (by
      filter_upwards [mem_principal_self ([[x₁, x₂]] ×ℂ univ)] with z hz
      rw [Complex.mem_reProdIm, Set.uIcc_of_le hx] at hz; exact hz.1)
  filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop T₀)), h_re] with z hz_im hz_re
  simpa only [Function.comp_apply, ← (Complex.re_add_im z).symm] using
    hf_tail z.re z.im hz_re (hz_im.trans (le_abs_self z.im))

private lemma unbounded_rect_upper_eq_zero {f : ℂ → ℂ} {x₁ x₂ C T₀ : ℝ}
    (hx : x₁ ≤ x₂) (hC : 0 ≤ C) (hT₀ : 0 ≤ T₀)
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂})
    (hf_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc x₁ x₂ → T₀ ≤ |t| → ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    (∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (0 : ℝ) * Complex.I)) +
        Complex.I * (∫ t : ℝ in Ioi 0, f ((x₂ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ in Ioi 0, f ((x₁ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  have hcont : ContinuousOn f ([[x₁, x₂]] ×ℂ Set.Ici 0) :=
    hf_diff.continuousOn.mono fun w hw => by rw [Set.uIcc_of_le hx, Complex.mem_reProdIm] at hw; exact hw.1
  have hdiff : ∀ x ∈ (Ioo (min x₁ x₂) (max x₁ x₂) ×ℂ Ioi 0) \ ∅, DifferentiableAt ℂ f x := fun x hmem =>
    hf_diff.differentiableAt (mem_nhds_iff.mpr ⟨_, fun w hw => by
      rw [Complex.mem_reProdIm, min_eq_left hx, max_eq_right hx] at hw; exact ⟨hw.1.1.le, hw.1.2.le⟩,
      isOpen_Ioo.reProdIm isOpen_Ioi, hmem.1⟩)
  simpa only [smul_eq_mul] using
    Complex.integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (f := f) (x₁ := x₁) (x₂ := x₂) 0 hcont ∅ countable_empty hdiff
      (integrable_vertical_of_tail hC hT₀ ⟨le_rfl, hx⟩ hf_diff hf_tail).integrableOn
      (integrable_vertical_of_tail hC hT₀ ⟨hx, le_rfl⟩ hf_diff hf_tail).integrableOn
      (tendsto_zero_strip_im_atTop_of_tail hx hT₀ hf_tail)

/-- General tail-decay holomorphic contour shift on the vertical strip `[σ_L, 3] × i ℝ`. -/
theorem riesz4_contour_shift_holomorphic_of_tail {H : ℂ → ℂ} {σ_L C T₀ : ℝ}
    (hσ : σ_L ≤ 3) (hC : 0 ≤ C) (hT₀ : 0 ≤ T₀)
    (hH_diff : DifferentiableOn ℂ H {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3})
    (hH_decay : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → T₀ ≤ |t| → ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    ∫ t : ℝ, H (3 + (t : ℂ) * Complex.I) = ∫ t : ℝ, H ((σ_L : ℂ) + (t : ℂ) * Complex.I) := by
  have hint_L := integrable_vertical_of_tail hC hT₀ ⟨le_rfl, hσ⟩ hH_diff hH_decay
  have hint_R : Integrable (fun t : ℝ => H (3 + (t : ℂ) * Complex.I)) := by
    simpa using integrable_vertical_of_tail hC hT₀ ⟨hσ, le_rfl⟩ hH_diff hH_decay
  have h_upper := unbounded_rect_upper_eq_zero hσ hC hT₀ hH_diff hH_decay
  let G : ℂ → ℂ := fun z => H (-z)
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | -3 ≤ w.re ∧ w.re ≤ -σ_L} :=
    hH_diff.comp (differentiable_neg.differentiableOn) fun w hw => by
      simp only [Set.mem_ofPred_eq, Complex.neg_re] at *; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hG_decay : ∀ (σ t : ℝ), σ ∈ Set.Icc (-3) (-σ_L) → T₀ ≤ |t| → ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := fun σ t hσm ht => by
    rw [show G ((σ : ℂ) + (t : ℂ) * Complex.I) = H (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by dsimp only [G]; congr 1; push_cast; ring]
    simpa [neg_sq] using hH_decay (-σ) (-t) ⟨by linarith [hσm.2], by linarith [hσm.1]⟩ (by simpa [abs_neg] using ht)
  have h_lower := unbounded_rect_upper_eq_zero (by linarith : -3 ≤ -σ_L) hC hT₀ hG_diff hG_decay
  have h_horiz : (∫ x : ℝ in (-3 : ℝ)..(-σ_L), G ((x : ℂ) + (0 : ℝ) * Complex.I)) = ∫ x : ℝ in σ_L..3, H ((x : ℂ) + (0 : ℝ) * Complex.I) := by
    simp_rw [show ∀ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I) = H (((-x : ℝ) : ℂ) + (0 : ℝ) * Complex.I) from fun x => by dsimp only [G]; congr 1; push_cast; ring]
    simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := -3) (b := -σ_L) fun x : ℝ => H ((x : ℂ) + (0 : ℝ) * Complex.I))
  have h_vert : ∀ x : ℝ, (∫ t : ℝ in Ioi 0, G ((-x : ℝ) + (t : ℂ) * Complex.I)) = ∫ t : ℝ in Iic 0, H ((x : ℂ) + (t : ℂ) * Complex.I) := fun x => by
    rw [show (fun t : ℝ => G ((-x : ℝ) + (t : ℂ) * Complex.I)) = fun t : ℝ => H ((x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) from
      funext fun t => by dsimp only [G]; congr 1; push_cast; ring,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self, integral_Iic_eq_integral_Iio,
      ← integral_indicator measurableSet_Iio]
    congr 1; ext t; simp only [Set.indicator_apply, Set.mem_Ioi, neg_pos, Set.mem_Iio, neg_neg]
  rw [h_horiz, h_vert σ_L, h_vert 3] at h_lower
  have h_split_R := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_R.integrableOn hint_R.integrableOn
  have h_split_L := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_L.integrableOn hint_L.integrableOn
  have h_diff_eq : Complex.I * ∫ t : ℝ, H (3 + (t : ℂ) * Complex.I) = Complex.I * ∫ t : ℝ, H ((σ_L : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← h_split_R, ← h_split_L]
    have h_u : (∫ x : ℝ in σ_L..3, H ((x : ℂ) + (0 : ℝ) * Complex.I)) + Complex.I * (∫ t : ℝ in Ioi 0, H (3 + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ in Ioi 0, H ((σ_L : ℂ) + (t : ℂ) * Complex.I)) = 0 := by simpa using h_upper
    have h_l : (∫ x : ℝ in σ_L..3, H ((x : ℂ) + (0 : ℝ) * Complex.I)) + Complex.I * (∫ t : ℝ in Iic 0, H ((σ_L : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ in Iic 0, H (3 + (t : ℂ) * Complex.I)) = 0 := by simpa using h_lower
    linear_combination h_u - h_l
  exact mul_left_cancel₀ Complex.I_ne_zero h_diff_eq

/-- Holomorphic vertical contour shift on `[σ_L, 3]` under `(1 + |t|)^(-3)` decay. -/
theorem riesz4_contour_shift_holomorphic {H : ℂ → ℂ} {σ_L C : ℝ} (hσ : σ_L ≤ 3)
    (hH_diff : DifferentiableOn ℂ H {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3})
    (hH_decay : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (-3 : ℝ)) :
    ∫ t : ℝ, H (3 + (t : ℂ) * Complex.I) = ∫ t : ℝ, H ((σ_L : ℂ) + (t : ℂ) * Complex.I) := by
  have hC : 0 ≤ C := by have h0 := hH_decay 3 0 ⟨hσ, le_rfl⟩; simp at h0; exact (norm_nonneg _).trans h0
  refine riesz4_contour_shift_holomorphic_of_tail hσ hC le_rfl hH_diff fun σ t hσm _ => ?_
  have h_rpow : (1 + |t|) ^ (-3 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
    have h2 : 1 + t ^ 2 ≤ (1 + |t|) ^ 3 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, sq_nonneg |t|]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact inv_anti₀ (by positivity) h2
  calc ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (-3 : ℝ) := hH_decay σ t hσm
    _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h_rpow hC
    _ = C / (1 + t ^ 2) := (div_eq_mul_inv C _).symm

/-- Rational pole-peeling kernel `A₀ / (w - w₀) * ((w₀ + 1) / (w + 1))^2`. -/
def poleKernel (A₀ w₀ w : ℂ) : ℂ := A₀ / (w - w₀) * ((w₀ + 1) / (w + 1)) ^ 2

/-- Exact partial-fraction decomposition of `poleKernel`. -/
theorem poleKernel_partial_fractions (A₀ w₀ w : ℂ) (hw₀ : w ≠ w₀) (hw1 : w ≠ -1) :
    poleKernel A₀ w₀ w = A₀ * (1 / (w - w₀) - 1 / (w + 1) - (w₀ + 1) / (w + 1) ^ 2) := by
  have h1 : w - w₀ ≠ 0 := sub_ne_zero.mpr hw₀
  have h2 : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
  unfold poleKernel; field_simp [h1, h2]; ring

private lemma integrable_inv_sq_vertical {σ : ℝ} (hσ : -1 < σ) :
    Integrable (fun t : ℝ => (((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)⁻¹) := by
  have hcont : Continuous (fun t : ℝ => (((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t => pow_ne_zero 2 fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
  set K : ℝ := (min 1 ((σ + 1) ^ 2))⁻¹
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_inv, norm_pow, show (σ : ℂ) + 1 + (t : ℂ) * Complex.I = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring,
    norm_sq_add_ofReal_mul_I]
  have hle : min 1 ((σ + 1) ^ 2) * (1 + t ^ 2) ≤ (σ + 1) ^ 2 + t ^ 2 := by
    have hm1 := min_le_left 1 ((σ + 1) ^ 2); have hm2 := min_le_right 1 ((σ + 1) ^ 2); nlinarith [sq_nonneg t]
  simpa only [K, mul_inv] using inv_anti₀ (mul_pos (lt_min zero_lt_one (sq_pos_of_pos (by linarith))) (by positivity : 0 < 1 + t ^ 2)) hle

private lemma integral_inv_add_sq_eq_zero {σ : ℝ} (hσ : -1 < σ) :
    ∫ t : ℝ, (((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)⁻¹ = 0 := by
  let Φ : ℝ → ℂ := fun t => Complex.I * ((σ : ℂ) + 1 + (t : ℂ) * Complex.I)⁻¹
  have h_ne : ∀ t : ℝ, (σ : ℂ) + 1 + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith
  have h_deriv : ∀ t : ℝ, HasDerivAt Φ ((((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)⁻¹) t := fun t => by
    have h_lin : HasDerivAt (fun x : ℝ => (σ : ℂ) + 1 + (x : ℂ) * Complex.I) Complex.I t := by
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_add ((σ : ℂ) + 1)).comp_ofReal
    refine ((h_lin.inv (h_ne t)).const_mul Complex.I).congr_deriv ?_
    calc Complex.I * (-Complex.I / ((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)
        = -(Complex.I * Complex.I) / ((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2 := by ring
      _ = (((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)⁻¹ := by rw [Complex.I_mul_I, neg_neg, one_div]
  have h_tend : ∀ {l : Filter ℝ}, Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0) → (∀ᶠ t : ℝ in l, t ≠ 0) → Tendsto Φ l (𝓝 0) :=
    fun {l} hl ht0 => by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (ht0.mono fun t ht => ?_) hl
      dsimp only [Φ]; rw [norm_mul, Complex.norm_I, one_mul, norm_inv]
      have hsq : |t| ^ 2 ≤ ‖(σ : ℂ) + 1 + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [show (σ : ℂ) + 1 + (t : ℂ) * Complex.I = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring,
          norm_sq_add_ofReal_mul_I, sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact inv_anti₀ (abs_pos.mpr ht) (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq)
  have h_top : Tendsto Φ atTop (𝓝 0) := h_tend ((tendsto_inv_atTop_zero (𝕜 := ℝ)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => by simp [abs_of_pos ht]))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h => h.ne')
  have h_bot_inv : Tendsto (fun t : ℝ => |t|⁻¹) atBot (𝓝 0) := by
    have h_neg : Tendsto (fun t : ℝ => -t⁻¹) atBot (𝓝 0) := by simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).neg
    exact h_neg.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun t ht => by simp [abs_of_neg ht])
  have h_bot : Tendsto Φ atBot (𝓝 0) := h_tend h_bot_inv ((eventually_lt_atBot (0 : ℝ)).mono fun _ h => h.ne)
  simpa using integral_of_hasDerivAt_of_tendsto h_deriv (integrable_inv_sq_vertical hσ) h_bot h_top

private lemma integral_real_div_sq_add_sq {c b : ℝ} (hc : c ≠ 0) :
    Integrable (fun t : ℝ => c / (c ^ 2 + (t - b) ^ 2)) ∧
      ∫ t : ℝ, c / (c ^ 2 + (t - b) ^ 2) = if 0 < c then Real.pi else -Real.pi := by
  have hfun : (fun t : ℝ => c / (c ^ 2 + t ^ 2)) = fun t : ℝ => c⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ :=
    funext fun t => by field_simp [hc]
  have hint0 : Integrable (fun t : ℝ => c / (c ^ 2 + t ^ 2)) := by
    rw [hfun]; exact (integrable_inv_one_add_mul_sq (inv_ne_zero hc)).const_mul c⁻¹
  refine ⟨by simpa [sub_eq_add_neg, add_comm] using hint0.comp_add_left (-b), ?_⟩
  have hshift : ∫ t : ℝ, c / (c ^ 2 + (t - b) ^ 2) = ∫ t : ℝ, c / (c ^ 2 + t ^ 2) := by
    simpa [sub_eq_add_neg, add_comm] using integral_add_left_eq_self (f := fun t : ℝ => c / (c ^ 2 + t ^ 2)) (-b)
  rw [hshift, hfun, integral_const_mul, integral_univ_inv_one_add_mul_sq c⁻¹]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · split_ifs
    · linarith
    · rw [abs_of_neg (inv_lt_zero.mpr hneg)]; field_simp [hc]
  · split_ifs
    · rw [abs_of_pos (inv_pos.mpr hpos)]; field_simp [hc]
    · linarith

private lemma tendsto_log_ratio_of_inv_zero {u v b : ℝ} {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) (ht0 : ∀ᶠ t in l, t ≠ 0) :
    Tendsto (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((v ^ 2 + t ^ 2) / (u ^ 2 + (t - b) ^ 2))) l (𝓝 0) := by
  have h_num : Tendsto (fun t : ℝ => v ^ 2 * t⁻¹ ^ 2 + 1) l (𝓝 1) := by simpa using ((hl.pow 2).const_mul (v ^ 2)).add tendsto_const_nhds
  have h_den : Tendsto (fun t : ℝ => u ^ 2 * t⁻¹ ^ 2 + (1 - b * t⁻¹) ^ 2) l (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (1 - b * t⁻¹) ^ 2) l (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl.const_mul b)).pow 2
    simpa using ((hl.pow 2).const_mul (u ^ 2)).add h1
  have h_div : Tendsto (fun t : ℝ => (v ^ 2 * t⁻¹ ^ 2 + 1) / (u ^ 2 * t⁻¹ ^ 2 + (1 - b * t⁻¹) ^ 2)) l (𝓝 1) := by
    convert h_num.div h_den one_ne_zero; norm_num
  have h_arg : Tendsto (fun t : ℝ => (v ^ 2 + t ^ 2) / (u ^ 2 + (t - b) ^ 2)) l (𝓝 1) :=
    h_div.congr' (ht0.mono fun t ht => by field_simp [ht])
  simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h_arg).const_mul (1 / 2 : ℝ)

private lemma integral_im_diff_eq_zero {u v b : ℝ} (hu : u ≠ 0) (hv : 0 < v)
    (hint : Integrable (fun t : ℝ => t / (v ^ 2 + t ^ 2) - (t - b) / (u ^ 2 + (t - b) ^ 2))) :
    ∫ t : ℝ, (t / (v ^ 2 + t ^ 2) - (t - b) / (u ^ 2 + (t - b) ^ 2)) = 0 := by
  let Ψ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((v ^ 2 + t ^ 2) / (u ^ 2 + (t - b) ^ 2))
  have h_deriv : ∀ t : ℝ, HasDerivAt Ψ (t / (v ^ 2 + t ^ 2) - (t - b) / (u ^ 2 + (t - b) ^ 2)) t := fun t => by
    have hA_pos : 0 < v ^ 2 + t ^ 2 := by positivity
    have hB_pos : 0 < u ^ 2 + (t - b) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
    have hA : HasDerivAt (fun x : ℝ => v ^ 2 + x ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t).const_add (v ^ 2)
    have hB : HasDerivAt (fun x : ℝ => u ^ 2 + (x - b) ^ 2) (2 * (t - b)) t := by
      simpa using (((hasDerivAt_id t).sub_const b).pow 2).const_add (u ^ 2)
    refine ((((hA.log hA_pos.ne').sub (hB.log hB_pos.ne')).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by
        dsimp only [Ψ, Pi.sub_apply]
        rw [Real.log_div (by positivity) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)).ne'])).congr_deriv ?_
    field_simp [hA_pos.ne', hB_pos.ne']
  simpa using integral_of_hasDerivAt_of_tendsto h_deriv hint
    (tendsto_log_ratio_of_inv_zero tendsto_inv_atBot_zero ((eventually_lt_atBot (0 : ℝ)).mono fun _ h => h.ne))
    (tendsto_log_ratio_of_inv_zero tendsto_inv_atTop_zero ((eventually_gt_atTop (0 : ℝ)).mono fun _ h => h.ne'))

private lemma pole_diff_integrable {σ a b : ℝ} (hσ1 : -1 < σ) (hσa : σ ≠ a) :
    Integrable (fun t : ℝ =>
      1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) - 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)) := by
  set u : ℝ := σ - a; set v : ℝ := σ + 1; have hu : u ≠ 0 := sub_ne_zero.mpr hσa
  let f : ℝ → ℂ := fun t =>
    1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) - 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)
  have hcont : Continuous f := Continuous.sub
    (continuous_const.div (by fun_prop) fun t h0 => by have := congrArg Complex.re h0; simp at this; exact hσa (by linarith))
    (continuous_const.div (by fun_prop) fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith)
  refine integrable_of_continuous_of_tail_inv_one_add_sq (by positivity) (by positivity) hcont (T₀ := 2 * |b| + 1)
    (C := 4 * ‖((v - u : ℝ) : ℂ) + (b : ℂ) * Complex.I‖) fun t ht => ?_
  change ‖f t‖ ≤ _
  have ht1 : 1 ≤ |t| := le_trans (by linarith [abs_nonneg b]) ht
  have htb : |t| / 2 ≤ |t - b| := by linarith [abs_sub_abs_le_abs_sub t b, show 2 * |b| ≤ |t| by linarith]
  have h1_norm : (1 / 8 : ℝ) * (1 + t ^ 2) ≤ ‖(u : ℂ) + ((t - b : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
    rw [norm_sq_add_ofReal_mul_I]
    have hsq1 : t ^ 2 / 4 ≤ (t - b) ^ 2 := by rw [← sq_abs (t - b), ← sq_abs t]; nlinarith [abs_nonneg t]
    have hsq2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    linarith [sq_nonneg u]
  have h2_norm : (1 / 2 : ℝ) * (1 + t ^ 2) ≤ ‖(v : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [norm_sq_add_ofReal_mul_I]; have hsq2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    linarith [sq_nonneg v]
  have hden_ge : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(u : ℂ) + ((t - b : ℝ) : ℂ) * Complex.I‖ * ‖(v : ℂ) + (t : ℂ) * Complex.I‖ := by
    have hsq : ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ 2 ≤ (‖(u : ℂ) + ((t - b : ℝ) : ℂ) * Complex.I‖ * ‖(v : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 := by
      calc _ = ((1 / 8 : ℝ) * (1 + t ^ 2)) * ((1 / 2 : ℝ) * (1 + t ^ 2)) := by ring
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul h1_norm h2_norm (by positivity) (by positivity)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hz1_ne : (u : ℂ) + ((t - b : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 => hu (by have := congrArg Complex.re h0; simpa using this)
  have hz2_ne : (v : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
  have hf_eq : f t = (((v - u : ℝ) : ℂ) + (b : ℂ) * Complex.I) /
      (((u : ℂ) + ((t - b : ℝ) : ℂ) * Complex.I) * ((v : ℂ) + (t : ℂ) * Complex.I)) := by
    dsimp only [f]
    rw [show (σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I) = (u : ℂ) + ((t - b : ℝ) : ℂ) * Complex.I by push_cast [u]; ring,
      show (σ : ℂ) + (t : ℂ) * Complex.I + 1 = (v : ℂ) + (t : ℂ) * Complex.I by push_cast [v]; ring,
      div_sub_div _ _ hz1_ne hz2_ne]
    congr 1; push_cast; ring
  rw [hf_eq, norm_div, norm_mul]
  calc _ ≤ ‖((v - u : ℝ) : ℂ) + (b : ℂ) * Complex.I‖ / ((1 / 4 : ℝ) * (1 + t ^ 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_ge
    _ = (4 * ‖((v - u : ℝ) : ℂ) + (b : ℂ) * Complex.I‖) / (1 + t ^ 2) := by
        have ht2 : (1 + t ^ 2) ≠ 0 := by positivity
        field_simp [ht2]

private lemma poleKernel_vertical_eq (A₀ w₀ : ℂ) {σ : ℝ} (hσ1 : -1 < σ) (hσw : σ ≠ w₀.re) :
    (fun t : ℝ => poleKernel A₀ w₀ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => A₀ * ((1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I)) -
        1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)) - (w₀ + 1) * (((σ : ℂ) + 1 + (t : ℂ) * Complex.I) ^ 2)⁻¹) :=
  funext fun t => by
    have hne₀ : (σ : ℂ) + (t : ℂ) * Complex.I ≠ w₀ := fun h => hσw (by simpa using congrArg Complex.re h)
    have hne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ -1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [poleKernel_partial_fractions A₀ w₀ _ hne₀ hne1, ← (Complex.re_add_im w₀).symm, div_eq_mul_inv]
    ring

private lemma poleKernel_integrable (A₀ w₀ : ℂ) {σ : ℝ} (hσ1 : -1 < σ) (hσw : σ ≠ w₀.re) :
    Integrable (fun t : ℝ => poleKernel A₀ w₀ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [poleKernel_vertical_eq A₀ w₀ hσ1 hσw]
  exact ((pole_diff_integrable (b := w₀.im) hσ1 hσw).sub ((integrable_inv_sq_vertical hσ1).const_mul (w₀ + 1))).const_mul A₀

private lemma integral_inv_sub_pole_sub_inv_add_one {σ a b : ℝ} (hσ1 : -1 < σ) (hσa : σ ≠ a) :
    ∫ t : ℝ, (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) - 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)) =
      if a < σ then 0 else -(2 * Real.pi : ℂ) := by
  set u : ℝ := σ - a; set v : ℝ := σ + 1; have hu : u ≠ 0 := sub_ne_zero.mpr hσa; have hv : 0 < v := by linarith
  have hint := pole_diff_integrable (b := b) hσ1 hσa
  have h_re_fn : (fun t : ℝ => (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) -
      1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)).re) = fun t : ℝ => u / (u ^ 2 + (t - b) ^ 2) - v / (v ^ 2 + t ^ 2) := funext fun t => by
    rw [Complex.sub_re, one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]; simp [u, v, sq]
  have h_im_fn : (fun t : ℝ => (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) -
      1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)).im) = fun t : ℝ => t / (v ^ 2 + t ^ 2) - (t - b) / (u ^ 2 + (t - b) ^ 2) := funext fun t => by
    rw [Complex.sub_im, one_div, one_div, Complex.inv_im, Complex.inv_im, Complex.normSq_apply, Complex.normSq_apply]; simp [u, v, sq]; ring
  have h_re1 := integral_real_div_sq_add_sq (c := u) (b := b) hu
  have h_re2 := integral_real_div_sq_add_sq (c := v) (b := 0) hv.ne'
  have h_re2_int : ∫ t : ℝ, v / (v ^ 2 + t ^ 2) = Real.pi := by simpa [hv] using h_re2.2
  have h_re_int : ∫ t : ℝ, (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) -
      1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)).re = if a < σ then 0 else -2 * Real.pi := by
    rw [h_re_fn, integral_sub h_re1.1 (by simpa using h_re2.1), h_re1.2, h_re2_int]
    rcases lt_or_gt_of_ne hσa with hlt | hgt
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  have h_im_int : ∫ t : ℝ, (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)) -
      1 / ((σ : ℂ) + (t : ℂ) * Complex.I + 1)).im = 0 := by
    have him := hint.im; rw [RCLike.im_eq_complex_im, h_im_fn] at him; rw [h_im_fn]; exact integral_im_diff_eq_zero hu hv him
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re, h_re_int]; split_ifs <;> simp
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint, RCLike.im_eq_complex_im, h_im_int]; split_ifs <;> simp

/-- Vertical integral of `poleKernel A₀ w₀` along `Re(w) = σ > -1` (`σ ≠ w₀.re`). -/
theorem poleKernel_vertical_integral (A₀ w₀ : ℂ) {σ : ℝ} (hσ1 : -1 < σ) (hσw : σ ≠ w₀.re) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, poleKernel A₀ w₀ ((σ : ℂ) + (t : ℂ) * Complex.I) =
      if w₀.re < σ then 0 else -A₀ := by
  rw [poleKernel_vertical_eq A₀ w₀ hσ1 hσw, integral_const_mul,
    integral_sub (pole_diff_integrable (b := w₀.im) hσ1 hσw) ((integrable_inv_sq_vertical hσ1).const_mul (w₀ + 1)),
    integral_inv_sub_pole_sub_inv_add_one hσ1 hσw, integral_const_mul, integral_inv_add_sq_eq_zero hσ1, mul_zero, sub_zero]
  split_ifs
  · simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp [hpi]

private lemma strip_mem_nhds {σ_L : ℝ} {w₀ : ℂ} (hlo : σ_L < w₀.re) (hhi : w₀.re < 3) :
    {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3} ∈ 𝓝 w₀ :=
  mem_nhds_iff.mpr ⟨{w : ℂ | σ_L < w.re ∧ w.re < 3}, fun _ hw => ⟨hw.1.le, hw.2.le⟩,
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const), ⟨hlo, hhi⟩⟩

/-- Simple-pole contour shift on `[σ_L, 3]` via removable singularity + `poleKernel` peeling. -/
theorem riesz4_contour_shift_simple_pole {H : ℂ → ℂ} {σ_L : ℝ} {w₀ A₀ : ℂ} {C T₀ : ℝ}
    (hσ_gt : -1 < σ_L) (hw₀_lo : σ_L < w₀.re) (hw₀_hi : w₀.re < 3) (hT₀ : 0 ≤ T₀) (hC : 0 ≤ C)
    (hH_diff : DifferentiableOn ℂ (fun w => H w - A₀ / (w - w₀)) ({w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3} \ {w₀}))
    (hH_bdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] w₀) (fun w => ‖H w - A₀ / (w - w₀)‖))
    (hH_decay : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → T₀ ≤ |t| → ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H (3 + (t : ℂ) * Complex.I) =
      A₀ + (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H ((σ_L : ℂ) + (t : ℂ) * Complex.I) := by
  let strip : Set ℂ := {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}; let F : ℂ → ℂ := fun w => H w - A₀ / (w - w₀)
  obtain ⟨M, hM⟩ := hH_bdd
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (eventually_map.mp hM)) with ⟨r₁, hr₁, hball₁⟩
  rcases Metric.mem_nhds_iff.mp (strip_mem_nhds hw₀_lo hw₀_hi) with ⟨r₂, hr₂, hsub₂⟩
  set δ : ℝ := min r₁ r₂; have hδ : 0 < δ := lt_min hr₁ hr₂
  let F_ext : ℂ → ℂ := Function.update F w₀ (limUnder (𝓝[≠] w₀) F)
  have hF_ball := Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds w₀ hδ)
    (hH_diff.mono (Set.sdiff_subset_sdiff_left ((Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂)))
    ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hball₁ (Metric.ball_subset_ball (min_le_left _ _) hw.1) hw.2⟩
  have hF_ext_diff : DifferentiableOn ℂ F_ext strip := fun w hw => by
    by_cases hwb : w ∈ Metric.ball w₀ δ
    · exact (hF_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hwb)).differentiableWithinAt
    · have hne : w ≠ w₀ := fun h => hwb (h ▸ Metric.mem_ball_self hδ)
      have h_eqon : Set.EqOn F_ext F {z : ℂ | z ≠ w₀} := fun _ hz => by dsimp only [F_ext]; exact Function.update_of_ne hz _ _
      have h_ev : F_ext =ᶠ[𝓝 w] F := h_eqon.eventuallyEq_of_mem (isOpen_ne.mem_nhds hne)
      exact ((hH_diff w ⟨hw, hne⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin strip (isOpen_ne.mem_nhds hne))).congr_of_eventuallyEq
        (h_ev.filter_mono nhdsWithin_le_nhds) (Function.update_of_ne hne _ _)
  let Q : ℂ → ℂ := fun w => A₀ * (1 / (w + 1) + (w₀ + 1) / (w + 1) ^ 2)
  have hQ_diff : DifferentiableOn ℂ Q strip := DifferentiableOn.const_mul (DifferentiableOn.add
    ((differentiableOn_const 1).div (differentiableOn_id.add (differentiableOn_const 1)) fun _ hw h0 => by
      have := congrArg Complex.re h0; simp at this; linarith [hw.1])
    ((differentiableOn_const (w₀ + 1)).div ((differentiableOn_id.add (differentiableOn_const 1)).pow 2) fun _ hw h0 => by
      have := congrArg Complex.re (sq_eq_zero_iff.mp (by simpa [sq] using h0)); simp at this; linarith [hw.1])) A₀
  let G : ℂ → ℂ := fun w => F_ext w + Q w
  have hG_diff : DifferentiableOn ℂ G strip := hF_ext_diff.add hQ_diff
  have hG_eq : ∀ w ∈ strip, w ≠ w₀ → G w = H w - poleKernel A₀ w₀ w := fun w hw hne => by
    have hw1 : w ≠ -1 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hw.1]
    dsimp only [G, F_ext, F, Q]; rw [Function.update_of_ne hne, poleKernel_partial_fractions A₀ w₀ w hne hw1]; ring
  set m₁ : ℝ := min 1 ((σ_L + 1) ^ 2); have hm₁_pos : 0 < m₁ := lt_min zero_lt_one (sq_pos_of_pos (by linarith)); set C_P : ℝ := ‖A₀‖ * ‖w₀ + 1‖ ^ 2 / m₁
  have hG_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → T₀ + |w₀.im| + 1 ≤ |t| →
      ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (C + C_P) / (1 + t ^ 2) := fun σ t hσm ht => by
    have h_im_ge : 1 ≤ |t - w₀.im| := by linarith [abs_sub_abs_le_abs_sub t w₀.im]
    have hw_ne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ w₀ := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, sub_self, abs_zero] at h_im_ge; linarith
    rw [hG_eq _ ⟨by simpa using hσm.1, by simpa using hσm.2⟩ hw_ne]
    have hP_le : ‖poleKernel A₀ w₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_P / (1 + t ^ 2) := by
      have hw_w₀ : 1 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I - w₀‖ :=
        h_im_ge.trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I - w₀))
      have hw_1 : m₁ * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
        rw [show (σ : ℂ) + (t : ℂ) * Complex.I + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, norm_sq_add_ofReal_mul_I]
        have hσ1 : (σ_L + 1) ^ 2 ≤ (σ + 1) ^ 2 := by nlinarith [hσm.1]
        have hm_a := min_le_left 1 ((σ_L + 1) ^ 2); have hm_b := min_le_right 1 ((σ_L + 1) ^ 2); nlinarith [sq_nonneg t]
      unfold poleKernel; rw [norm_mul, norm_div, norm_pow, norm_div, div_pow, div_mul_div_comm]
      have hden_le : m₁ * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I - w₀‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 :=
        (by simpa using hw_1 : m₁ * (1 + t ^ 2) ≤ 1 * _).trans (mul_le_mul_of_nonneg_right hw_w₀ (sq_nonneg _))
      calc ‖A₀‖ * ‖w₀ + 1‖ ^ 2 / (‖(σ : ℂ) + (t : ℂ) * Complex.I - w₀‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2)
          ≤ ‖A₀‖ * ‖w₀ + 1‖ ^ 2 / (m₁ * (1 + t ^ 2)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = C_P / (1 + t ^ 2) := by dsimp only [C_P]; field_simp [hm₁_pos.ne']
    calc _ ≤ ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ + ‖poleKernel A₀ w₀ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (C + C_P) / (1 + t ^ 2) := by rw [add_div]; exact add_le_add (hH_decay σ t hσm (by linarith [abs_nonneg w₀.im])) hP_le
  have hPR_int : Integrable (fun t : ℝ => poleKernel A₀ w₀ (3 + (t : ℂ) * Complex.I)) := by
    simpa using poleKernel_integrable A₀ w₀ (σ := 3) (by linarith) hw₀_hi.ne'
  have hPL_int := poleKernel_integrable A₀ w₀ (σ := σ_L) hσ_gt hw₀_lo.ne
  have hG_R : (fun t : ℝ => G (3 + (t : ℂ) * Complex.I)) = fun t : ℝ => H (3 + (t : ℂ) * Complex.I) - poleKernel A₀ w₀ (3 + (t : ℂ) * Complex.I) :=
    funext fun t => hG_eq _ ⟨by simp; linarith, by simp⟩ fun h => hw₀_hi.ne' (by simpa using congrArg Complex.re h)
  have hG_L : (fun t : ℝ => G ((σ_L : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ => H ((σ_L : ℂ) + (t : ℂ) * Complex.I) - poleKernel A₀ w₀ ((σ_L : ℂ) + (t : ℂ) * Complex.I) :=
    funext fun t => hG_eq _ ⟨by simp, by simp; linarith⟩ fun h => hw₀_lo.ne (by simpa using congrArg Complex.re h)
  have hGR_int : Integrable (fun t : ℝ => G (3 + (t : ℂ) * Complex.I)) := by
    simpa using integrable_vertical_of_tail (by positivity) (by positivity) ⟨by linarith, le_rfl⟩ hG_diff hG_tail
  have hGL_int : Integrable (fun t : ℝ => G ((σ_L : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_vertical_of_tail (by positivity) (by positivity) ⟨le_rfl, by linarith⟩ hG_diff hG_tail
  have hHR_int : Integrable (fun t : ℝ => H (3 + (t : ℂ) * Complex.I)) := by
    refine (hGR_int.add hPR_int).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]; rw [congrFun hG_R t, sub_add_cancel]
  have hHL_int : Integrable (fun t : ℝ => H ((σ_L : ℂ) + (t : ℂ) * Complex.I)) := by
    refine (hGL_int.add hPL_int).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]; rw [congrFun hG_L t, sub_add_cancel]
  have h_sub_eq : (∫ t : ℝ, H (3 + (t : ℂ) * Complex.I)) - ∫ t : ℝ, poleKernel A₀ w₀ (3 + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, H ((σ_L : ℂ) + (t : ℂ) * Complex.I)) - ∫ t : ℝ, poleKernel A₀ w₀ ((σ_L : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← integral_sub hHR_int hPR_int, ← integral_sub hHL_int hPL_int, ← hG_R, ← hG_L]
    simpa using riesz4_contour_shift_holomorphic_of_tail (by linarith : σ_L ≤ 3) (by positivity) (by positivity) hG_diff hG_tail
  have h_mul := congrArg (fun z : ℂ => (1 / (2 * Real.pi : ℂ)) * z) h_sub_eq; rw [mul_sub, mul_sub] at h_mul
  have hPR := poleKernel_vertical_integral A₀ w₀ (σ := 3) (by linarith) hw₀_hi.ne'
  split_ifs at hPR
  have hPL := poleKernel_vertical_integral A₀ w₀ (σ := σ_L) hσ_gt hw₀_lo.ne
  split_ifs at hPL
  · linarith
  · rw [show (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, poleKernel A₀ w₀ (3 + (t : ℂ) * Complex.I) = 0 by simpa using hPR,
      hPL, sub_zero, sub_neg_eq_add] at h_mul; rw [h_mul, add_comm]

/-- Convenience wrapper for `riesz4_contour_shift_simple_pole` given an explicit regular part `H_reg`. -/
theorem riesz4_contour_shift_simple_pole_of_reg
    {H H_reg : ℂ → ℂ} {σ_L : ℝ} {w₀ A₀ : ℂ} {C T₀ : ℝ}
    (hσ_gt : -1 < σ_L) (hw₀_lo : σ_L < w₀.re) (hw₀_hi : w₀.re < 3) (hT₀ : 0 ≤ T₀) (hC : 0 ≤ C)
    (h_reg_diff : DifferentiableOn ℂ H_reg {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3})
    (h_eq : ∀ w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}, w ≠ w₀ → H w = H_reg w + A₀ / (w - w₀))
    (hH_decay : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → T₀ ≤ |t| → ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H (3 + (t : ℂ) * Complex.I) =
      A₀ + (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H ((σ_L : ℂ) + (t : ℂ) * Complex.I) := by
  have hstrip_nhds := strip_mem_nhds hw₀_lo hw₀_hi
  refine riesz4_contour_shift_simple_pole hσ_gt hw₀_lo hw₀_hi hT₀ hC
    ((h_reg_diff.mono Set.sdiff_subset).congr fun w hw => by rw [h_eq w hw.1 hw.2, add_sub_cancel_right])
    ⟨‖H_reg w₀‖ + 1, eventually_map.2 ?_⟩ hH_decay
  have h_ev1 : ∀ᶠ w in 𝓝[≠] w₀, w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3} ∧ w ≠ w₀ :=
    (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hstrip_nhds) fun _ hw => hw).and self_mem_nhdsWithin
  have h_ev2 : ∀ᶠ w in 𝓝[≠] w₀, ‖H_reg w‖ < ‖H_reg w₀‖ + 1 :=
    ((h_reg_diff.continuousOn.continuousAt hstrip_nhds).norm.tendsto.eventually
      (Iio_mem_nhds (lt_add_one ‖H_reg w₀‖))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h_ev1, h_ev2] with w hw1 hw2
  rw [h_eq w hw1.1 hw1.2, add_sub_cancel_right]; exact hw2.le

end

end

#print axioms hasMellin_riesz4
#print axioms mellin_riesz4_eq
#print axioms riesz4Mellin_verticalIntegrable
#print axioms riesz4_mellinInv_eq
#print axioms riesz4Mellin_norm_mul_sq_le
#print axioms riesz4Mellin_vertical_integral_bound
#print axioms riesz4_LSeries_perron_eq_vertical_integral
#print axioms riesz4_contour_shift_holomorphic
#print axioms poleKernel_vertical_integral
#print axioms riesz4_contour_shift_simple_pole
#print axioms riesz4_contour_shift_simple_pole_of_reg

end ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
