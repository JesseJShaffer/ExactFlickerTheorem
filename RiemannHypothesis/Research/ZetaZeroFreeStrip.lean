module

public import RiemannHypothesis.Research.LandauBorelCaratheodoryEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine

@[expose] public section

/-!
# Unconditional de la Vallée Poussin Zero-Free Strip for `riemannZeta`

Proves global (all-height `∀ t : ℝ`) unconditional zero-free regions for `riemannZeta` using
`AbelSummationGrowthEngine` + `LandauBorelCaratheodoryEngine`:
1. `riemannZeta_deLaValleePoussin_zero_free_ge_one`: `σ ≥ 1 - 1 / (3698 * log(|t|+3))` (`|t| ≥ 1`).
2. `riemannZeta_deLaValleePoussin_zero_free`: `σ ≥ 1 - 1 / (8000 * log(|t|+3))` (all `t : ℝ`).
-/

-- ============================================================================
-- SECTION 1: SHARED ANALYTICITY, ORDER, AND ZETA BOREL–CARATHÉODORY BOUNDS
-- ============================================================================

theorem two_mul_log_le_self {x : ℝ} (hx : 0 < x) : 2 * Real.log x ≤ x := by
  have hx2 : 0 < x / 2 := by positivity
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos hx2
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h1
  linarith [log_two_lt_seven_tenths]

theorem riemannZeta_analyticOnNhd_ne_one : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_ne

theorem riemannZeta₁_analyticOnNhd_univ : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
  DifferentiableOn.analyticOnNhd
    (fun s _ => (differentiable_riemannZeta₁ s).differentiableWithinAt) isOpen_univ

theorem one_le_analyticOrderAt_toNat_of_zero {f : ℂ → ℂ} {s₀ ρ : ℂ} {R₁ : ℝ}
    (hR₁ : 0 < R₁) (hf : AnalyticOnNhd ℂ f (Metric.ball s₀ R₁)) (hf0 : f s₀ ≠ 0)
    (hρ_ball : ρ ∈ Metric.ball s₀ R₁) (hρ0 : f ρ = 0) :
    1 ≤ (analyticOrderAt f ρ).toNat := by
  have hnt := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf
    (convex_ball s₀ R₁).isPreconnected (Metric.mem_ball_self hR₁) hρ_ball
    ((hf s₀ (Metric.mem_ball_self hR₁)).analyticOrderAt_eq_zero.mpr hf0 ▸ WithTop.coe_ne_top)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
  have hk0 : k ≠ 0 := fun h0 => by
    have hord0 : analyticOrderAt f ρ = 0 := by rw [← hk, h0]; rfl
    exact ((hf ρ hρ_ball).analyticOrderAt_eq_zero.mp hord0) hρ0
  rw [← hk]
  simpa using Nat.one_le_iff_ne_zero.mpr hk0

theorem re_inv_sub_nonneg {s₀ ρ : ℂ} (hre : ρ.re < s₀.re) : 0 ≤ (1 / (s₀ - ρ)).re := by
  rw [one_div, Complex.inv_re, Complex.sub_re]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem re_inv_sub_same_im {σ β t : ℝ} :
    (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - ((β : ℂ) + Complex.I * (t : ℂ)))).re =
      1 / (σ - β) := by
  have hdiff : ((σ : ℂ) + Complex.I * (t : ℂ)) - ((β : ℂ) + Complex.I * (t : ℂ)) =
      ((σ - β : ℝ) : ℂ) := by push_cast; ring
  rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

theorem neg_zeta_logDeriv_eq_zeta1 {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      1 / (s - 1) - deriv riemannZeta₁ s / riemannZeta₁ s := by
  have h1 := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1
  have h2 := riemannZeta_eq_inv_sub_mul hs1
  have hnz : riemannZeta₁ s ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h2
    exact hζ h2
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [h1, h2]
  field_simp [hnz, hsm1]
  ring

theorem zeta_re_neg_logDeriv_le_of_inv_delta_le {σ y t L_ref : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 720) (hy1 : 1 ≤ |y|) (hy_le : |y| ≤ 2 * |t|)
    (hL_gt : 4 / 3 < L_ref) (hL_log : Real.log (|t| + 3) ≤ L_ref)
    (hinv_le : 1 / (σ - 1) ≤ 1250 * L_ref) (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (y : ℂ)) (3 / 8) ∧
      riemannZeta ρ = 0) :
    (-deriv riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) /
        riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))).re ≤
      50 * L_ref - ∑ ρ ∈ Z_keep,
        (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - ρ)).re := by
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  let R : ℝ := 3 / 4
  let R₁ : ℝ := 7 / 8
  let M : ℝ := 10 * (|t| + 3)
  have hR : 0 < R := by norm_num
  have hRR₁ : R < R₁ := by norm_num
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_im : s₀.im = y := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; exact hσ1
  have hf : AnalyticOnNhd ℂ riemannZeta (Metric.ball s₀ R₁) :=
    riemannZeta_analyticOnNhd_ne_one.mono fun z hz => by
      have hzim : |z.im - y| ≤ ‖z - s₀‖ := by
        simpa [s₀, hs₀_im, Complex.sub_im] using Complex.abs_im_le_norm (z - s₀)
      have hz_ball : ‖z - s₀‖ < R₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have him_pos : 1 / 8 < |z.im| := by
        have htri := abs_sub_abs_le_abs_sub y z.im
        rw [abs_sub_comm] at htri
        dsimp only [R₁] at hz_ball
        linarith
      intro h1
      rw [h1, Complex.one_im, abs_zero] at him_pos
      linarith
  have hf0 : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs₀_gt1.le
  have hM : ∀ z ∈ Metric.closedBall s₀ R, ‖riemannZeta z‖ ≤ M := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - s₀‖ := by
      simpa [s₀, hs₀_re, Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    have hzim_diff : |z.im - y| ≤ ‖z - s₀‖ := by
      simpa [s₀, hs₀_im, Complex.sub_im] using Complex.abs_im_le_norm (z - s₀)
    have hz_re : (1 / 4 : ℝ) < z.re := by
      have h1 := (abs_le.mp (hzre_diff.trans hcb)).1
      dsimp only [R] at h1; linarith
    have hz_im : (1 / 4 : ℝ) ≤ |z.im| := by
      have htri := abs_sub_abs_le_abs_sub y z.im
      rw [abs_sub_comm] at htri
      dsimp only [R] at hcb; linarith
    have hzm1_ge : (1 / 4 : ℝ) ≤ ‖z - 1‖ := by
      have him1 : |z.im| ≤ ‖z - 1‖ := by
        simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (z - 1)
      linarith
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1, sub_self, norm_zero] at hzm1_ge; linarith
    have hs₀_norm : ‖s₀‖ ≤ σ + |y| := by
      calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = σ + |y| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_norm : ‖z‖ ≤ 2 * (|t| + 1) := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ R + (σ + |y|) := by gcongr
        _ ≤ 3 / 4 + (1 + 1 / 720 + 2 * |t|) := by dsimp only [R]; linarith
        _ ≤ 2 * (|t| + 1) := by linarith
    have hzeta_le := riemannZeta_norm_le_of_re_pos_ne_one (by linarith) hz_ne1
    have hinv_le4 : 1 / ‖z - 1‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hdiv_le : ‖z‖ / z.re ≤ 8 * (|t| + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc ‖riemannZeta z‖ ≤ 1 / ‖z - 1‖ + 1 + ‖z‖ / z.re := hzeta_le
      _ ≤ 4 + 1 + 8 * (|t| + 1) := by linarith
      _ ≤ 10 * (|t| + 3) := by linarith [abs_nonneg t]
  have h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), riemannZeta z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt
    have hge1 : 1 ≤ z.re := by linarith [not_le.mp hgt]
    exact riemannZeta_ne_zero_of_one_le_re hge1 hz0
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hRR₁ hf hf0 hM
    h_half Z_keep (fun ρ hρ => by
      have hρ' := hZ ρ hρ
      have hrad : R / 2 = 3 / 8 := by dsimp only [R]; norm_num
      exact ⟨by rw [hrad]; exact hρ'.1, hρ'.2⟩)
  have h_low : (σ - 1) / (721 / 720 : ℝ) ≤ ‖riemannZeta s₀‖ := by
    have hge := riemannZeta_norm_ge_of_one_lt_re hs₀_gt1
    rw [hs₀_re] at hge
    have hle1 : (σ - 1) / (721 / 720 : ℝ) ≤ (σ - 1) / σ :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    exact hle1.trans hge
  have hσm1 : 0 < σ - 1 := by linarith
  have hratio_le : 2 * M / ‖riemannZeta s₀‖ ≤ 2 ^ 15 * ((|t| + 3) * L_ref) := by
    have h1 : 2 * M / ‖riemannZeta s₀‖ ≤ 2 * M / ((σ - 1) / (721 / 720)) :=
      div_le_div_of_nonneg_left (by dsimp only [M]; positivity) (by positivity) h_low
    have h2 : 2 * M / ((σ - 1) / (721 / 720)) = 2 * (10 * (|t| + 3)) * (721 / 720) * (1 / (σ - 1)) := by
      dsimp only [M]; field_simp [hσm1.ne']
    rw [h2] at h1
    calc 2 * M / ‖riemannZeta s₀‖
        ≤ 2 * (10 * (|t| + 3)) * (721 / 720) * (1 / (σ - 1)) := h1
      _ ≤ 2 * (10 * (|t| + 3)) * (721 / 720) * (1250 * L_ref) := by gcongr
      _ ≤ 2 ^ 15 * ((|t| + 3) * L_ref) := by
            have hnn : 0 ≤ (|t| + 3) * L_ref := by positivity
            nlinarith
  have hlog_le : Real.log (2 * M / ‖riemannZeta s₀‖) ≤ (75 / 8 : ℝ) * L_ref := by
    have h2M_pos : 0 < 2 * M / ‖riemannZeta s₀‖ := div_pos (by dsimp only [M]; positivity)
      (norm_pos_iff.mpr hf0)
    have ht3_pos : 0 < |t| + 3 := by positivity
    have hL_pos : 0 < L_ref := by linarith
    calc Real.log (2 * M / ‖riemannZeta s₀‖)
        ≤ Real.log (2 ^ 15 * ((|t| + 3) * L_ref)) := Real.log_le_log h2M_pos hratio_le
      _ = 15 * Real.log 2 + Real.log (|t| + 3) + Real.log L_ref := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul ht3_pos.ne' hL_pos.ne',
              Real.log_pow]
            ring
      _ ≤ 15 * (7 / 10) + L_ref + L_ref / 2 := by
            linarith [log_two_lt_seven_tenths, two_mul_log_le_self hL_pos]
      _ ≤ (75 / 8 : ℝ) * L_ref := by linarith
  have hZ_sub : ∑ ρ ∈ Z_keep, (1 / (s₀ - ρ)).re ≤
      ∑ ρ ∈ Z_keep, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (1 / (s₀ - ρ)).re := by
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hρ_cb, hρ0⟩ := hZ ρ hρ
    have hρ_ball : ρ ∈ Metric.ball s₀ R₁ :=
      Metric.closedBall_subset_ball (by norm_num) hρ_cb
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt riemannZeta ρ).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero (by positivity) hf hf0 hρ_ball hρ0
    have hre_lt : ρ.re < s₀.re := by
      by_contra hge
      have hge1 : 1 ≤ ρ.re := by linarith [not_lt.mp hge]
      exact riemannZeta_ne_zero_of_one_le_re hge1 hρ0
    have hinv_nn := re_inv_sub_nonneg hre_lt
    nlinarith
  have h4R : (4 / R) * Real.log (2 * M / ‖riemannZeta s₀‖) ≤ 50 * L_ref := by
    dsimp only [R]; linarith only [hlog_le]
  linarith only [hbc, h4R, hZ_sub]

theorem zeta1_re_neg_logDeriv_le_box {σ y d_lb B_log : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 1250) (hy_hi : |y| ≤ 2)
    (hd_pos : 0 < d_lb) (hd_le : d_lb ≤ ‖((σ : ℂ) + Complex.I * (y : ℂ)) - 1‖ * (σ - 1))
    (hB_log : Real.log (104 * (1251 / 1250 : ℝ) / d_lb) ≤ B_log) (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (y : ℂ)) (3 / 8) ∧
      riemannZeta₁ ρ = 0) :
    (-deriv riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ)) /
        riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ))).re ≤
      (16 / 3 : ℝ) * B_log -
        ∑ ρ ∈ Z_keep, (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - ρ)).re := by
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  let R : ℝ := 3 / 4
  let R₁ : ℝ := 1
  let M : ℝ := 52
  have hR : 0 < R := by norm_num
  have hRR₁ : R < R₁ := by norm_num
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; exact hσ1
  have hs₀_ne1 : s₀ ≠ 1 := fun h => by rw [h, Complex.one_re] at hs₀_gt1; exact lt_irrefl 1 hs₀_gt1
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (Metric.ball s₀ R₁) :=
    riemannZeta₁_analyticOnNhd_univ.mono (Set.subset_univ _)
  have hf0 : riemannZeta₁ s₀ ≠ 0 := fun h0 => by
    have hz := riemannZeta_eq_inv_sub_mul hs₀_ne1
    rw [h0, mul_zero] at hz
    exact riemannZeta_ne_zero_of_one_le_re hs₀_gt1.le hz
  have hM : ∀ z ∈ Metric.closedBall s₀ R, ‖riemannZeta₁ z‖ ≤ M := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - s₀‖ := by
      simpa [s₀, hs₀_re, Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    have hz_re : (1 / 4 : ℝ) < z.re := by
      have h1 := (abs_le.mp (hzre_diff.trans hcb)).1
      dsimp only [R] at h1; linarith
    have hs₀_m1 : ‖s₀ - 1‖ ≤ σ - 1 + |y| := by
      have h1 : s₀ - 1 = ((σ - 1 : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
        dsimp only [s₀]; push_cast; ring
      rw [h1]
      calc ‖((σ - 1 : ℝ) : ℂ) + Complex.I * (y : ℂ)‖
          ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = (σ - 1) + |y| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_m1 : ‖z - 1‖ ≤ 3 := by
      calc ‖z - 1‖ = ‖(z - s₀) + (s₀ - 1)‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀ - 1‖ := norm_add_le _ _
        _ ≤ R + (σ - 1 + |y|) := by gcongr
        _ ≤ 3 / 4 + (1 / 1250 + 2) := by dsimp only [R]; linarith
        _ ≤ 3 := by norm_num
    have hs₀_norm : ‖s₀‖ ≤ σ + |y| := by
      calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = σ + |y| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_norm : ‖z‖ ≤ 4 := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ R + (σ + |y|) := by gcongr
        _ ≤ 3 / 4 + (1 + 1 / 1250 + 2) := by dsimp only [R]; linarith
        _ ≤ 4 := by norm_num
    have h1 := riemannZeta₁_norm_le_of_re_pos (by linarith : 0 < z.re)
    have hdiv_le : ‖z‖ / z.re ≤ 16 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hmul_le : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ 3 * (1 + 16) := by gcongr
    dsimp only [M]; linarith
  have h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), riemannZeta₁ z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt
    have hgt1 : 1 < z.re := by linarith [not_le.mp hgt]
    have hne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hgt1; exact lt_irrefl 1 hgt1
    have hz := riemannZeta_eq_inv_sub_mul hne1
    rw [hz0, mul_zero] at hz
    exact riemannZeta_ne_zero_of_one_le_re hgt1.le hz
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hRR₁ hf hf0 hM
    h_half Z_keep (fun ρ hρ => by
      have hρ' := hZ ρ hρ
      have hrad : R / 2 = 3 / 8 := by dsimp only [R]; norm_num
      exact ⟨by rw [hrad]; exact hρ'.1, hρ'.2⟩)
  have h_low : d_lb / (1251 / 1250 : ℝ) ≤ ‖riemannZeta₁ s₀‖ := by
    have hge := riemannZeta_norm_ge_of_one_lt_re hs₀_gt1
    rw [hs₀_re] at hge
    have h1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
      rw [riemannZeta_eq_inv_sub_mul hs₀_ne1]; field_simp [sub_ne_zero.mpr hs₀_ne1]
    rw [h1, norm_mul]
    have hle1 : (σ - 1) / (1251 / 1250 : ℝ) ≤ (σ - 1) / σ :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    calc d_lb / (1251 / 1250 : ℝ) ≤ (‖s₀ - 1‖ * (σ - 1)) / (1251 / 1250 : ℝ) := by gcongr
      _ = ‖s₀ - 1‖ * ((σ - 1) / (1251 / 1250 : ℝ)) := by ring
      _ ≤ ‖s₀ - 1‖ * ((σ - 1) / σ) := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ := mul_le_mul_of_nonneg_left hge (norm_nonneg _)
  have hratio_le : 2 * M / ‖riemannZeta₁ s₀‖ ≤ 104 * (1251 / 1250 : ℝ) / d_lb := by
    have h1 : 2 * M / ‖riemannZeta₁ s₀‖ ≤ 2 * M / (d_lb / (1251 / 1250 : ℝ)) :=
      div_le_div_of_nonneg_left (by dsimp only [M]; positivity) (by positivity) h_low
    refine h1.trans_eq ?_; dsimp only [M]; field_simp; ring
  have hlog_le : Real.log (2 * M / ‖riemannZeta₁ s₀‖) ≤ B_log := by
    have h2M_pos : 0 < 2 * M / ‖riemannZeta₁ s₀‖ :=
      div_pos (by dsimp only [M]; positivity) (norm_pos_iff.mpr hf0)
    exact (Real.log_le_log h2M_pos hratio_le).trans hB_log
  have hZ_sub : ∑ ρ ∈ Z_keep, (1 / (s₀ - ρ)).re ≤
      ∑ ρ ∈ Z_keep, ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) * (1 / (s₀ - ρ)).re := by
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hρ_cb, hρ0⟩ := hZ ρ hρ
    have hρ_ball : ρ ∈ Metric.ball s₀ R₁ :=
      Metric.closedBall_subset_ball (by norm_num) hρ_cb
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt riemannZeta₁ ρ).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero (by positivity) hf hf0 hρ_ball hρ0
    have hre_lt : ρ.re < s₀.re := by
      by_contra hge
      have hge1 : 1 ≤ ρ.re := by linarith [not_lt.mp hge]
      have hne1 : ρ ≠ 1 := fun h => by rw [h, riemannZeta₁_one] at hρ0; exact one_ne_zero hρ0
      have hz := riemannZeta_eq_inv_sub_mul hne1
      rw [hρ0, mul_zero] at hz
      exact riemannZeta_ne_zero_of_one_le_re hge1 hz
    have hinv_nn := re_inv_sub_nonneg hre_lt
    nlinarith
  have h4R : (4 / R) * Real.log (2 * M / ‖riemannZeta₁ s₀‖) ≤ (16 / 3 : ℝ) * B_log := by
    dsimp only [R]; linarith only [hlog_le]
  linarith only [hbc, h4R, hZ_sub]

-- ============================================================================
-- SECTION 2: ALL-HEIGHT UNCONDITIONAL ZERO-FREE STRIPS FOR `riemannZeta`
-- ============================================================================

theorem riemannZeta_deLaValleePoussin_zero_free_ge_one {s : ℂ} (ht : 1 ≤ |s.im|)
    (hs : 1 - 1 / (3698 * Real.log (|s.im| + 3)) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  · intro hz0
    set β : ℝ := s.re
    set t : ℝ := s.im
    have hβ_lt1 : β < 1 := not_le.mp hs1
    set L_z : ℝ := Real.log (|t| + 3)
    have hL_gt : 4 / 3 < L_z :=
      lt_of_lt_of_le four_thirds_lt_log_four (Real.log_le_log (by norm_num) (by linarith))
    have hL_pos : 0 < L_z := by linarith
    set δ : ℝ := 1 / (540 * L_z)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 720 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    set σ : ℝ := 1 + δ
    have hσ1 : 1 < σ := by linarith
    have hσ_le : σ ≤ 1 + 1 / 720 := by linarith
    have hσ_le30 : σ ≤ 1 + 1 / 30 := by linarith
    have h341 := zeta_three_four_one_logDeriv_nonneg hσ1 t
    have hterm1 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 hσ_le30
    have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
    have hinv_eq : 1 / (σ - 1) = 540 * L_z := by
      rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
    have hterm1_bound : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤
        (540 + 3) * L_z := by
      have h4_le : (4 : ℝ) ≤ 3 * L_z := by linarith
      linarith only [hterm1, hinv_eq, h4_le]
    have hinv_le : 1 / (σ - 1) ≤ 1250 * L_z := by rw [hinv_eq]; linarith
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (3 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρ_eq,
        show ((β : ℂ) + Complex.I * (t : ℂ)) - ((σ : ℂ) + Complex.I * (t : ℂ)) =
          ((β - σ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      have h1mβ : 1 - β ≤ 1 / (3698 * L_z) := by linarith [hs]
      have hc_le : 1 / (3698 * L_z) < 1 / 4000 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hterm2 := zeta_re_neg_logDeriv_le_of_inv_delta_le hσ1 hσ_le ht (by linarith) hL_gt
      le_rfl hinv_le {s} (fun ρ hρ => by
        rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
    have ht_t : 1 ≤ |t| := ht
    have hterm3 := zeta_re_neg_logDeriv_le_of_inv_delta_le (y := 2 * t) hσ1 hσ_le
      (by rw [abs_mul, abs_two]; linarith only [ht_t])
      (by rw [abs_mul, abs_two]) hL_gt le_rfl hinv_le ∅ (fun _ h => by simp at h)
    have hre_s : (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) := by
      rw [hρ_eq]; exact re_inv_sub_same_im
    rw [Finset.sum_singleton, hre_s] at hterm2
    simp only [Finset.sum_empty, sub_zero] at hterm3
    have harg3 : ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) := by
      push_cast; ring
    rw [harg3] at hterm3
    have hσ_mβ_pos : 0 < σ - β := by linarith
    have hσ_mβ_le : σ - β ≤ (4238 / (540 * 3698)) / L_z := by
      have h1mβ : 1 - β ≤ 1 / (3698 * L_z) := by linarith [hs]
      calc σ - β = δ + (1 - β) := by dsimp only [σ]; ring
        _ ≤ 1 / (540 * L_z) + 1 / (3698 * L_z) := by gcongr
        _ = (4238 / (540 * 3698)) / L_z := by field_simp [hL_pos.ne']; ring
    have h_zero_lb : (540 * 3698 / 4238 : ℝ) * L_z ≤ 1 / (σ - β) := by
      rw [le_div_iff₀ hσ_mβ_pos]
      calc (540 * 3698 / 4238 : ℝ) * L_z * (σ - β)
          ≤ (540 * 3698 / 4238 : ℝ) * L_z * ((4238 / (540 * 3698)) / L_z) := by gcongr
        _ = 1 := by field_simp [hL_pos.ne']
    linarith only [h341, hterm1_bound, hterm2, hterm3, h_zero_lb, hL_pos]

theorem riemannZeta_deLaValleePoussin_zero_free {s : ℂ}
    (hs : 1 - 1 / (8000 * Real.log (|s.im| + 3)) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  set β : ℝ := s.re
  set t : ℝ := s.im
  set L_z : ℝ := Real.log (|t| + 3)
  have hL_gt1 : 1 < L_z :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L_z := by linarith
  by_cases hs1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  · have hβ_lt1 : β < 1 := not_le.mp hs1
    by_cases ht1 : 1 ≤ |t|
    · have hle : 1 - 1 / (3698 * L_z) ≤ β := by
        have hdiv : 1 / (8000 * L_z) ≤ 1 / (3698 * L_z) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      exact riemannZeta_deLaValleePoussin_zero_free_ge_one ht1 hle
    · have ht_lt1 : |t| < 1 := not_le.mp ht1
      by_cases ht_small : |t| < 1 / 10
      · have hnorm_sm1 : ‖s - 1‖ ≤ 1 / 5 := by
          have hs_sub : s - 1 = ((β - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) := by
            apply Complex.ext <;> simp [β, t]
          rw [hs_sub]
          have h1mβ : 1 - β ≤ 1 / (8000 * L_z) := by linarith
          have h1mβ_lt : 1 - β < 1 / 8000 := by
            refine h1mβ.trans_lt ?_; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc ‖((β - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)‖
              ≤ ‖((β - 1 : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
            _ = (1 - β) + |t| := by
                rw [Complex.norm_real, Real.norm_of_nonpos (by linarith), norm_mul, Complex.norm_I,
                  one_mul, Complex.norm_real, Real.norm_eq_abs]; ring
            _ ≤ 1 / 8000 + 1 / 10 := by linarith
            _ ≤ 1 / 5 := by norm_num
        exact riemannZeta_ne_zero_of_norm_sub_one_le_one_fifth hnorm_sm1
      · have ht_lo : 1 / 10 ≤ |t| := not_lt.mp ht_small
        intro hz0
        set δ : ℝ := 1 / (1700 * L_z)
        have hδ_pos : 0 < δ := by positivity
        have hδ_lt : δ < 1 / 1700 := by
          dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        set σ : ℝ := 1 + δ
        have hσ1 : 1 < σ := by linarith
        have hσ_le : σ ≤ 1 + 1 / 1250 := by linarith
        have hσ_le30 : σ ≤ 1 + 1 / 30 := by linarith
        have h341 := zeta_three_four_one_logDeriv_nonneg hσ1 t
        have hterm1 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 hσ_le30
        have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
        have hinv_eq : 1 / (σ - 1) = 1700 * L_z := by
          rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
        have hterm1_bound : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤
            (1700 + 4) * L_z := by
          have h4_le : (4 : ℝ) ≤ 4 * L_z := by linarith
          linarith only [hterm1, hinv_eq, h4_le]
        have hL_lt75 : L_z < 7 / 5 := by
          have hlt4 : |t| + 3 < 4 := by linarith
          have h1 := Real.log_lt_log (by positivity) hlt4
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
          linarith [log_two_lt_seven_tenths]
        have hs₀_eq_ne1 : ∀ y : ℝ, (σ : ℂ) + Complex.I * (y : ℂ) ≠ 1 := fun y h => by
          have hre := congrArg Complex.re h
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, Complex.one_re] at hre
          linarith
        have hsplit : ∀ y : ℝ,
            (-deriv riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) /
                riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))).re =
              (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - 1)).re +
                (-deriv riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ)) /
                  riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ))).re := fun y => by
          have hne := hs₀_eq_ne1 y
          have hre1 : 1 ≤ ((σ : ℂ) + Complex.I * (y : ℂ)).re := by
            rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im]
            linarith
          have hz := riemannZeta_ne_zero_of_one_le_re hre1
          rw [neg_zeta_logDeriv_eq_zeta1 hne hz, Complex.sub_re, sub_eq_add_neg,
            neg_div, Complex.neg_re]
        have hpole_re : ∀ y : ℝ, 1 / 10 ≤ |y| →
            (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - 1)).re ≤ (1 / 17 : ℝ) * L_z := fun y hy => by
          have hsub : ((σ : ℂ) + Complex.I * (y : ℂ)) - 1 = (δ : ℂ) + Complex.I * (y : ℂ) := by
            dsimp only [σ]; push_cast; ring
          rw [hsub, one_div, Complex.inv_re]
          have hre_num : ((δ : ℂ) + Complex.I * (y : ℂ)).re = δ := by simp
          have hns : Complex.normSq ((δ : ℂ) + Complex.I * (y : ℂ)) = δ ^ 2 + y ^ 2 := by
            rw [Complex.normSq_apply]; simp; ring
          rw [hre_num, hns]
          have hy2 : 1 / 100 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
          have hns_ge : 1 / 100 ≤ δ ^ 2 + y ^ 2 := by nlinarith
          calc δ / (δ ^ 2 + y ^ 2) ≤ δ / (1 / 100) := div_le_div_of_nonneg_left hδ_pos.le
                (by norm_num) hns_ge
            _ = 100 * δ := by ring
            _ ≤ 100 * (1 / 1700) := by linarith
            _ ≤ (1 / 17 : ℝ) * L_z := by nlinarith
        have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
        have hρ_ne1 : s ≠ 1 := fun h => by
          have hre := congrArg Complex.re h
          rw [Complex.one_re] at hre
          change β = 1 at hre; linarith
        have hρ_z1 : riemannZeta₁ s = 0 := by
          have h := riemannZeta_eq_inv_sub_mul hρ_ne1
          rw [hz0] at h
          exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ_ne1))
        have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (3 / 8) := by
          rw [Metric.mem_closedBall, dist_eq_norm, hρ_eq,
            show ((β : ℂ) + Complex.I * (t : ℂ)) - ((σ : ℂ) + Complex.I * (t : ℂ)) =
              ((β - σ : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonpos (by linarith)]
          have h1mβ : 1 - β ≤ 1 / (8000 * L_z) := by linarith
          have h1mβ_lt : 1 - β < 1 / 8000 := by
            refine h1mβ.trans_lt ?_; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hd_t : (1 / 10 : ℝ) * δ ≤ ‖((σ : ℂ) + Complex.I * (t : ℂ)) - 1‖ * (σ - 1) := by
          have him : (1 / 10 : ℝ) ≤ ‖((σ : ℂ) + Complex.I * (t : ℂ)) - 1‖ := by
            have h1 := Complex.abs_im_le_norm (((σ : ℂ) + Complex.I * (t : ℂ)) - 1)
            simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.one_im, mul_zero,
              one_mul, zero_add, sub_zero] at h1
            linarith only [h1, ht_lo]
          rw [hσ_m1]
          exact mul_le_mul_of_nonneg_right him hδ_pos.le
        have hB_t : Real.log (104 * (1251 / 1250 : ℝ) / ((1 / 10 : ℝ) * δ)) ≤
            (77 / 5 : ℝ) * L_z := by
          have harg_le : 104 * (1251 / 1250 : ℝ) / ((1 / 10 : ℝ) * δ) ≤ 2 ^ 22 := by
            have hinv : 1 / δ = 1700 * L_z := by dsimp only [δ]; rw [one_div, inv_div]; ring
            calc 104 * (1251 / 1250 : ℝ) / ((1 / 10 : ℝ) * δ)
                = 1040 * (1251 / 1250 : ℝ) * (1 / δ) := by ring
              _ = 1040 * (1251 / 1250 : ℝ) * (1700 * L_z) := by rw [hinv]
              _ ≤ 1040 * (1251 / 1250 : ℝ) * (1700 * (7 / 5)) := by gcongr
              _ ≤ 2 ^ 22 := by norm_num
          have h22 : Real.log (104 * (1251 / 1250 : ℝ) / ((1 / 10 : ℝ) * δ)) ≤ 22 * Real.log 2 := by
            have hpos : 0 < 104 * (1251 / 1250 : ℝ) / ((1 / 10 : ℝ) * δ) := by positivity
            calc Real.log _ ≤ Real.log (2 ^ 22) := Real.log_le_log hpos harg_le
              _ = 22 * Real.log 2 := by rw [Real.log_pow]; ring
          have h22_lt : 22 * Real.log 2 ≤ 77 / 5 := by linarith [log_two_lt_seven_tenths]
          nlinarith
        have hz1_t := zeta1_re_neg_logDeriv_le_box hσ1 hσ_le (by linarith) (by positivity) hd_t
          hB_t {s} (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hρ_z1⟩)
        have hre_s : (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) := by
          rw [hρ_eq]; exact re_inv_sub_same_im
        rw [Finset.sum_singleton, hre_s] at hz1_t
        have hd_2t : (1 / 10 : ℝ) * δ ≤
            ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ * (σ - 1) := by
          have him : (1 / 10 : ℝ) ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ := by
            have h1 := Complex.abs_im_le_norm (((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1)
            simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.one_im, mul_zero,
              one_mul, zero_add, sub_zero] at h1
            rw [abs_mul, abs_two] at h1
            linarith only [h1, ht_lo]
          rw [hσ_m1]
          exact mul_le_mul_of_nonneg_right him hδ_pos.le
        have hz1_2t := zeta1_re_neg_logDeriv_le_box hσ1 hσ_le
          (by rw [abs_mul]; norm_num; linarith) (by positivity) hd_2t hB_t ∅
          (fun _ h => by simp at h)
        simp only [Finset.sum_empty, sub_zero] at hz1_2t
        have harg3 : ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) := by
          push_cast; ring
        have hterm2 := hsplit t
        have hterm3 := hsplit (2 * t)
        rw [harg3] at hterm3 hz1_2t
        have hpole_t := hpole_re t ht_lo
        have hpole_2t := hpole_re (2 * t) (by rw [abs_mul]; norm_num; linarith)
        rw [harg3] at hpole_2t
        have hσ_mβ_pos : 0 < σ - β := by linarith
        have hσ_mβ_le : σ - β ≤ (9700 / (1700 * 8000)) / L_z := by
          have h1mβ : 1 - β ≤ 1 / (8000 * L_z) := by linarith
          calc σ - β = δ + (1 - β) := by dsimp only [σ]; ring
            _ ≤ 1 / (1700 * L_z) + 1 / (8000 * L_z) := by gcongr
            _ = (9700 / (1700 * 8000)) / L_z := by field_simp [hL_pos.ne']; ring
        have h_zero_lb : (1700 * 8000 / 9700 : ℝ) * L_z ≤ 1 / (σ - β) := by
          rw [le_div_iff₀ hσ_mβ_pos]
          calc (1700 * 8000 / 9700 : ℝ) * L_z * (σ - β)
              ≤ (1700 * 8000 / 9700 : ℝ) * L_z * ((9700 / (1700 * 8000)) / L_z) := by gcongr
            _ = 1 := by field_simp [hL_pos.ne']
        linarith only [h341, hterm1_bound, hterm2, hterm3, hpole_t, hpole_2t, hz1_t, hz1_2t,
          h_zero_lb, hL_pos]

end

#print axioms riemannZeta_deLaValleePoussin_zero_free_ge_one
#print axioms riemannZeta_deLaValleePoussin_zero_free

end ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
