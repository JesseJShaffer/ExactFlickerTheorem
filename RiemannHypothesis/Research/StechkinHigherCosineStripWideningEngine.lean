module

public import RiemannHypothesis.Research.StechkinHigherCosineStripPrelims
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripPrelims

@[expose] public section

/-!
# `GRH60b` Part 1 — Stechkin `1/√5` + `K=4` Strip Widening Beating `1/3698` & `Q2-OBS` Pinch

Unconditional widened zero-free strips, `#085` South-Pole disks, and `Q2-OBS` logarithmic pinch:
1. `riemannZeta_stechkin_k4_zero_free_1820`: `1 - 1 / (1820 * log(|t|+3)) ≤ σ` (all `t : ℝ`),
   strictly beating `1/3698` (`GRH38`) & `1/8000` (`GRH24`), plus `#085` ball `Metric.ball 0 (1/2500)`.
2. `dirichletL_nonreal_stechkin_k4_zero_free` & `generalCharUnitDiskH_nonreal_hemisphere_zero_free_2700`:
   `1/1410` (main `(χ^3 ≠ 1 ∧ χ^4 ≠ 1) ∨ |t| ≥ 1/2`) and `1/2700` (all `χ^2 ≠ 1`), beating `1/3614`.
3. `dirichletL_real_stechkin_zero_free_off_real_15000`: `1/15000` (`χ^2 = 1, χ ≠ 1, t ≠ 0`), beating `1/18732`.
4. `q2_obs_trigPoly_logarithmic_pinch` & `q2_obs_cayley_u1_tangential_pinch`: general `P_K` (`a₀ < a₁`)
   logarithmic strip `c / log(q(|t|+2))` and `#085` tangential pinch at `u = 1`.
-/

/-- **All-Height `K=4` Unconditional Zero-Free Strip for `riemannZeta` (`1 / 1820`, beating `1/3698` & `1/8000`):** -/
theorem riemannZeta_stechkin_k4_zero_free_1820 {s : ℂ}
    (hs : 1 - 1 / (1820 * Real.log (|s.im| + 3)) ≤ s.re) : riemannZeta s ≠ 0 := by
  set β : ℝ := s.re; set t : ℝ := s.im; set L_z : ℝ := Real.log (|t| + 3)
  have hL_gt1 : 1 < L_z := lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L_z := by linarith
  by_cases hs1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  · by_cases ht1 : 1 ≤ |t|
    · exact riemannZeta_stechkin_k4_zero_free_ge_one_1700 ht1 (le_trans (by
        have hdiv : 1 / (1820 * L_z) ≤ 1 / (1700 * L_z) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith) hs)
    · have ht_lt1 : |t| < 1 := not_le.mp ht1
      by_cases ht_small : |t| < 199 / 1000
      · have hnorm_sm1 : ‖s - 1‖ ≤ 1 / 5 := by
          have hs_sub : s - 1 = ((β - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
          have h1mβ : 1 - β ≤ 1 / (1820 * L_z) := by linarith only [hs]
          have h1mβ_lt : 1 - β < 1 / 1820 := h1mβ.trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
          rw [hs_sub]; calc ‖((β - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)‖ ≤ ‖((β - 1 : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
            _ = (1 - β) + |t| := by rw [Complex.norm_real, Real.norm_of_nonpos (by linarith [not_le.mp hs1]), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; ring
            _ ≤ 1 / 5 := by linarith
        exact riemannZeta_ne_zero_of_norm_sub_one_le_one_fifth hnorm_sm1
      · intro hz0; have ht_lo : 199 / 1000 ≤ |t| := not_lt.mp ht_small
        have hL_lo : 29 / 25 < L_z := log_gt_29_div_25' ht_lo
        have hL_hi : L_z < 13863 / 10000 := by
          have h1 := Real.log_lt_log (by positivity) (by linarith : |t| + 3 < 4)
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
          linarith [Real.log_two_lt_d9]
        set δ : ℝ := 1 / (520 * L_z); have hδ_pos : 0 < δ := by positivity
        have hδ_lt : δ < 1 / 600 := by dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        set σ : ℝ := 1 + δ
        have hσ1 : 1 < σ := by linarith
        have hσ_le : σ ≤ 1 + 1 / 600 := by linarith
        have hk4 := stechkin_invSqrt5_k4_pairing.1 hσ1 t
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, k4Coeff,
          Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at hk4
        have hterm0 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
        have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
        have hinv_eq : 1 / (σ - 1) = 520 * L_z := by rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
        have hterm0_bd : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ (520 + 4 * (25 / 29 : ℝ)) * L_z := by
          have h4_le : (4 : ℝ) ≤ 4 * (25 / 29 : ℝ) * L_z := by linarith
          linarith only [hterm0, hinv_eq, h4_le]
        have hsplit : ∀ y : ℝ, (-deriv riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) / riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))).re =
            (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - 1)).re +
              (-deriv riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ)) / riemannZeta₁ ((σ : ℂ) + Complex.I * (y : ℂ))).re := fun y => by
          have hne : (σ : ℂ) + Complex.I * (y : ℂ) ≠ 1 := fun h => by have hre := congrArg Complex.re h; simp at hre; linarith
          have hre1 : 1 ≤ ((σ : ℂ) + Complex.I * (y : ℂ)).re := by simp; linarith
          rw [neg_zeta_logDeriv_eq_zeta1 hne (riemannZeta_ne_zero_of_one_le_re hre1), Complex.sub_re, sub_eq_add_neg, neg_div, Complex.neg_re]
        have hinvL : 1 / L_z ≤ L_z / (29 / 25) ^ 2 := by rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
        have hpole_gen : ∀ y p_c : ℝ, 0 < p_c → 1 / p_c ≤ δ ^ 2 + y ^ 2 →
            (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - 1)).re ≤ (p_c / (520 * (29 / 25) ^ 2)) * L_z := fun y p_c hp hns_ge => by
          rw [show ((σ : ℂ) + Complex.I * (y : ℂ)) - 1 = (δ : ℂ) + Complex.I * (y : ℂ) by dsimp only [σ]; push_cast; ring, one_div, Complex.inv_re]
          have hre_num : ((δ : ℂ) + Complex.I * (y : ℂ)).re = δ := by simp
          have hns : Complex.normSq ((δ : ℂ) + Complex.I * (y : ℂ)) = δ ^ 2 + y ^ 2 := by rw [Complex.normSq_apply]; simp; ring
          rw [hre_num, hns]; calc δ / (δ ^ 2 + y ^ 2) ≤ δ / (1 / p_c) := div_le_div_of_nonneg_left hδ_pos.le (by positivity) hns_ge
            _ = (p_c / 520) * (1 / L_z) := by dsimp only [δ]; field_simp [hL_pos.ne', hp.ne']
            _ ≤ (p_c / 520) * (L_z / (29 / 25) ^ 2) := mul_le_mul_of_nonneg_left hinvL (by positivity)
            _ = (p_c / (520 * (29 / 25) ^ 2)) * L_z := by ring
        have hd_im : ∀ y d_c : ℝ, d_c ≤ |y| → d_c * δ ≤ ‖((σ : ℂ) + Complex.I * (y : ℂ)) - 1‖ * (σ - 1) := fun y d_c hdy => by
          have him := Complex.abs_im_le_norm (((σ : ℂ) + Complex.I * (y : ℂ)) - 1)
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.one_im, mul_zero, one_mul, zero_add, sub_zero] at him
          rw [hσ_m1]; exact mul_le_mul_of_nonneg_right (hdy.trans him) hδ_pos.le
        have hlog_arg : ∀ M_bd d_c : ℝ, ∀ m_pow : ℕ, 0 < M_bd → 0 < d_c →
            2 * M_bd * (601 / 600 : ℝ) * 520 * (13863 / 10000 : ℝ) / d_c ≤ (2 : ℝ) ^ m_pow →
            Real.log (2 * M_bd * (601 / 600 : ℝ) / (d_c * δ)) ≤ ((m_pow : ℝ) * (69315 / 100000 : ℝ) * (25 / 29 : ℝ)) * L_z := by
          intro M_bd d_c m_pow hMp hdp hle2
          have harg_le : 2 * M_bd * (601 / 600 : ℝ) / (d_c * δ) ≤ (2 : ℝ) ^ m_pow := by
            have h1 : 1 / δ = 520 * L_z := by dsimp only [δ]; rw [one_div, inv_div]; ring
            calc 2 * M_bd * (601 / 600 : ℝ) / (d_c * δ) = 2 * M_bd * (601 / 600 : ℝ) * (1 / δ) / d_c := by ring
              _ = 2 * M_bd * (601 / 600 : ℝ) * (520 * L_z) / d_c := by rw [h1]
              _ ≤ 2 * M_bd * (601 / 600 : ℝ) * (520 * (13863 / 10000 : ℝ)) / d_c := by gcongr
              _ ≤ (2 : ℝ) ^ m_pow := by
                  rw [show 2 * M_bd * (601 / 600 : ℝ) * (520 * (13863 / 10000 : ℝ)) / d_c =
                    2 * M_bd * (601 / 600 : ℝ) * 520 * (13863 / 10000 : ℝ) / d_c by ring]
                  exact hle2
          calc Real.log (2 * M_bd * (601 / 600 : ℝ) / (d_c * δ)) ≤ Real.log ((2 : ℝ) ^ m_pow) :=
                Real.log_le_log (by positivity) harg_le
            _ = (m_pow : ℝ) * Real.log 2 := by rw [Real.log_pow]
            _ ≤ (m_pow : ℝ) * (69315 / 100000 : ℝ) := by gcongr; linarith [Real.log_two_lt_d9]
            _ ≤ ((m_pow : ℝ) * (69315 / 100000 : ℝ) * (25 / 29 : ℝ)) * L_z := by nlinarith
        have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
        have hρ_ne1 : s ≠ 1 := fun h => by have hre := congrArg Complex.re h; rw [Complex.one_re] at hre; change β = 1 at hre; linarith [not_le.mp hs1]
        have hρ_z1 : riemannZeta₁ s = 0 := (mul_eq_zero.mp ((riemannZeta_eq_inv_sub_mul hρ_ne1).symm.trans (by rw [hz0]))).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ_ne1))
        have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (9 / 20) := by
          rw [hρ_eq]; exact mem_closedBall_strip (not_le.mp hs1) hs (by rw [hσ_m1]; exact hδ_pos)
            (by rw [hσ_m1]; have : 1 / (1820 * L_z) < 1 / 1820 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
                linarith)
        have hz1_1 := zeta1_re_neg_logDeriv_box_R910' hσ1 hσ_le (by norm_num)
          (fun _ hz => zeta1_box_M_bound_R910' σ t 59 hσ1 hσ_le (by nlinarith [ht_lt1, abs_nonneg t]) hz)
          (by positivity) (hd_im t (199 / 1000) ht_lo) (hlog_arg 59 (199 / 1000) 19 (by norm_num) (by norm_num) (by norm_num))
          {s} (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hρ_z1⟩)
        rw [Finset.sum_singleton, show (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) from
          by rw [hρ_eq]; exact re_inv_sub_same_im] at hz1_1
        have hz1_empty : ∀ (k : ℕ) (M_bd d_c : ℝ) (m_pow : ℕ), 0 < M_bd → 0 < d_c →
            1 + (9 / 10 + 1 / 600 + |(k : ℝ) * t|) * (1 + 10 * (1902 / 1000 + |(k : ℝ) * t|)) ≤ M_bd →
            d_c ≤ |(k : ℝ) * t| →
            2 * M_bd * (601 / 600 : ℝ) * 520 * (13863 / 10000 : ℝ) / d_c ≤ (2 : ℝ) ^ m_pow →
            (-deriv riemannZeta₁ ((σ : ℂ) + Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) /
              riemannZeta₁ ((σ : ℂ) + Complex.I * (((k : ℝ) * t : ℝ) : ℂ))).re ≤
              (40 / 9 : ℝ) * (((m_pow : ℝ) * (69315 / 100000 : ℝ) * (25 / 29 : ℝ)) * L_z) :=
          fun k M_bd d_c m_pow hM hd hMk hdk hl2 => by
            have hbox := zeta1_re_neg_logDeriv_box_R910' hσ1 hσ_le hM
              (fun _ hz => zeta1_box_M_bound_R910' σ ((k : ℝ) * t) M_bd hσ1 hσ_le hMk hz)
              (by positivity) (hd_im ((k : ℝ) * t) d_c hdk) (hlog_arg M_bd d_c m_pow hM hd hl2) ∅ (fun _ h => by simp at h)
            simp only [Finset.sum_empty, sub_zero] at hbox; exact hbox
        have hz1_2 := hz1_empty 2 118 (398 / 1000) 19 (by norm_num) (by norm_num)
          (by rw [abs_mul, abs_of_nonneg (by positivity)]; norm_num; nlinarith only [ht_lt1, abs_nonneg t])
          (by rw [abs_mul, abs_of_nonneg (by positivity)]; norm_num; linarith only [ht_lo]) (by norm_num)
        have hz1_3 := hz1_empty 3 197 (597 / 1000) 19 (by norm_num) (by norm_num)
          (by rw [abs_mul, abs_of_nonneg (by positivity)]; norm_num; nlinarith only [ht_lt1, abs_nonneg t])
          (by rw [abs_mul, abs_of_nonneg (by positivity)]; norm_num; linarith only [ht_lo]) (by norm_num)
        have hz1_4 := hz1_empty 4 296 (796 / 1000) 20 (by norm_num) (by norm_num)
          (by rw [abs_mul, abs_of_nonneg (by positivity)]; norm_num; nlinarith only [ht_lt1, abs_nonneg t])
          (by rw [abs_mul, abs_of_nonneg (by positivity)]; norm_num; linarith only [ht_lo]) (by norm_num)
        have hp1 := hpole_gen t 26 (by norm_num) (by nlinarith only [ht_lo, sq_abs t, abs_nonneg t, hδ_pos])
        have hp2 := hpole_gen (2 * t) 7 (by norm_num) (by nlinarith only [ht_lo, sq_abs t, abs_nonneg t, hδ_pos])
        have hp3 := hpole_gen (3 * t) 3 (by norm_num) (by nlinarith only [ht_lo, sq_abs t, abs_nonneg t, hδ_pos])
        have hp4 := hpole_gen (4 * t) 2 (by norm_num) (by nlinarith only [ht_lo, sq_abs t, abs_nonneg t, hδ_pos])
        have h2340 : (520 : ℝ) * 1820 / 2340 = 520 * 1820 / (520 + 1820) := by norm_num
        have h_zero_lb : (520 * 1820 / 2340 : ℝ) * L_z ≤ 1 / (σ - β) := by
          rw [h2340, show σ - β = 1 / (520 * L_z) + (1 - β) by dsimp only [σ, δ]; ring]
          exact inv_delta_add_one_sub_ge (D := 520) (R_s := 1820) (L := L_z) (β := β) (by norm_num) (by norm_num) hL_pos
            (not_le.mp hs1) hs
        have ht1_bd : (-deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
            (26 / (520 * (29 / 25) ^ 2) + 40 / 9 * (19 * (69315 / 100000) * (25 / 29)) - 520 * 1820 / 2340) * L_z := by
          linarith only [hsplit t, hp1, hz1_1, h_zero_lb]
        have ht2_bd : (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤
            (7 / (520 * (29 / 25) ^ 2) + 40 / 9 * (19 * (69315 / 100000) * (25 / 29))) * L_z := by
          rw [show (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((2 : ℝ) * t : ℝ) : ℂ) by push_cast; ring]
          linarith only [hsplit ((2 : ℝ) * t), hp2, hz1_2]
        have ht3_bd : (-deriv riemannZeta ((σ : ℂ) + 3 * Complex.I * (t : ℂ)) / riemannZeta ((σ : ℂ) + 3 * Complex.I * (t : ℂ))).re ≤
            (3 / (520 * (29 / 25) ^ 2) + 40 / 9 * (19 * (69315 / 100000) * (25 / 29))) * L_z := by
          rw [show (σ : ℂ) + 3 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((3 : ℝ) * t : ℝ) : ℂ) by push_cast; ring]
          linarith only [hsplit ((3 : ℝ) * t), hp3, hz1_3]
        have ht4_bd : (-deriv riemannZeta ((σ : ℂ) + 4 * Complex.I * (t : ℂ)) / riemannZeta ((σ : ℂ) + 4 * Complex.I * (t : ℂ))).re ≤
            (2 / (520 * (29 / 25) ^ 2) + 40 / 9 * (20 * (69315 / 100000) * (25 / 29))) * L_z := by
          rw [show (σ : ℂ) + 4 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((4 : ℝ) * t : ℝ) : ℂ) by push_cast; ring]
          linarith only [hsplit ((4 : ℝ) * t), hp4, hz1_4]
        let C_num : ℝ := 47 * (520 + 4 * (25 / 29 : ℝ)) +
          80 * (26 / (520 * (29 / 25) ^ 2) + 40 / 9 * (19 * (69315 / 100000) * (25 / 29)) - 520 * 1820 / 2340) +
          49 * (7 / (520 * (29 / 25) ^ 2) + 40 / 9 * (19 * (69315 / 100000) * (25 / 29))) +
          20 * (3 / (520 * (29 / 25) ^ 2) + 40 / 9 * (19 * (69315 / 100000) * (25 / 29))) +
          4 * (2 / (520 * (29 / 25) ^ 2) + 40 / 9 * (20 * (69315 / 100000) * (25 / 29)))
        have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
        have hsum_le : 0 ≤ C_num * L_z := by dsimp only [C_num]; linarith only [hk4, hterm0_bd, ht1_bd, ht2_bd, ht3_bd, ht4_bd]
        nlinarith only [hC_neg, hL_pos, hsum_le]

private lemma xiUnitDiskH_ne_zero_of_zeta_ne_zero' {u : ℂ} (hu : ‖u‖ < 1) (hu0 : u ≠ 0)
    (hzeta : riemannZeta (1 / (1 - u)) ≠ 0) : xiUnitDiskH u ≠ 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨_, hs0, hmob⟩, _, _, _, _⟩ := mobius_crescent_exact hu1
  set s : ℂ := 1 / (1 - u)
  have hs1 : s ≠ 1 := fun h => by
    have : mobiusUnitDiskU s = 0 := by rw [h]; unfold mobiusUnitDiskU; norm_num
    rw [hmob] at this; exact hu0 this
  have hcomp_ne : completedRiemannZeta s ≠ 0 := fun h0 => by
    rw [riemannZeta_def_of_ne_zero hs0, h0, zero_div] at hzeta; exact hzeta rfl
  rw [← hmob, xiUnitDiskH_origin_and_circle_ray.2.1 s hs0,
    completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) hcomp_ne

private lemma generalCharUnitDiskH_ne_zero_of_L_ne_zero' {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {u : ℂ} (hu : ‖u‖ < 1)
    (hL : DirichletCharacter.LFunction χ (1 / (1 - u)) ≠ 0) : generalCharUnitDiskH N χ u ≠ 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨_, hs0, _⟩, _, _, _, _⟩ := mobius_crescent_exact hu1
  set s : ℂ := 1 / (1 - u)
  have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := fun h0 => by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h0, zero_div] at hL; exact hL rfl
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hpow_ne : (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN_c0)
  unfold generalCharUnitDiskH; rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
  exact mul_ne_zero hpow_ne hcomp_ne

/-- **Tightened `#085` Hemisphere Crescent + South-Pole Ball (`1 / 1820`, `1 / 2500`):**
    Strictly beats `GRH38` (`1 / 3698` crescent and `1 / 5200` ball) and `GRH24` (`1 / 8000`, `1 / 9000`). -/
theorem xiUnitDiskH_hemisphere_crescent_zero_free_tight_1820 :
    (∀ u : ℂ, ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (1820 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (1 / 2500), xiUnitDiskH u ≠ 0) ∧
    (∀ u : ℂ, 1 / 2500 ≤ ‖u‖ → ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (1820 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0) := by
  have hcresc_fn : ∀ u : ℂ, ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (1820 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0 := fun u hu hcresc => by
    by_cases hu0 : u = 0
    · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
      obtain ⟨⟨h1u_ne, _, _⟩, hcr, _, _, _⟩ := mobius_crescent_exact hu1
      set s : ℂ := 1 / (1 - u)
      have hre_bound : 1 - 1 / (1820 * Real.log (|s.im| + 3)) ≤ s.re := by
        have hle1 : (1 - s.re) * Complex.normSq (1 - u) ≤
            (1 / (1820 * Real.log (|s.im| + 3))) * Complex.normSq (1 - u) := by
          rw [← hcr]; simpa [div_eq_inv_mul, mul_comm] using hcresc
        linarith only [le_of_mul_le_mul_right hle1 (Complex.normSq_pos.mpr h1u_ne)]
      exact xiUnitDiskH_ne_zero_of_zeta_ne_zero' hu hu0 (riemannZeta_stechkin_k4_zero_free_1820 hre_bound)
  refine ⟨hcresc_fn, ?_, fun u _ hu1 hc => hcresc_fn u hu1 hc⟩
  · intro u hu
    by_cases hu0 : u = 0
    · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu_norm : ‖u‖ < 1 / 2500 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hu_lt1 : ‖u‖ < 1 := hu_norm.trans (by norm_num)
      obtain ⟨_, hre_strict, him_bd, _⟩ := mobius_south_pole_re_im_bounds hu_lt1
      set s : ℂ := 1 / (1 - u)
      have hden_ge : (1 / 2 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      have him_lt : |s.im| < 1 / 1000 :=
        (him_bd.trans (div_le_div₀ (by norm_num) hu_norm.le (by norm_num) hden_ge)).trans_lt (by norm_num)
      have hlog_lt : Real.log (|s.im| + 3) < 11 / 10 :=
        (Real.log_lt_log (by positivity) (by linarith)).trans log_three_point_zero_zero_one_lt
      have hlog_pos : 0 < Real.log (|s.im| + 3) :=
        zero_lt_one.trans (lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])))
      have h1m_lt : 1 - s.re < 1 / (1820 * Real.log (|s.im| + 3)) := by
        calc 1 - s.re < ‖u‖ := hre_strict hu0
          _ < 1 / 2500 := hu_norm
          _ < 1 / (1820 * Real.log (|s.im| + 3)) := div_lt_div_of_pos_left one_pos (by positivity) (by linarith only [hlog_lt])
      exact xiUnitDiskH_ne_zero_of_zeta_ne_zero' hu_lt1 hu0 (riemannZeta_stechkin_k4_zero_free_1820 (by linarith only [h1m_lt]))

/-- **Widened Non-Real Dirichlet `L(s, χ)` Zero-Free Strip & `#085` Disk (`1 / 1410` main, `1 / 2700` all `χ^2 ≠ 1`, beating `1 / 3614`):** -/
theorem dirichletL_nonreal_stechkin_k4_zero_free {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 ≠ 1) :
    (∀ {s : ℂ}, ((χ ^ 3 ≠ 1 ∧ χ ^ 4 ≠ 1) ∨ 1 / 2 ≤ |s.im|) →
      1 - 1 / (1410 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re →
      DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {s : ℂ}, 1 - 1 / (2700 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re →
      DirichletCharacter.LFunction χ s ≠ 0) ∧
    (χ.IsPrimitive → ∀ u ∈ Metric.ball (0 : ℂ) (1 / (2700 * Real.log (4 * (N : ℝ)))),
      generalCharUnitDiskH N χ u ≠ 0) := by
  have hχ : χ ≠ 1 := fun h => hχ2 (by rw [h, one_pow])
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hmain : ∀ {s : ℂ}, ((χ ^ 3 ≠ 1 ∧ χ ^ 4 ≠ 1) ∨ 1 / 2 ≤ |s.im|) →
      1 - 1 / (1410 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
    intro s hcond hs
    by_cases hs1 : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
    · intro hz0; set β : ℝ := s.re; set t : ℝ := s.im; set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
      have hL_gt : (5 / 3 : ℝ) < L_N := lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))
      have hL_pos : 0 < L_N := by linarith
      set δ : ℝ := 1 / (400 * L_N); have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < 1 / 500 := by dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      set σ : ℝ := 1 + δ
      have hσ1 : 1 < σ := by linarith
      have hσ_le : σ ≤ 1 + 1 / 500 := by linarith
      have hk4 := stechkin_invSqrt5_k4_pairing.2.1 χ hσ1 t
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, k4Coeff,
        pow_zero, pow_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at hk4
      have htriv0 := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
      have hzeta0 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
      have hinv_eq : 1 / (σ - 1) = 400 * L_N := by rw [show σ - 1 = δ by dsimp only [σ]; ring]; dsimp only [δ]; rw [one_div, inv_div]; ring
      have ht0_bd : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤ (400 + 12 / 5) * L_N := by
        have h4 : (4 : ℝ) ≤ (12 / 5 : ℝ) * L_N := by linarith
        linarith only [htriv0, hzeta0, hinv_eq, h4]
      have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
      have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (2 / 5) := by
        rw [hρ_eq]; exact mem_closedBall_strip (not_le.mp hs1) hs (by rw [show σ - 1 = δ by dsimp only [σ]; ring]; exact hδ_pos)
          (by rw [show σ - 1 = δ by dsimp only [σ]; ring]
              have : 1 / (1410 * L_N) < 1 / 1410 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
              linarith)
      have hc39 : (5 : ℝ) * ((15 : ℕ) * (7 / 10 : ℝ) / (5 / 3 : ℝ) + 3 / 2) ≤ 39 := by norm_num
      have ht1 := dirichletL_re_neg_logDeriv_R45 (D_max := 400) hN2 hχ hσ1 hσ_le (by linarith [abs_nonneg t]) (by rw [hinv_eq])
        15 (by norm_num) 39 hc39 {s} (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
      rw [Finset.sum_singleton, show (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) from
        by rw [hρ_eq]; exact re_inv_sub_same_im] at ht1
      have ht1_bd : (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤ 39 * L_N - 1 / (σ - β) := by
        have hord : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
          exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos ((LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _))
            (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith))
            (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hz0
        have hpos1 : 0 < 1 / (σ - β) := div_pos one_pos (by linarith [not_le.mp hs1])
        nlinarith only [ht1, hord, hpos1]
      have ht2 := dirichletL_re_neg_logDeriv_R45 (D_max := 400) (y := 2 * t) (t := t) hN2 hχ2 hσ1 hσ_le
        (by rw [abs_mul, abs_two]; linarith [abs_nonneg t]) (by rw [hinv_eq]) 15 (by norm_num) 39 hc39 ∅ (fun _ h => by simp at h)
      simp only [Finset.sum_empty, sub_zero] at ht2
      rw [show (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) by push_cast; ring] at ht2
      have h_triv_or_ne : ∀ (k : ℕ), 3 ≤ k → k ≤ 4 →
          (-deriv (DirichletCharacter.LFunction (χ ^ k)) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction (χ ^ k) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re ≤ 40 * L_N := by
        intro k hk3 hk4_le
        by_cases hψ1 : χ ^ k = 1
        · have ht_half : 1 / 2 ≤ |t| := by
            rcases hcond with ⟨h3, h4⟩ | ht_h
            · interval_cases k <;> contradiction
            · exact ht_h
          have hy1 : 1 ≤ |(k : ℝ) * t| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
            have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
            nlinarith [ht_half]
          have hy_le : |(k : ℝ) * t| ≤ 4 * |t| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
            have hk4r : (k : ℝ) ≤ 4 := by exact_mod_cast hk4_le
            nlinarith [abs_nonneg t]
          have htriv_z := trivChar_neg_logDeriv_sub_zeta_norm_le (N := N) (s := (σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) (by simp; linarith)
          have hlogN_le : Real.log (N : ℝ) ≤ L_N := Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
          have hre := Complex.re_le_norm (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N))
              ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) -
            (-deriv riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
              riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))))
          have hm14 : 40 * (501 / 500 : ℝ) * 400 ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
          have hc37 : 5 * (((14 : ℕ) : ℝ) * (7 / 10 : ℝ) / (5 / 3 : ℝ) + 3 / 2) ≤ (37 : ℝ) := by norm_num
          have hzt := zeta_re_neg_logDeriv_R45 (B_arg := (N : ℝ)) (D_max := 400) (L_lb := 5 / 3) (c_bc := 37)
            (y := (k : ℝ) * t) (t := t) hσ1 hσ_le hy1 hy_le (by linarith) (by norm_num) (by norm_num) hL_gt
            (by rw [hinv_eq]) 14 hm14 hc37 ∅ (fun _ h => by simp at h)
          simp only [Finset.sum_empty, sub_zero] at hzt
          rw [show (σ : ℂ) + Complex.I * (((k : ℝ) * t : ℝ) : ℂ) = (σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ) by push_cast; ring] at hzt
          rw [Complex.sub_re] at hre
          change (-deriv riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ)) /
            riemannZeta ((σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ))).re ≤ 37 * L_N at hzt
          rw [hψ1]; linarith only [hre, htriv_z, hlogN_le, hzt, hL_pos]
        · have htk := dirichletL_re_neg_logDeriv_R45 (D_max := 400) (y := (k : ℝ) * t) (t := t) hN2 hψ1 hσ1 hσ_le
            (by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
              have hk4r : (k : ℝ) ≤ 4 := by exact_mod_cast hk4_le
              nlinarith [abs_nonneg t])
            (by rw [hinv_eq]) 15 (by norm_num) 39 hc39 ∅ (fun _ h => by simp at h)
          simp only [Finset.sum_empty, sub_zero] at htk
          rw [show (σ : ℂ) + Complex.I * (((k : ℝ) * t : ℝ) : ℂ) = (σ : ℂ) + (k : ℂ) * Complex.I * (t : ℂ) by push_cast; ring] at htk
          linarith only [htk, hL_pos]
      have ht3 := h_triv_or_ne 3 (by norm_num) (by norm_num)
      have ht4 := h_triv_or_ne 4 (by norm_num) (by norm_num)
      have h1810 : (400 : ℝ) * 1410 / 1810 = 400 * 1410 / (400 + 1410) := by norm_num
      have h_zero_lb : (400 * 1410 / 1810 : ℝ) * L_N ≤ 1 / (σ - β) := by
        rw [h1810, show σ - β = 1 / (400 * L_N) + (1 - β) by dsimp only [σ, δ]; ring]
        exact inv_delta_add_one_sub_ge (D := 400) (R_s := 1410) (L := L_N) (β := β) (by norm_num) (by norm_num) hL_pos
          (not_le.mp hs1) hs
      let C_num : ℝ := 47 * (400 + 12 / 5) + 80 * (39 - 400 * 1410 / 1810) + 49 * 39 + (20 + 4) * 40
      have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
      have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [hk4, ht0_bd, ht1_bd, ht2, ht3, ht4, h_zero_lb]
      nlinarith only [hC_neg, hL_pos, hsum_le]
  have hall : ∀ {s : ℂ}, 1 - 1 / (2700 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
    intro s hs
    by_cases hcond : (χ ^ 3 ≠ 1 ∧ χ ^ 4 ≠ 1) ∨ 1 / 2 ≤ |s.im|
    · refine hmain hcond (le_trans ?_ hs)
      have hL_pos : 0 < Real.log ((N : ℝ) * (|s.im| + 3)) :=
        lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])))
      linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith : 1410 * Real.log ((N : ℝ) * (|s.im| + 3)) ≤ 2700 * Real.log ((N : ℝ) * (|s.im| + 3)))]
    · by_cases hs1 : 1 ≤ s.re
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
      · intro hz0; set β : ℝ := s.re; set t : ℝ := s.im; set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
        have hL_gt : (5 / 3 : ℝ) < L_N := lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))
        have hL_pos : 0 < L_N := by linarith
        set δ : ℝ := 1 / (400 * L_N); have hδ_pos : 0 < δ := by positivity
        have hδ_lt : δ < 1 / 500 := by dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        set σ : ℝ := 1 + δ
        have hσ1 : 1 < σ := by linarith
        have hσ_le : σ ≤ 1 + 1 / 500 := by linarith
        have h341 := dirichlet_three_four_one_logDeriv_nonneg χ hσ1 t
        have htriv0 := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
        have hzeta0 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
        have hinv_eq : 1 / (σ - 1) = 400 * L_N := by rw [show σ - 1 = δ by dsimp only [σ]; ring]; dsimp only [δ]; rw [one_div, inv_div]; ring
        have ht0_bd : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤ (400 + 12 / 5) * L_N := by
          have h4 : (4 : ℝ) ≤ (12 / 5 : ℝ) * L_N := by linarith
          linarith only [htriv0, hzeta0, hinv_eq, h4]
        have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
        have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (2 / 5) := by
          rw [hρ_eq]; exact mem_closedBall_strip (not_le.mp hs1) hs (by rw [show σ - 1 = δ by dsimp only [σ]; ring]; exact hδ_pos)
            (by rw [show σ - 1 = δ by dsimp only [σ]; ring]
                have : 1 / (2700 * L_N) < 1 / 2700 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
                linarith)
        have hc37 : (5 : ℝ) * ((14 : ℕ) * (7 / 10 : ℝ) / (5 / 3 : ℝ) + 3 / 2) ≤ 37 := by norm_num
        have ht1 := dirichletL_re_neg_logDeriv_R45 (D_max := 400) hN2 hχ hσ1 hσ_le (by linarith [abs_nonneg t]) (by rw [hinv_eq])
          14 (by norm_num) 37 hc37 {s} (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
        rw [Finset.sum_singleton, show (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) from
          by rw [hρ_eq]; exact re_inv_sub_same_im] at ht1
        have ht1_bd : (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤ 37 * L_N - 1 / (σ - β) := by
          have hord : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
            exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos ((LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _))
              (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith))
              (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hz0
          have hpos1 : 0 < 1 / (σ - β) := div_pos one_pos (by linarith [not_le.mp hs1])
          nlinarith only [ht1, hord, hpos1]
        have ht2 := dirichletL_re_neg_logDeriv_R45 (D_max := 400) (y := 2 * t) (t := t) hN2 hχ2 hσ1 hσ_le
          (by rw [abs_mul, abs_two]; linarith [abs_nonneg t]) (by rw [hinv_eq]) 14 (by norm_num) 37 hc37 ∅ (fun _ h => by simp at h)
        simp only [Finset.sum_empty, sub_zero] at ht2
        rw [show (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) by push_cast; ring] at ht2
        have h3100 : (400 : ℝ) * 2700 / 3100 = 400 * 2700 / (400 + 2700) := by norm_num
        have h_zero_lb : (400 * 2700 / 3100 : ℝ) * L_N ≤ 1 / (σ - β) := by
          rw [h3100, show σ - β = 1 / (400 * L_N) + (1 - β) by dsimp only [σ, δ]; ring]
          exact inv_delta_add_one_sub_ge (D := 400) (R_s := 2700) (L := L_N) (β := β) (by norm_num) (by norm_num) hL_pos
            (not_le.mp hs1) hs
        let C_num : ℝ := 3 * (400 + 12 / 5) + 4 * (37 - 400 * 2700 / 3100) + 37
        have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
        have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [h341, ht0_bd, ht1_bd, ht2, h_zero_lb]
        nlinarith only [hC_neg, hL_pos, hsum_le]
  refine ⟨hmain, hall, fun hprim u hu => ?_⟩
  have hlog4N_gt : (5 / 3 : ℝ) < Real.log (4 * (N : ℝ)) :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by linarith))
  have hu_norm : ‖u‖ < 1 / (2700 * Real.log (4 * (N : ℝ))) := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hu_4500 : ‖u‖ ≤ 1 / 4500 := hu_norm.le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hu_lt1 : ‖u‖ < 1 := hu_4500.trans_lt (by norm_num)
  obtain ⟨hre_bound, _, him_bd, _⟩ := mobius_south_pole_re_im_bounds hu_lt1
  set s : ℂ := 1 / (1 - u)
  have him_lt : |s.im| < 1 := by
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hu_4500]
    exact (him_bd.trans (div_le_div₀ (by norm_num) hu_4500 (by norm_num) hden_ge)).trans_lt (by norm_num)
  have hlog_lt : Real.log ((N : ℝ) * (|s.im| + 3)) < Real.log (4 * (N : ℝ)) :=
    Real.log_lt_log (by positivity) (by nlinarith [abs_nonneg s.im])
  have hlog_pos : 0 < Real.log ((N : ℝ) * (|s.im| + 3)) :=
    lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])))
  have h1m_le : 1 - s.re ≤ 1 / (2700 * Real.log ((N : ℝ) * (|s.im| + 3))) := by
    calc 1 - s.re ≤ ‖u‖ / (1 + ‖u‖) := hre_bound
      _ ≤ ‖u‖ := div_le_self (norm_nonneg u) (by linarith [norm_nonneg u])
      _ ≤ 1 / (2700 * Real.log (4 * (N : ℝ))) := hu_norm.le
      _ ≤ 1 / (2700 * Real.log ((N : ℝ) * (|s.im| + 3))) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hlog_lt])
  exact generalCharUnitDiskH_ne_zero_of_L_ne_zero' hN2 hprim hu_lt1 (hall (by linarith only [h1m_le]))

/-- **Widened Off-Real Zero-Free Strip for Real Primitive `χ` (`1 / 15000`, beating `1 / 18732`):** -/
theorem dirichletL_real_stechkin_zero_free_off_real_15000 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) {s : ℂ} (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (15000 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
  · intro hz0; set β : ℝ := s.re; set t : ℝ := s.im; set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
    have hL_gt : (5 / 3 : ℝ) < L_N := lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))
    have hL_pos : 0 < L_N := by linarith
    set δ : ℝ := 1 / (1000 * L_N); have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 1600 := by dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    set σ : ℝ := 1 + δ; have hσ1 : 1 < σ := by linarith
    have hinv_eq : 1 / (σ - 1) = 1000 * L_N := by rw [show σ - 1 = δ by dsimp only [σ]; ring]; dsimp only [δ]; rw [one_div, inv_div]; ring
    have htriv0 := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
    have hzeta0 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
    have ht0_bd : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤ (1000 + 12 / 5) * L_N := by
      have h4 : (4 : ℝ) ≤ (12 / 5 : ℝ) * L_N := by linarith
      linarith only [htriv0, hzeta0, hinv_eq, h4]
    have hσ_mβ_pos : 0 < σ - β := by linarith [not_le.mp hs1]
    have h16000 : (1000 : ℝ) * 15000 / 16000 = 1000 * 15000 / (1000 + 15000) := by norm_num
    have h_zero_lb : (1000 * 15000 / 16000 : ℝ) * L_N ≤ 1 / (σ - β) := by
      rw [h16000, show σ - β = 1 / (1000 * L_N) + (1 - β) by dsimp only [σ, δ]; ring]
      exact inv_delta_add_one_sub_ge (D := 1000) (R_s := 15000) (L := L_N) (β := β) (by norm_num) (by norm_num) hL_pos
        (not_le.mp hs1) hs
    have h1mβ_lt : 1 - β < 1 / 20000 := (by linarith [hs] : 1 - β ≤ 1 / (15000 * L_N)).trans_lt
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    by_cases ht_tiny : |t| < δ / 2
    · have hreal := dirichlet_real_one_add_logDeriv_nonneg hχ2 hσ1
      have hs_conj : DirichletCharacter.LFunction χ (starRingEnd ℂ s) = 0 := by
        rw [LFunction_conj_of_sq_eq_one hχ hχ2 s, hz0, map_zero]
      have hs_ne_conj : s ≠ starRingEnd ℂ s := fun h => by
        have him := congrArg Complex.im h; simp only [Complex.conj_im] at him; exact ht_ne (by change t = -t at him; linarith)
      have hs_cb : s ∈ Metric.closedBall (σ : ℂ) (2 / 5) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hρ_eq,
          show (β : ℂ) + Complex.I * (t : ℂ) - (σ : ℂ) = ((β - σ : ℝ) : ℂ) + Complex.I * (t : ℂ) by push_cast; ring]
        calc ‖((β - σ : ℝ) : ℂ) + Complex.I * (t : ℂ)‖ ≤ ‖((β - σ : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
          _ = (σ - β) + |t| := by rw [Complex.norm_real, Real.norm_of_nonpos (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; ring
          _ ≤ 2 / 5 := by linarith
      have hconj_cb : starRingEnd ℂ s ∈ Metric.closedBall (σ : ℂ) (2 / 5) := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show starRingEnd ℂ s - (σ : ℂ) = starRingEnd ℂ (s - (σ : ℂ)) by simp only [map_sub, Complex.conj_ofReal], Complex.norm_conj]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hs_cb
      have hL0 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 (by linarith) (y := 0) (t := t)
        (by simp [abs_nonneg]) (by rw [hinv_eq]) 16 (by norm_num) 42 (by norm_num)
        {s, starRingEnd ℂ s} (fun ρ hρ => by
          rcases Finset.mem_insert.mp hρ with rfl | h2
          · simpa using ⟨hs_cb, hz0⟩
          · rw [Finset.mem_singleton] at h2; subst h2; simpa using ⟨hconj_cb, hs_conj⟩)
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at hL0
      have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball (σ : ℂ) 1) :=
        (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
      have hf0 : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
      have hord_s : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
        exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0 (Metric.closedBall_subset_ball (by norm_num) hs_cb) hz0
      have hord_c : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (starRingEnd ℂ s)).toNat := by
        exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0 (Metric.closedBall_subset_ball (by norm_num) hconj_cb) hs_conj
      have hre_each : (4 / 5 : ℝ) * (1 / (σ - β)) ≤ (1 / ((σ : ℂ) - s)).re := by
        rw [show (4 / 5 : ℝ) * (1 / (σ - β)) = (4 / 5 : ℝ) / (σ - β) by ring, one_div, Complex.inv_re, Complex.sub_re, hρ_eq]
        simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hns : Complex.normSq ((σ : ℂ) - ((β : ℂ) + Complex.I * (t : ℂ))) = (σ - β) ^ 2 + t ^ 2 := by
          rw [Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
        rw [hns]
        have ht2_le : t ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith only [ht_tiny, sq_abs t, abs_nonneg t]
        have hδ_le_m : δ ≤ σ - β := by dsimp only [σ]; linarith only [not_le.mp hs1]
        have hns_le : (σ - β) ^ 2 + t ^ 2 ≤ (5 / 4 : ℝ) * (σ - β) ^ 2 := by nlinarith only [ht2_le, hδ_le_m, hδ_pos]
        rw [div_le_div_iff₀ hσ_mβ_pos (by positivity)]; nlinarith only [hns_le, hσ_mβ_pos]
      have hre_conj : (1 / ((σ : ℂ) - starRingEnd ℂ s)).re = (1 / ((σ : ℂ) - s)).re := by
        rw [show (σ : ℂ) - starRingEnd ℂ s = starRingEnd ℂ ((σ : ℂ) - s) by simp only [map_sub, Complex.conj_ofReal],
          one_div, one_div, ← map_inv₀, Complex.conj_re]
      have hinv_nn : 0 ≤ (1 / ((σ : ℂ) - s)).re := by linarith only [hre_each, show (0 : ℝ) < (4 / 5 : ℝ) * (1 / (σ - β)) by positivity]
      have hpair_sum : 2 * ((4 / 5 : ℝ) * (1 / (σ - β))) ≤
          ∑ ρ ∈ ({s, starRingEnd ℂ s} : Finset ℂ), ((analyticOrderAt (DirichletCharacter.LFunction χ) ρ).toNat : ℝ) * (1 / ((σ : ℂ) - ρ)).re := by
        rw [Finset.sum_pair hs_ne_conj, hre_conj]; nlinarith only [hord_s, hord_c, hre_each, hinv_nn]
      let C_num : ℝ := (1000 + 12 / 5) + 42 - 2 * (4 / 5) * (1000 * 15000 / 16000)
      have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
      have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [hreal, ht0_bd, hL0, hpair_sum, h_zero_lb]
      nlinarith only [hC_neg, hL_pos, hsum_le]
    · have ht_ge : δ / 2 ≤ |t| := not_lt.mp ht_tiny
      have h341 := dirichlet_three_four_one_logDeriv_nonneg χ hσ1 t
      have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (2 / 5) := by
        rw [hρ_eq]; exact mem_closedBall_strip (not_le.mp hs1) hs (by rw [show σ - 1 = δ by dsimp only [σ]; ring]; exact hδ_pos)
          (by
            rw [show σ - 1 = δ by dsimp only [σ]; ring]
            have : 1 / (15000 * L_N) < 1 / 15000 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith)
      have ht1 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 (by linarith) (by linarith [abs_nonneg t])
        (by rw [hinv_eq]) 16 (by norm_num) 42 (by norm_num) {s}
        (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
      rw [Finset.sum_singleton, show (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) from
        by rw [hρ_eq]; exact re_inv_sub_same_im] at ht1
      have ht1_bd : (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤ 42 * L_N - 1 / (σ - β) := by
        have hord : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
          exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos ((LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _))
            (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith))
            (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hz0
        have hpos1 : 0 < 1 / (σ - β) := div_pos one_pos hσ_mβ_pos
        nlinarith only [ht1, hord, hpos1]
      have htriv_2t := trivChar_neg_logDeriv_sub_zeta_norm_le (N := N) (s := (σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simp; linarith)
      have hlogN_le : Real.log (N : ℝ) ≤ L_N := Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
      have htriv_re_le : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤
          (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re + L_N := by
        have hre := Complex.re_le_norm (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N))
            ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) -
          (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))))
        rw [Complex.sub_re] at hre; linarith only [hre, htriv_2t, hlogN_le]
      rw [hχ2] at h341
      by_cases ht_half : 1 / 2 ≤ |t|
      · have hm16 : 40 * (501 / 500 : ℝ) * 1000 ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
        have hc42 : 5 * (((16 : ℕ) : ℝ) * (7 / 10 : ℝ) / (5 / 3 : ℝ) + 3 / 2) ≤ (42 : ℝ) := by norm_num
        have hzeta_2t := zeta_re_neg_logDeriv_R45 (B_arg := (N : ℝ)) (D_max := 1000) (L_lb := 5 / 3) (c_bc := 42)
          (y := 2 * t) (t := t) hσ1 (by linarith) (by rw [abs_mul, abs_two]; linarith only [ht_half])
          (by rw [abs_mul, abs_two]; linarith [abs_nonneg t])
          (by linarith) (by norm_num) (by norm_num) hL_gt (by rw [hinv_eq]) 16 hm16 hc42 ∅ (fun _ h => by simp at h)
        simp only [Finset.sum_empty, sub_zero] at hzeta_2t
        rw [show (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) by push_cast; ring] at hzeta_2t
        let C_num : ℝ := 3 * (1000 + 12 / 5) + 4 * (42 - 1000 * 15000 / 16000) + 43
        have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
        have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [h341, ht0_bd, ht1_bd, htriv_re_le, hzeta_2t, h_zero_lb]
        nlinarith only [hC_neg, hL_pos, hsum_le]
      · have ht_lt_half : |t| < 1 / 2 := not_le.mp ht_half
        have harg3 : (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
        have hne1 : (σ : ℂ) + 2 * Complex.I * (t : ℂ) ≠ 1 := fun h => by
          have hre := congrArg Complex.re h; simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re] at hre; linarith
        have hre_2t : 1 ≤ ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re := by
          simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re]; linarith
        have hsplit := neg_zeta_logDeriv_eq_zeta1 hne1 (riemannZeta_ne_zero_of_one_le_re hre_2t)
        have hpole_2t : (1 / (((σ : ℂ) + 2 * Complex.I * (t : ℂ)) - 1)).re ≤ 500 * L_N := by
          rw [show (σ : ℂ) + 2 * Complex.I * (t : ℂ) - 1 = (δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) by dsimp only [σ]; push_cast; ring,
            one_div, Complex.inv_re]
          have hre_num : ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re = δ := by simp
          have hns : Complex.normSq ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = δ ^ 2 + (2 * t) ^ 2 := by
            rw [Complex.normSq_apply]; simp; ring
          rw [hre_num, hns]
          have ht2_ge : (δ / 2) ^ 2 ≤ t ^ 2 := by nlinarith only [ht_ge, sq_abs t, abs_nonneg t, hδ_pos]
          calc δ / (δ ^ 2 + (2 * t) ^ 2) ≤ δ / (2 * δ ^ 2) := div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith only [ht2_ge])
            _ = (1 / 2 : ℝ) * (1 / δ) := by field_simp [hδ_pos.ne']
            _ = 500 * L_N := by dsimp only [δ]; field_simp [hL_pos.ne']; ring
        have hd_2t : δ ^ 2 ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ * (σ - 1) := by
          have hre_ge : δ ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ := by
            have h1 := Complex.abs_re_le_norm (((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1)
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at h1
            exact (le_abs_self _).trans (by simpa [show σ - 1 = δ by dsimp only [σ]; ring] using h1)
          rw [show σ - 1 = δ by dsimp only [σ]; ring, sq]; exact mul_le_mul_of_nonneg_right hre_ge hδ_pos.le
        have hB_2t : Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2)) ≤ (64 / 5 : ℝ) * L_N := by
          have harg_le : 104 * (1251 / 1250 : ℝ) / (δ ^ 2) ≤ 2 ^ 28 * L_N ^ 2 := by
            have hinv : 1 / δ ^ 2 = 1000 ^ 2 * L_N ^ 2 := by dsimp only [δ]; rw [div_pow, one_pow, one_div, inv_div]; ring
            calc 104 * (1251 / 1250 : ℝ) / (δ ^ 2)
                = 104 * (1251 / 1250 : ℝ) * (1 / δ ^ 2) := by ring
              _ = 104 * (1251 / 1250 : ℝ) * (1000 ^ 2 * L_N ^ 2) := by rw [hinv]
              _ = (104 * (1251 / 1250 : ℝ) * 1000 ^ 2) * L_N ^ 2 := by ring
              _ ≤ 2 ^ 28 * L_N ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L_N)
          calc Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2)) ≤ Real.log (2 ^ 28 * L_N ^ 2) := Real.log_le_log (by positivity) harg_le
            _ = 28 * Real.log 2 + 2 * Real.log L_N := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
            _ ≤ 28 * (7 / 10) + L_N := by linarith only [log_two_lt_seven_tenths, two_mul_log_le_self hL_pos]
            _ ≤ (64 / 5 : ℝ) * L_N := by nlinarith only [hL_gt]
        have hz1_2t := zeta1_re_neg_logDeriv_le_box hσ1 (by linarith) (by rw [abs_mul, abs_two]; linarith only [ht_lt_half])
          (sq_pos_of_pos hδ_pos) hd_2t hB_2t ∅ (fun _ h => by simp at h)
        simp only [Finset.sum_empty, sub_zero, ← harg3] at hz1_2t
        have hzeta_2t_le : (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤ (500 + 69 : ℝ) * L_N := by
          rw [hsplit, Complex.sub_re, sub_eq_add_neg, ← Complex.neg_re, ← neg_div]
          linarith only [hpole_2t, hz1_2t, hL_pos]
        let C_num : ℝ := 3 * (1000 + 12 / 5) + 4 * (42 - 1000 * 15000 / 16000) + (500 + 69 + 1)
        have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
        have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [h341, ht0_bd, ht1_bd, htriv_re_le, hzeta_2t_le, h_zero_lb]
        nlinarith only [hC_neg, hL_pos, hsum_le]

/-- **`Q2-OBS` General Trigonometric-Polynomial Logarithmic Strip (`P_K`, `a₀ < a₁`):** -/
theorem q2_obs_trigPoly_logarithmic_pinch
    {K : ℕ} (hK1 : 1 ≤ K) (a : ℕ → ℝ) (ha0 : 0 < a 0) (ha1 : a 0 < a 1)
    (C_0 C_bc D_step : ℝ) (_hC0 : 0 ≤ C_0) (hCbc : 0 ≤ C_bc) (hD : 0 < D_step)
    (A_sum : ℝ) (hA : ∑ k ∈ Finset.Icc 1 K, a k ≤ A_sum) (_hA_nn : 0 ≤ A_sum)
    (R_strip : ℝ) (hR : 0 < R_strip)
    (hC_neg : a 0 * (D_step + C_0) + A_sum * C_bc - a 1 * (D_step * R_strip / (D_step + R_strip)) < 0)
    (L_q : ℝ) (hL_pos : 0 < L_q) (v : ℕ → ℝ)
    (hv_pos : 0 ≤ a 0 * v 0 + ∑ k ∈ Finset.Icc 1 K, a k * v k)
    (hv0 : v 0 ≤ (D_step + C_0) * L_q)
    (hv1 : ∀ β : ℝ, 0 < 1 / (D_step * L_q) + (1 - β) → v 1 ≤ C_bc * L_q - 1 / (1 / (D_step * L_q) + (1 - β)))
    (hvk : ∀ k ∈ Finset.Icc 2 K, v k ≤ C_bc * L_q) (ha_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ a k) :
    ∀ β : ℝ, β < 1 → ¬ (1 - 1 / (R_strip * L_q) ≤ β) := by
  intro β hβ1 hlo
  have hσ_mβ_pos : 0 < 1 / (D_step * L_q) + (1 - β) := by positivity
  have h_zero_lb := inv_delta_add_one_sub_ge hD hR hL_pos hβ1 hlo
  have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor <;> intro hk
    · rcases eq_or_lt_of_le hk.1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨hgt, hk.2⟩
    · rcases hk with rfl | ⟨h1, h2⟩
      · exact ⟨le_rfl, hK1⟩
      · exact ⟨by linarith, h2⟩
  have h_split_sum : ∑ k ∈ Finset.Icc 1 K, a k * v k = a 1 * v 1 + ∑ k ∈ Finset.Icc 2 K, a k * v k := by
    rw [hIcc, Finset.sum_insert (by simp)]
  have h_sum_a : a 1 + ∑ k ∈ Finset.Icc 2 K, a k = ∑ k ∈ Finset.Icc 1 K, a k := by
    rw [hIcc, Finset.sum_insert (by simp)]
  have h_tail_le : ∑ k ∈ Finset.Icc 2 K, a k * v k ≤ (∑ k ∈ Finset.Icc 2 K, a k) * (C_bc * L_q) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hvk k hk) (ha_nn k (Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1], (Finset.mem_Icc.mp hk).2⟩))
  have h1_le : a 1 * v 1 ≤ a 1 * (C_bc * L_q) - a 1 * ((D_step * R_strip / (D_step + R_strip)) * L_q) := by
    have ha1_nn : 0 ≤ a 1 := by linarith
    have h1 := hv1 β hσ_mβ_pos
    nlinarith only [ha1_nn, h1, h_zero_lb]
  have htot : a 0 * v 0 + ∑ k ∈ Finset.Icc 1 K, a k * v k ≤
      (a 0 * (D_step + C_0) + A_sum * C_bc - a 1 * (D_step * R_strip / (D_step + R_strip))) * L_q := by
    have ha0_le : a 0 * v 0 ≤ a 0 * ((D_step + C_0) * L_q) := mul_le_mul_of_nonneg_left hv0 ha0.le
    have hA_le : (∑ k ∈ Finset.Icc 1 K, a k) * (C_bc * L_q) ≤ A_sum * (C_bc * L_q) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg hCbc hL_pos.le)
    have h_sum_a_mul : a 1 * (C_bc * L_q) + (∑ k ∈ Finset.Icc 2 K, a k) * (C_bc * L_q) =
        (∑ k ∈ Finset.Icc 1 K, a k) * (C_bc * L_q) := by rw [← add_mul, h_sum_a]
    rw [h_split_sum]; linarith only [ha0_le, h1_le, h_tail_le, h_sum_a_mul, hA_le]
  nlinarith only [hv_pos, htot, hC_neg, hL_pos]

/-- **Exact `#085` Cayley Tangential Pinch Law at `u = 1` (`Q2-OBS`):** -/
theorem q2_obs_cayley_u1_tangential_pinch {q c t : ℝ} (hq : 1 ≤ q) (hc : 0 < c) (ht : t ≠ 0)
    (hlog_gt : c * 2 < Real.log (q * (|t| + 2))) :
    let σ : ℝ := 1 - c / Real.log (q * (|t| + 2))
    let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    let u : ℂ := mobiusUnitDiskU s
    let u₁ : ℂ := mobiusUnitDiskU ((1 : ℂ) + Complex.I * (t : ℂ))
    dist u 1 = 1 / ‖s‖ ∧ dist u 1 ≤ 1 / |t| ∧ 1 - ‖u‖ ≤ 1 / t ^ 2 ∧
    (Complex.normSq u - u.re) / Complex.normSq (1 - u) = c / Real.log (q * (|t| + 2)) ∧
    ‖u₁ - u‖ ≤ c / (t ^ 2 * Real.log (q * (|t| + 2))) := by
  intro σ s u u₁
  have hlog_pos : 0 < Real.log (q * (|t| + 2)) :=
    Real.log_pos (by nlinarith [abs_nonneg t] : (1 : ℝ) < q * (|t| + 2))
  have hσ_lo : 1 / 2 < σ := by
    dsimp only [σ]
    have hlt : c / Real.log (q * (|t| + 2)) < 1 / 2 := by
      rw [div_lt_iff₀ hlog_pos]; linarith
    linarith
  have hσ_lt1 : σ < 1 := by dsimp only [σ]; linarith [div_pos hc hlog_pos]
  have hs_ne0 : s ≠ 0 := fun h => by have him := congrArg Complex.im h; simp [s] at him; exact ht him
  have hs1_ne0 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun h => by have him := congrArg Complex.im h; simp at him; exact ht him
  have hu_def : u = (s - 1) / s := by dsimp only [u]; unfold mobiusUnitDiskU; field_simp [hs_ne0]
  have hu_eq : 1 - u = 1 / s := by rw [hu_def]; field_simp [hs_ne0]; ring
  have hdist_eq : dist u 1 = 1 / ‖s‖ := by rw [dist_comm, dist_eq_norm, hu_eq, norm_div, norm_one]
  have ht_norm_s : |t| ≤ ‖s‖ := by simpa [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im] using Complex.abs_im_le_norm s
  have ht_norm_s1 : |t| ≤ ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := by simpa [Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * (t : ℂ))
  have hdist_le : dist u 1 ≤ 1 / |t| := by rw [hdist_eq]; exact div_le_div_of_nonneg_left zero_le_one (abs_pos.mpr ht) ht_norm_s
  have hnorm_u_lt1 : ‖u‖ < 1 := by
    rw [hu_def, norm_div]
    refine (div_lt_one (norm_pos_iff.mpr hs_ne0)).mpr ?_
    have hsq : Complex.normSq (s - 1) < Complex.normSq s := by
      simp only [Complex.normSq_apply, s, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im]; nlinarith
    rw [Complex.norm_def, Complex.norm_def]; exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hsq
  have h1m_norm_u : 1 - ‖u‖ ≤ 1 / t ^ 2 := by
    have h1mu2 : 1 - ‖u‖ ^ 2 = (2 * σ - 1) / (σ ^ 2 + t ^ 2) := by
      rw [hu_def, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hns_s : Complex.normSq s = σ ^ 2 + t ^ 2 := by simp [Complex.normSq_apply, s]; ring
      have hns_sm1 : Complex.normSq (s - 1) = (σ - 1) ^ 2 + t ^ 2 := by simp [Complex.normSq_apply, s]; ring
      have hpos_den : 0 < σ ^ 2 + t ^ 2 := by positivity
      rw [hns_s, hns_sm1]; field_simp [hpos_den.ne']; ring
    have h1mu_le : 1 - ‖u‖ ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hnorm_u_lt1]
    calc 1 - ‖u‖ ≤ (2 * σ - 1) / (σ ^ 2 + t ^ 2) := h1mu_le.trans_eq h1mu2
      _ ≤ 1 / (σ ^ 2 + t ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / t ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero ht) (by nlinarith [sq_nonneg σ])
  have hhu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hnorm_u_lt1; exact lt_irrefl 1 hnorm_u_lt1
  have hcresc : (Complex.normSq u - u.re) / Complex.normSq (1 - u) = c / Real.log (q * (|t| + 2)) := by
    have hcr := (mobius_crescent_exact hhu1).2.2.1
    rw [show (1 : ℂ) / (1 - u) = s by rw [hu_eq, one_div_one_div]] at hcr
    rw [← hcr, show s.re = σ by simp [s]]; dsimp only [σ]; ring
  have hdiff_u : ‖u₁ - u‖ ≤ c / (t ^ 2 * Real.log (q * (|t| + 2))) := by
    have hsub : u₁ - u = (((1 - σ : ℝ) : ℂ)) / (s * ((1 : ℂ) + Complex.I * (t : ℂ))) := by
      dsimp only [u₁, u]; unfold mobiusUnitDiskU
      field_simp [hs_ne0, hs1_ne0]
      dsimp only [s]; push_cast; ring
    rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), show 1 - σ = c / Real.log (q * (|t| + 2)) by dsimp only [σ]; ring]
    have hden_ge : t ^ 2 ≤ ‖s‖ * ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := by
      calc t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
        _ ≤ ‖s‖ * ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := mul_le_mul ht_norm_s ht_norm_s1 (abs_nonneg t) (norm_nonneg _)
    calc (c / Real.log (q * (|t| + 2))) / (‖s‖ * ‖(1 : ℂ) + Complex.I * (t : ℂ)‖)
        ≤ (c / Real.log (q * (|t| + 2))) / t ^ 2 := div_le_div_of_nonneg_left (div_pos hc hlog_pos).le (sq_pos_of_ne_zero ht) hden_ge
      _ = c / (t ^ 2 * Real.log (q * (|t| + 2))) := by ring
  exact ⟨hdist_eq, hdist_le, h1m_norm_u, hcresc, hdiff_u⟩

end

#print axioms riemannZeta_stechkin_k4_zero_free_1820
#print axioms xiUnitDiskH_hemisphere_crescent_zero_free_tight_1820
#print axioms dirichletL_nonreal_stechkin_k4_zero_free
#print axioms dirichletL_real_stechkin_zero_free_off_real_15000
#print axioms q2_obs_trigPoly_logarithmic_pinch
#print axioms q2_obs_cayley_u1_tangential_pinch

end ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine
