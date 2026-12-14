module

public import RiemannHypothesis.Research.DirichletEulerTailGRHBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SGCounter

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
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge

@[expose] public section

/-- Off-real zero-free strip for nonprincipal real characters. The conjugate-zero
pair controls heights below four fifths of the auxiliary shift. Above that
threshold the pole at doubled height contributes at most 25/89 of its maximum.
The logarithmic derivative estimates come from GRH60b. -/
theorem dirichletL_real_stechkin_zero_free_off_real_7500 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) {s : ℂ} (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (7500 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re) :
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
    have h_gain : (1000 : ℝ) * 7500 / 8500 = 1000 * 7500 / (1000 + 7500) := by norm_num
    have h_zero_lb : (1000 * 7500 / 8500 : ℝ) * L_N ≤ 1 / (σ - β) := by
      rw [h_gain, show σ - β = 1 / (1000 * L_N) + (1 - β) by dsimp only [σ, δ]; ring]
      exact inv_delta_add_one_sub_ge (D := 1000) (R_s := 7500) (L := L_N) (β := β) (by norm_num) (by norm_num) hL_pos
        (not_le.mp hs1) hs
    have h1mβ_lt : 1 - β < 1 / 10000 := (by linarith [hs] : 1 - β ≤ 1 / (7500 * L_N)).trans_lt
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    by_cases ht_tiny : |t| < (4 / 5) * δ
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
      have hre_each : (25 / 41 : ℝ) * (1 / (σ - β)) ≤ (1 / ((σ : ℂ) - s)).re := by
        rw [show (25 / 41 : ℝ) * (1 / (σ - β)) = (25 / 41 : ℝ) / (σ - β) by ring, one_div, Complex.inv_re, Complex.sub_re, hρ_eq]
        simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hns : Complex.normSq ((σ : ℂ) - ((β : ℂ) + Complex.I * (t : ℂ))) = (σ - β) ^ 2 + t ^ 2 := by
          rw [Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
        rw [hns]
        have ht2_le : t ^ 2 ≤ ((4 / 5) * δ) ^ 2 := by nlinarith only [ht_tiny, sq_abs t, abs_nonneg t]
        have hδ_le_m : δ ≤ σ - β := by dsimp only [σ]; linarith only [not_le.mp hs1]
        have hns_le : (σ - β) ^ 2 + t ^ 2 ≤ (41 / 25 : ℝ) * (σ - β) ^ 2 := by nlinarith only [ht2_le, hδ_le_m, hδ_pos]
        rw [div_le_div_iff₀ hσ_mβ_pos (by positivity)]; nlinarith only [hns_le, hσ_mβ_pos]
      have hre_conj : (1 / ((σ : ℂ) - starRingEnd ℂ s)).re = (1 / ((σ : ℂ) - s)).re := by
        rw [show (σ : ℂ) - starRingEnd ℂ s = starRingEnd ℂ ((σ : ℂ) - s) by simp only [map_sub, Complex.conj_ofReal],
          one_div, one_div, ← map_inv₀, Complex.conj_re]
      have hinv_nn : 0 ≤ (1 / ((σ : ℂ) - s)).re := by linarith only [hre_each, show (0 : ℝ) < (25 / 41 : ℝ) * (1 / (σ - β)) by positivity]
      have hpair_sum : 2 * ((25 / 41 : ℝ) * (1 / (σ - β))) ≤
          ∑ ρ ∈ ({s, starRingEnd ℂ s} : Finset ℂ), ((analyticOrderAt (DirichletCharacter.LFunction χ) ρ).toNat : ℝ) * (1 / ((σ : ℂ) - ρ)).re := by
        rw [Finset.sum_pair hs_ne_conj, hre_conj]; nlinarith only [hord_s, hord_c, hre_each, hinv_nn]
      let C_num : ℝ := (1000 + 12 / 5) + 42 - 2 * (25 / 41) * (1000 * 7500 / 8500)
      have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
      have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [hreal, ht0_bd, hL0, hpair_sum, h_zero_lb]
      nlinarith only [hC_neg, hL_pos, hsum_le]
    · have ht_ge : (4 / 5) * δ ≤ |t| := not_lt.mp ht_tiny
      have h341 := dirichlet_three_four_one_logDeriv_nonneg χ hσ1 t
      have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (2 / 5) := by
        rw [hρ_eq]; exact mem_closedBall_strip (not_le.mp hs1) hs (by rw [show σ - 1 = δ by dsimp only [σ]; ring]; exact hδ_pos)
          (by
            rw [show σ - 1 = δ by dsimp only [σ]; ring]
            have : 1 / (7500 * L_N) < 1 / 7500 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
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
        let C_num : ℝ := 3 * (1000 + 12 / 5) + 4 * (42 - 1000 * 7500 / 8500) + 43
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
        have hpole_2t : (1 / (((σ : ℂ) + 2 * Complex.I * (t : ℂ)) - 1)).re ≤ (25000 / 89) * L_N := by
          rw [show (σ : ℂ) + 2 * Complex.I * (t : ℂ) - 1 = (δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) by dsimp only [σ]; push_cast; ring,
            one_div, Complex.inv_re]
          have hre_num : ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re = δ := by simp
          have hns : Complex.normSq ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = δ ^ 2 + (2 * t) ^ 2 := by
            rw [Complex.normSq_apply]; simp; ring
          rw [hre_num, hns]
          have ht2_ge : ((4 / 5) * δ) ^ 2 ≤ t ^ 2 := by nlinarith only [ht_ge, sq_abs t, abs_nonneg t, hδ_pos]
          calc δ / (δ ^ 2 + (2 * t) ^ 2) ≤ δ / ((89 / 25) * δ ^ 2) := div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith only [ht2_ge])
            _ = (25 / 89 : ℝ) * (1 / δ) := by field_simp [hδ_pos.ne']
            _ = (25000 / 89) * L_N := by dsimp only [δ]; field_simp [hL_pos.ne']; ring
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
            riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤ (25000 / 89 + 69 : ℝ) * L_N := by
          rw [hsplit, Complex.sub_re, sub_eq_add_neg, ← Complex.neg_re, ← neg_div]
          linarith only [hpole_2t, hz1_2t, hL_pos]
        let C_num : ℝ := 3 * (1000 + 12 / 5) + 4 * (42 - 1000 * 7500 / 8500) + (25000 / 89 + 69 + 1)
        have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
        have hsum_le : 0 ≤ C_num * L_N := by dsimp only [C_num]; linarith only [h341, ht0_bd, ht1_bd, htriv_re_le, hzeta_2t_le, h_zero_lb]
        nlinarith only [hC_neg, hL_pos, hsum_le]

/-- Removing any finite Euler prefix preserves the widened off-real strip. -/
theorem dirichletEulerTail_ne_zero_real_stechkin_off_real_7500 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) (B : ℕ)
    {s : ℂ} (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (7500 * Real.log ((q : ℝ) * (|s.im| + 3))) ≤ s.re) :
    dirichletEulerTail χ B s ≠ 0 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 1 < Real.log ((q : ℝ) * (|s.im| + 3)) :=
    lt_of_lt_of_le one_lt_log_three
      (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im]))
  have hdiv : 1 / (7500 * Real.log ((q : ℝ) * (|s.im| + 3))) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  rw [ne_eq, dirichletEulerTail_eq_zero_iff_of_re_pos χ B (by linarith)]
  exact dirichletL_real_stechkin_zero_free_off_real_7500 hχ2 hχ ht_ne hs

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SGCounter
