module

public import RiemannHypothesis.Research.ZetaZeroFreeStrip
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

@[expose] public section

/-!
# Unconditional de la Vallée Poussin Zero-Free Strips & Siegel Exclusivity for Dirichlet L-Functions

Proves all-conductor (`∀ N ≥ 2`), all-height zero-free regions and Siegel-zero simplicity/uniqueness
for `DirichletCharacter.LFunction χ`:
1. `LFunction_conj_of_sq_eq_one`: Schwarz reflection `L(conj s, χ) = conj L(s, χ)` when `χ^2 = 1`.
2. `dirichletL_nonreal_deLaValleePoussin_zero_free`: `σ ≥ 1 - 1 / (3614 * log(N*(|t|+3)))` (`χ^2 ≠ 1`, all `t`).
3. `dirichletL_real_deLaValleePoussin_zero_free_off_real`: `σ ≥ 1 - 1 / (18732 * log(N*(|t|+3)))` (`χ^2 = 1, χ ≠ 1, t ≠ 0`).
4. `dirichletL_real_siegel_zero_at_most_one_simple`: any real zero in `[1 - 1/(18732*log(3*N)), 1)` is simple and unique.
-/

-- ============================================================================
-- SECTION 1: CHARACTER CONDUCTOR, ENTIRETY, SCHWARZ REFLECTION & GROWTH BOUND
-- ============================================================================

theorem two_le_of_char_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : 2 ≤ N := by
  have hpos := NeZero.pos N
  by_contra hlt
  have hN1 : N = 1 := by linarith
  subst hN1
  apply hχ
  ext a
  rw [Subsingleton.elim a (1 : (ZMod 1)ˣ), Units.val_one, map_one, map_one]

theorem LFunction_analyticOnNhd_univ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
  DifferentiableOn.analyticOnNhd
    (fun s _ => (DirichletCharacter.differentiable_LFunction hχ s).differentiableWithinAt)
    isOpen_univ

private lemma real_char_apply_conj {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ2 : χ ^ 2 = 1) (a : ZMod N) : starRingEnd ℂ (χ a) = χ a := by
  by_cases ha : IsUnit a
  · have hsq : (χ a) ^ 2 = 1 := by
      have h1 : (χ ^ 2) a = χ a ^ 2 := by rw [pow_two, MulChar.mul_apply, ← pow_two]
      rw [hχ2, MulChar.one_apply ha] at h1
      exact h1.symm
    have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h1
    · rw [sub_eq_zero.mp h1, map_one]
    · have hm : χ a = -1 := by linear_combination h1
      rw [hm, map_neg, map_one]
  · rw [χ.map_nonunit ha, map_zero]

private lemma natCast_cpow_conj {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ s) = (n : ℂ) ^ (starRingEnd ℂ s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_conj,
    map_mul, show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) from by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hn_pos.le],
    Complex.conj_ofReal]

theorem LFunction_conj_of_sq_eq_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.LFunction χ (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  let F₂ : ℂ → ℂ := fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))
  have hF₂_diff : Differentiable ℂ F₂ := fun z => by
    have hf := (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).hasDerivAt
    have hcomp := hf.isLittleO.comp_tendsto (Complex.continuous_conj.continuousAt (x := z)).tendsto
    have hlo₂ : (fun x' : ℂ => F₂ x' - F₂ z -
        (x' - z) • starRingEnd ℂ (deriv (DirichletCharacter.LFunction χ) (starRingEnd ℂ z))) =o[𝓝 z]
        (fun x' : ℂ => x' - z) := by
      rw [Asymptotics.isLittleO_iff] at hcomp ⊢
      intro c hc
      filter_upwards [hcomp hc] with x' hx'
      have heq : F₂ x' - F₂ z -
          (x' - z) • starRingEnd ℂ (deriv (DirichletCharacter.LFunction χ) (starRingEnd ℂ z)) =
          starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ x') -
            DirichletCharacter.LFunction χ (starRingEnd ℂ z) -
            (starRingEnd ℂ x' - starRingEnd ℂ z) •
              deriv (DirichletCharacter.LFunction χ) (starRingEnd ℂ z)) := by
        dsimp only [F₂]
        simp only [map_sub, smul_eq_mul, map_mul, starRingEnd_self_apply]
      rw [heq, Complex.norm_conj]
      have hnorm : ‖starRingEnd ℂ x' - starRingEnd ℂ z‖ = ‖x' - z‖ := by
        rw [← map_sub, Complex.norm_conj]
      rwa [← hnorm]
    exact (hasDerivAt_iff_isLittleO.mpr hlo₂).differentiableAt
  have h_eq_gt1 : Set.EqOn (DirichletCharacter.LFunction χ) F₂ {z : ℂ | 1 < z.re} := fun z hz => by
    have hz_conj : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp only [F₂]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      DirichletCharacter.LFunction_eq_LSeries χ hz_conj]
    unfold LSeries
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
        real_char_apply_conj hχ2 (n : ZMod N), natCast_cpow_conj hn (starRingEnd ℂ z),
        starRingEnd_self_apply]
  have h_open : IsOpen ({z : ℂ | 1 < z.re} : Set ℂ) := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] F₂ :=
    Filter.eventuallyEq_of_mem (h_open.mem_nhds (by norm_num)) h_eq_gt1
  have h1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := LFunction_analyticOnNhd_univ hχ
  have h2 : AnalyticOnNhd ℂ F₂ Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ => (hF₂_diff z).differentiableWithinAt) isOpen_univ
  have h_eval := (h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ (starRingEnd ℂ s))).symm
  dsimp only [F₂] at h_eval
  rw [starRingEnd_self_apply] at h_eval
  exact h_eval.symm

private lemma dirichletL_re_neg_logDeriv_le_of_inv_delta_le {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {σ y t : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / 900) (hy_le : |y| ≤ 2 * |t|)
    (hinv_le : 1 / (σ - 1) ≤ 1250 * Real.log ((N : ℝ) * (|t| + 3))) (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (y : ℂ)) (3 / 8) ∧
      DirichletCharacter.LFunction ψ ρ = 0) :
    (-deriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (y : ℂ)) /
        DirichletCharacter.LFunction ψ ((σ : ℂ) + Complex.I * (y : ℂ))).re ≤
      (208 / 5 : ℝ) * Real.log ((N : ℝ) * (|t| + 3)) -
        ∑ ρ ∈ Z_keep, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
          (1 / (((σ : ℂ) + Complex.I * (y : ℂ)) - ρ)).re := by
  set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_arg_ge6 : (6 : ℝ) ≤ (N : ℝ) * (|t| + 3) := by nlinarith [abs_nonneg t]
  have hL_gt : (5 / 3 : ℝ) < L_N :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) hN_arg_ge6)
  have hL_pos : 0 < L_N := by linarith
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  let M : ℝ := 8 * (N : ℝ) * (|t| + 3)
  have hR : (0 : ℝ) < 3 / 4 := by norm_num
  have hRR₁ : (3 / 4 : ℝ) < 1 := by norm_num
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; exact hσ1
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (Metric.ball s₀ 1) :=
    (LFunction_analyticOnNhd_univ hψ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction ψ s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hs₀_gt1.le
  have hM : ∀ z ∈ Metric.closedBall s₀ (3 / 4), ‖DirichletCharacter.LFunction ψ z‖ ≤ M := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ (3 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - s₀‖ := by
      simpa [s₀, hs₀_re, Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    have hz_re : (1 / 4 : ℝ) < z.re := by
      have h1 := (abs_le.mp (hzre_diff.trans hcb)).1
      linarith
    have hs₀_norm : ‖s₀‖ ≤ σ + |y| := by
      calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = σ + |y| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_norm : ‖z‖ ≤ 2 * (|t| + 3) := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ 3 / 4 + (σ + |y|) := by gcongr
        _ ≤ 3 / 4 + (1 + 1 / 900 + 2 * |t|) := by linarith
        _ ≤ 2 * (|t| + 3) := by linarith [abs_nonneg t]
    have hL_le := LFunction_norm_le_of_re_pos hψ (by linarith : 0 < z.re)
    have hmul_le : (N : ℝ) * ‖z‖ ≤ (N : ℝ) * (2 * (|t| + 3)) := by gcongr
    have hdiv_le : (N : ℝ) * ‖z‖ / z.re ≤ (N : ℝ) * (2 * (|t| + 3)) / (1 / 4) :=
      div_le_div₀ (by positivity) hmul_le (by norm_num) hz_re.le
    calc ‖DirichletCharacter.LFunction ψ z‖ ≤ (N : ℝ) * ‖z‖ / z.re := hL_le
      _ ≤ (N : ℝ) * (2 * (|t| + 3)) / (1 / 4) := hdiv_le
      _ = M := by dsimp only [M]; ring
  have h_half : ∀ z ∈ Metric.closedBall s₀ ((3 / 4 : ℝ) / 2),
      DirichletCharacter.LFunction ψ z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt
    have hge1 : 1 ≤ z.re := by linarith [not_le.mp hgt]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hge1 hz0
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hRR₁ hf hf0 hM
    h_half Z_keep (fun ρ hρ => by
      have hρ' := hZ ρ hρ
      have hrad : (3 / 4 : ℝ) / 2 = 3 / 8 := by norm_num
      exact ⟨by rw [hrad]; exact hρ'.1, hρ'.2⟩)
  have h_low : (σ - 1) / (901 / 900 : ℝ) ≤ ‖DirichletCharacter.LFunction ψ s₀‖ := by
    have hge := LFunction_norm_ge_of_one_lt_re ψ hs₀_gt1
    rw [hs₀_re] at hge
    have hle1 : (σ - 1) / (901 / 900 : ℝ) ≤ (σ - 1) / σ :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    exact hle1.trans hge
  have hσm1 : 0 < σ - 1 := by linarith
  have hratio_le : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤
      2 ^ 15 * ((N : ℝ) * (|t| + 3) * L_N) := by
    have h1 : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤
        2 * M / ((σ - 1) / (901 / 900)) :=
      div_le_div_of_nonneg_left (by dsimp only [M]; positivity) (by positivity) h_low
    have h2 : 2 * M / ((σ - 1) / (901 / 900)) =
        2 * (8 * (N : ℝ) * (|t| + 3)) * (901 / 900) * (1 / (σ - 1)) := by
      dsimp only [M]; field_simp [hσm1.ne']
    rw [h2] at h1
    calc 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖
        ≤ 2 * (8 * (N : ℝ) * (|t| + 3)) * (901 / 900) * (1 / (σ - 1)) := h1
      _ ≤ 2 * (8 * (N : ℝ) * (|t| + 3)) * (901 / 900) * (1250 * L_N) := by gcongr
      _ ≤ 2 ^ 15 * ((N : ℝ) * (|t| + 3) * L_N) := by
            have hnn : 0 ≤ (N : ℝ) * (|t| + 3) * L_N := by positivity
            nlinarith
  have hlog_le : Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤ (39 / 5 : ℝ) * L_N := by
    have h2M_pos : 0 < 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ :=
      div_pos (by dsimp only [M]; positivity) (norm_pos_iff.mpr hf0)
    have harg_pos : 0 < (N : ℝ) * (|t| + 3) := by positivity
    calc Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖)
        ≤ Real.log (2 ^ 15 * ((N : ℝ) * (|t| + 3) * L_N)) := Real.log_le_log h2M_pos hratio_le
      _ = 15 * Real.log 2 + L_N + Real.log L_N := by
            rw [Real.log_mul (by norm_num) (by positivity),
              Real.log_mul harg_pos.ne' hL_pos.ne', Real.log_pow]
            dsimp only [L_N]; ring
      _ ≤ 15 * (7 / 10) + L_N + L_N / 2 := by
            linarith [log_two_lt_seven_tenths, two_mul_log_le_self hL_pos]
      _ ≤ (39 / 5 : ℝ) * L_N := by linarith
  have h4R : (4 / (3 / 4 : ℝ)) * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤
      (208 / 5 : ℝ) * L_N := by
    linarith only [hlog_le]
  linarith only [hbc, h4R]

-- ============================================================================
-- SECTION 2: UNCONDITIONAL ZERO-FREE STRIP FOR NON-REAL χ (`χ ^ 2 ≠ 1`)
-- ============================================================================

theorem dirichletL_nonreal_deLaValleePoussin_zero_free {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 ≠ 1) {s : ℂ}
    (hs : 1 - 1 / (3614 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hχ : χ ≠ 1 := fun h => hχ2 (by rw [h, one_pow])
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
  · intro hz0
    set β : ℝ := s.re
    set t : ℝ := s.im
    have hβ_lt1 : β < 1 := not_le.mp hs1
    set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_arg_ge6 : (6 : ℝ) ≤ (N : ℝ) * (|t| + 3) := by nlinarith [abs_nonneg t]
    have hL_gt : (5 / 3 : ℝ) < L_N :=
      lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) hN_arg_ge6)
    have hL_pos : 0 < L_N := by linarith
    set δ : ℝ := 1 / (550 * L_N)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 900 := by
      dsimp only [δ]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    set σ : ℝ := 1 + δ
    have hσ1 : 1 < σ := by linarith
    have hσ_le : σ ≤ 1 + 1 / 900 := by linarith
    have hσ_le30 : σ ≤ 1 + 1 / 30 := by linarith
    have h341 := dirichlet_three_four_one_logDeriv_nonneg χ hσ1 t
    have htriv := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
    have hterm1 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 hσ_le30
    have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
    have hinv_eq : 1 / (σ - 1) = 550 * L_N := by
      rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
    have hterm1_bound : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤
        (550 + 3) * L_N := by
      have h4_le : (4 : ℝ) ≤ 3 * L_N := by linarith
      linarith only [htriv, hterm1, hinv_eq, h4_le]
    have hinv_le : 1 / (σ - 1) ≤ 1250 * L_N := by rw [hinv_eq]; linarith
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (3 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρ_eq,
        show ((β : ℂ) + Complex.I * (t : ℂ)) - ((σ : ℂ) + Complex.I * (t : ℂ)) =
          ((β - σ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      have h1mβ : 1 - β ≤ 1 / (3614 * L_N) := by linarith [hs]
      have hc_le : 1 / (3614 * L_N) < 1 / 6000 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hterm2 := dirichletL_re_neg_logDeriv_le_of_inv_delta_le (y := t) hN2 hχ hσ1 hσ_le
      (by linarith [abs_nonneg t]) hinv_le {s} (fun ρ hρ => by
        rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
    have hterm3 := dirichletL_re_neg_logDeriv_le_of_inv_delta_le (y := 2 * t) hN2 hχ2 hσ1 hσ_le
      (by rw [abs_mul, abs_two]) hinv_le ∅ (fun _ h => by simp at h)
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
      have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
          (Metric.ball ((σ : ℂ) + Complex.I * (t : ℂ)) 1) :=
        (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
      have hf0 : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
      have hs_ball : s ∈ Metric.ball ((σ : ℂ) + Complex.I * (t : ℂ)) 1 :=
        Metric.closedBall_subset_ball (by norm_num) hρ_cb
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0 hs_ball hz0
    have hre_s : (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) := by
      rw [hρ_eq]; exact re_inv_sub_same_im
    rw [Finset.sum_singleton, hre_s] at hterm2
    simp only [Finset.sum_empty, sub_zero] at hterm3
    have harg3 : ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) := by
      push_cast; ring
    rw [harg3] at hterm3
    have hσ_mβ_pos : 0 < σ - β := by linarith
    have hterm2_le : (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (208 / 5 : ℝ) * L_N - 1 / (σ - β) := by
      have hpos1 : 0 < 1 / (σ - β) := div_pos one_pos hσ_mβ_pos
      nlinarith
    have hσ_mβ_le : σ - β ≤ (4164 / (550 * 3614)) / L_N := by
      have h1mβ : 1 - β ≤ 1 / (3614 * L_N) := by linarith [hs]
      calc σ - β = δ + (1 - β) := by dsimp only [σ]; ring
        _ ≤ 1 / (550 * L_N) + 1 / (3614 * L_N) := by gcongr
        _ = (4164 / (550 * 3614)) / L_N := by field_simp [hL_pos.ne']; ring
    have h_zero_lb : (550 * 3614 / 4164 : ℝ) * L_N ≤ 1 / (σ - β) := by
      rw [le_div_iff₀ hσ_mβ_pos]
      calc (550 * 3614 / 4164 : ℝ) * L_N * (σ - β)
          ≤ (550 * 3614 / 4164 : ℝ) * L_N * ((4164 / (550 * 3614)) / L_N) := by gcongr
        _ = 1 := by field_simp [hL_pos.ne']
    linarith only [h341, hterm1_bound, hterm2_le, hterm3, h_zero_lb, hL_pos]

-- ============================================================================
-- SECTION 3: REAL QUADRATIC χ (`χ ^ 2 = 1`) — OFF-REAL STRIP & SIEGEL EXCLUSIVITY
-- ============================================================================

theorem dirichletL_real_deLaValleePoussin_zero_free_off_real {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) {s : ℂ}
    (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (18732 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
  · intro hz0
    set β : ℝ := s.re
    set t : ℝ := s.im
    have hβ_lt1 : β < 1 := not_le.mp hs1
    have ht_ne_v : t ≠ 0 := ht_ne
    set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_arg_ge6 : (6 : ℝ) ≤ (N : ℝ) * (|t| + 3) := by nlinarith [abs_nonneg t]
    have hL_gt : (5 / 3 : ℝ) < L_N :=
      lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) hN_arg_ge6)
    have hL_pos : 0 < L_N := by linarith
    set δ : ℝ := 1 / (1250 * L_N)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 2000 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    set σ : ℝ := 1 + δ
    have hσ1 : 1 < σ := by linarith
    have hσ_le900 : σ ≤ 1 + 1 / 900 := by linarith
    have hσ_le720 : σ ≤ 1 + 1 / 720 := by linarith
    have hσ_le30 : σ ≤ 1 + 1 / 30 := by linarith
    have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
    have hinv_eq : 1 / (σ - 1) = 1250 * L_N := by
      rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
    have hinv_le : 1 / (σ - 1) ≤ 1250 * L_N := by rw [hinv_eq]
    have htriv1 := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
    have hzeta1 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 hσ_le30
    have hterm1_bound : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤
        (1250 + 3) * L_N := by
      have h4_le : (4 : ℝ) ≤ 3 * L_N := by linarith
      linarith only [htriv1, hzeta1, hinv_eq, h4_le]
    have hσ_mβ_pos : 0 < σ - β := by linarith
    have hσ_mβ_le : σ - β ≤ (19982 / (1250 * 18732)) / L_N := by
      have h1mβ : 1 - β ≤ 1 / (18732 * L_N) := by linarith [hs]
      calc σ - β = δ + (1 - β) := by dsimp only [σ]; ring
        _ ≤ 1 / (1250 * L_N) + 1 / (18732 * L_N) := by gcongr
        _ = (19982 / (1250 * 18732)) / L_N := by field_simp [hL_pos.ne']; ring
    have h_zero_lb : (1250 * 18732 / 19982 : ℝ) * L_N ≤ 1 / (σ - β) := by
      rw [le_div_iff₀ hσ_mβ_pos]
      calc (1250 * 18732 / 19982 : ℝ) * L_N * (σ - β)
          ≤ (1250 * 18732 / 19982 : ℝ) * L_N * ((19982 / (1250 * 18732)) / L_N) := by gcongr
        _ = 1 := by field_simp [hL_pos.ne']
    have h1mβ_lt : 1 - β < 1 / 30000 := by
      have h1mβ : 1 - β ≤ 1 / (18732 * L_N) := by linarith [hs]
      refine h1mβ.trans_lt ?_; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    by_cases ht_tiny : |t| < δ / 2
    · have hreal := dirichlet_real_one_add_logDeriv_nonneg hχ2 hσ1
      have hs_conj : DirichletCharacter.LFunction χ (starRingEnd ℂ s) = 0 := by
        rw [LFunction_conj_of_sq_eq_one hχ hχ2 s, hz0, map_zero]
      have hs_ne_conj : s ≠ starRingEnd ℂ s := fun h => by
        have him := congrArg Complex.im h
        simp only [Complex.conj_im] at him
        change t = -t at him
        exact ht_ne_v (by linarith)
      have hs_cb : s ∈ Metric.closedBall (σ : ℂ) (3 / 8) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hρ_eq,
          show (β : ℂ) + Complex.I * (t : ℂ) - (σ : ℂ) =
            ((β - σ : ℝ) : ℂ) + Complex.I * (t : ℂ) by push_cast; ring]
        calc ‖((β - σ : ℝ) : ℂ) + Complex.I * (t : ℂ)‖
            ≤ ‖((β - σ : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
          _ = (σ - β) + |t| := by
              rw [Complex.norm_real, Real.norm_of_nonpos (by linarith), norm_mul, Complex.norm_I,
                one_mul, Complex.norm_real, Real.norm_eq_abs]; ring
          _ ≤ (1 / 2000 + 1 / 30000) + 1 / 4000 := by linarith
          _ ≤ 3 / 8 := by norm_num
      have hconj_cb : starRingEnd ℂ s ∈ Metric.closedBall (σ : ℂ) (3 / 8) := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show starRingEnd ℂ s - (σ : ℂ) = starRingEnd ℂ (s - (σ : ℂ)) by
            simp only [map_sub, Complex.conj_ofReal],
          Complex.norm_conj]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hs_cb
      have hL0 := dirichletL_re_neg_logDeriv_le_of_inv_delta_le hN2 hχ hσ1 hσ_le900
        (y := 0) (t := t) (by simp [abs_nonneg]) hinv_le {s, starRingEnd ℂ s} (fun ρ hρ => by
          rcases Finset.mem_insert.mp hρ with rfl | h2
          · simpa using ⟨hs_cb, hz0⟩
          · rw [Finset.mem_singleton] at h2; subst h2; simpa using ⟨hconj_cb, hs_conj⟩)
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at hL0
      have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball (σ : ℂ) 1) :=
        (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
      have hf0 : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
      have hord_s : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
        exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
          (Metric.closedBall_subset_ball (by norm_num) hs_cb) hz0
      have hord_c : (1 : ℝ) ≤
          (analyticOrderAt (DirichletCharacter.LFunction χ) (starRingEnd ℂ s)).toNat := by
        exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
          (Metric.closedBall_subset_ball (by norm_num) hconj_cb) hs_conj
      have hre_each : (4 / 5 : ℝ) * (1 / (σ - β)) ≤ (1 / ((σ : ℂ) - s)).re := by
        rw [show (4 / 5 : ℝ) * (1 / (σ - β)) = (4 / 5 : ℝ) / (σ - β) by ring,
          one_div, Complex.inv_re, Complex.sub_re, hρ_eq]
        simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hns : Complex.normSq ((σ : ℂ) - ((β : ℂ) + Complex.I * (t : ℂ))) =
            (σ - β) ^ 2 + t ^ 2 := by
          rw [Complex.normSq_apply]
          simp [Complex.sub_re, Complex.sub_im]; ring
        rw [hns]
        have ht2_le : t ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith only [ht_tiny, sq_abs t, abs_nonneg t]
        have hδ_le_m : δ ≤ σ - β := by dsimp only [σ]; linarith only [hβ_lt1]
        have hns_le : (σ - β) ^ 2 + t ^ 2 ≤ (5 / 4 : ℝ) * (σ - β) ^ 2 := by
          nlinarith only [ht2_le, hδ_le_m, hδ_pos]
        have hns_pos : 0 < (σ - β) ^ 2 + t ^ 2 := by positivity
        rw [div_le_div_iff₀ hσ_mβ_pos hns_pos]
        nlinarith only [hns_le, hσ_mβ_pos]
      have hre_conj : (1 / ((σ : ℂ) - starRingEnd ℂ s)).re = (1 / ((σ : ℂ) - s)).re := by
        have h1 : (σ : ℂ) - starRingEnd ℂ s = starRingEnd ℂ ((σ : ℂ) - s) := by
          simp only [map_sub, Complex.conj_ofReal]
        rw [h1, one_div, one_div, ← map_inv₀, Complex.conj_re]
      have hinv_nn : 0 ≤ (1 / ((σ : ℂ) - s)).re := by
        have hpos : 0 < (4 / 5 : ℝ) * (1 / (σ - β)) := by positivity
        linarith only [hre_each, hpos]
      have hpair_sum : 2 * ((4 / 5 : ℝ) * (1 / (σ - β))) ≤
          ∑ ρ ∈ ({s, starRingEnd ℂ s} : Finset ℂ),
            ((analyticOrderAt (DirichletCharacter.LFunction χ) ρ).toNat : ℝ) *
              (1 / ((σ : ℂ) - ρ)).re := by
        rw [Finset.sum_pair hs_ne_conj, hre_conj]
        nlinarith only [hord_s, hord_c, hre_each, hinv_nn]
      linarith only [hreal, hterm1_bound, hL0, hpair_sum, h_zero_lb, hL_pos]
    · have ht_ge : δ / 2 ≤ |t| := not_lt.mp ht_tiny
      have h341 := dirichlet_three_four_one_logDeriv_nonneg χ hσ1 t
      have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (3 / 8) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hρ_eq,
          show ((β : ℂ) + Complex.I * (t : ℂ)) - ((σ : ℂ) + Complex.I * (t : ℂ)) =
            ((β - σ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonpos (by linarith)]
        linarith
      have hterm2 := dirichletL_re_neg_logDeriv_le_of_inv_delta_le (y := t) hN2 hχ hσ1 hσ_le900
        (by linarith [abs_nonneg t]) hinv_le {s} (fun ρ hρ => by
          rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
      have hord1 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
        have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
            (Metric.ball ((σ : ℂ) + Complex.I * (t : ℂ)) 1) :=
          (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
        have hf0 : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
        exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
          (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hz0
      have hre_s : (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) := by
        rw [hρ_eq]; exact re_inv_sub_same_im
      rw [Finset.sum_singleton, hre_s] at hterm2
      have hterm2_le : (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
          (208 / 5 : ℝ) * L_N - 1 / (σ - β) := by
        have hpos1 : 0 < 1 / (σ - β) := div_pos one_pos hσ_mβ_pos
        nlinarith only [hterm2, hord1, hpos1]
      have htriv_2t := trivChar_neg_logDeriv_sub_zeta_norm_le (N := N)
        (s := (σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simp; linarith)
      have hlogN_le : Real.log (N : ℝ) ≤ L_N :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
      have htriv_re_le : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N))
            ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
              ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤
          (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re + L_N := by
        have hre := Complex.re_le_norm
          ((-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N))
              ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
                ((σ : ℂ) + 2 * Complex.I * (t : ℂ))) -
            (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
              riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))))
        rw [Complex.sub_re] at hre
        linarith only [hre, htriv_2t, hlogN_le]
      rw [hχ2] at h341
      by_cases ht_half : 1 / 2 ≤ |t|
      · have ht_ge_half : 1 / 2 ≤ |t| := ht_half
        have hlog_t3_le : Real.log (|t| + 3) ≤ L_N :=
          Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
        have hzeta_2t := zeta_re_neg_logDeriv_le_of_inv_delta_le (y := 2 * t) hσ1 hσ_le720
          (by rw [abs_mul, abs_two]; linarith only [ht_ge_half])
          (by rw [abs_mul, abs_two])
          (by linarith) hlog_t3_le hinv_le ∅ (fun _ h => by simp at h)
        simp only [Finset.sum_empty, sub_zero] at hzeta_2t
        have harg3 : ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) := by
          push_cast; ring
        rw [harg3] at hzeta_2t
        linarith only [h341, hterm1_bound, hterm2_le, htriv_re_le, hzeta_2t, h_zero_lb, hL_pos]
      · have ht_lt_half : |t| < 1 / 2 := not_le.mp ht_half
        have harg3 : (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) := by
          push_cast; ring
        have hne1 : (σ : ℂ) + 2 * Complex.I * (t : ℂ) ≠ 1 := fun h => by
          have hre := congrArg Complex.re h
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_re,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re] at hre
          linarith
        have hre_2t : 1 ≤ ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re := by
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_re,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          linarith
        have hz2t : riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) ≠ 0 :=
          riemannZeta_ne_zero_of_one_le_re hre_2t
        have hsplit := neg_zeta_logDeriv_eq_zeta1 hne1 hz2t
        have hpole_2t : (1 / (((σ : ℂ) + 2 * Complex.I * (t : ℂ)) - 1)).re ≤ 625 * L_N := by
          have hsub : (σ : ℂ) + 2 * Complex.I * (t : ℂ) - 1 =
              (δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) := by
            dsimp only [σ]; push_cast; ring
          rw [hsub, one_div, Complex.inv_re]
          have hre_num : ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re = δ := by simp
          have hns : Complex.normSq ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) =
              δ ^ 2 + (2 * t) ^ 2 := by
            rw [Complex.normSq_apply]; simp; ring
          rw [hre_num, hns]
          have ht2_ge : (δ / 2) ^ 2 ≤ t ^ 2 := by
            nlinarith only [ht_ge, sq_abs t, abs_nonneg t, hδ_pos]
          have hns_ge : 2 * δ ^ 2 ≤ δ ^ 2 + (2 * t) ^ 2 := by linarith only [ht2_ge]
          calc δ / (δ ^ 2 + (2 * t) ^ 2) ≤ δ / (2 * δ ^ 2) :=
                div_le_div_of_nonneg_left hδ_pos.le (by positivity) hns_ge
            _ = (1 / 2 : ℝ) * (1 / δ) := by field_simp [hδ_pos.ne']
            _ = 625 * L_N := by dsimp only [δ]; field_simp [hL_pos.ne']; ring
        have hd_2t : δ ^ 2 ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ * (σ - 1) := by
          have hre_ge : δ ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ := by
            have h1 := Complex.abs_re_le_norm (((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1)
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
              Complex.one_re] at h1
            exact (le_abs_self _).trans (by simpa [hσ_m1] using h1)
          rw [hσ_m1, sq]
          exact mul_le_mul_of_nonneg_right hre_ge hδ_pos.le
        have hB_2t : Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2)) ≤ (64 / 5 : ℝ) * L_N := by
          have harg_le : 104 * (1251 / 1250 : ℝ) / (δ ^ 2) ≤ 2 ^ 28 * L_N ^ 2 := by
            have hinv : 1 / δ ^ 2 = 1250 ^ 2 * L_N ^ 2 := by
              dsimp only [δ]; rw [div_pow, one_pow, one_div, inv_div]; ring
            calc 104 * (1251 / 1250 : ℝ) / (δ ^ 2)
                = 104 * (1251 / 1250 : ℝ) * (1 / δ ^ 2) := by ring
              _ = 104 * (1251 / 1250 : ℝ) * (1250 ^ 2 * L_N ^ 2) := by rw [hinv]
              _ = (104 * (1251 / 1250 : ℝ) * 1250 ^ 2) * L_N ^ 2 := by ring
              _ ≤ 2 ^ 28 * L_N ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L_N)
          have hpos : 0 < 104 * (1251 / 1250 : ℝ) / (δ ^ 2) := by positivity
          have hlog_step : Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2)) ≤ 28 * (7 / 10 : ℝ) + L_N := by
            calc Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2))
                ≤ Real.log (2 ^ 28 * L_N ^ 2) := Real.log_le_log hpos harg_le
              _ = 28 * Real.log 2 + 2 * Real.log L_N := by
                    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
              _ ≤ 28 * (7 / 10) + L_N := by
                    linarith only [log_two_lt_seven_tenths, two_mul_log_le_self hL_pos]
          linarith only [hlog_step, hL_gt]
        have hz1_2t := zeta1_re_neg_logDeriv_le_box hσ1 (by linarith)
          (by rw [abs_mul, abs_two]; linarith only [ht_lt_half])
          (sq_pos_of_pos hδ_pos) hd_2t hB_2t ∅ (fun _ h => by simp at h)
        simp only [Finset.sum_empty, sub_zero, ← harg3] at hz1_2t
        have hzeta_2t_le : (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
            riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤
            (625 + 69 : ℝ) * L_N := by
          rw [hsplit, Complex.sub_re, sub_eq_add_neg, ← Complex.neg_re, ← neg_div]
          linarith only [hpole_2t, hz1_2t, hL_pos]
        linarith only [h341, hterm1_bound, hterm2_le, htriv_re_le, hzeta_2t_le, h_zero_lb, hL_pos]

theorem dirichletL_real_siegel_zero_at_most_one_simple {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    (∀ β : ℝ, 1 - 1 / (18732 * Real.log (3 * (N : ℝ))) ≤ β → β < 1 →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ) = 1) ∧
    (∀ β₁ β₂ : ℝ, 1 - 1 / (18732 * Real.log (3 * (N : ℝ))) ≤ β₁ → β₁ < 1 →
      1 - 1 / (18732 * Real.log (3 * (N : ℝ))) ≤ β₂ → β₂ < 1 →
      DirichletCharacter.LFunction χ (β₁ : ℂ) = 0 →
      DirichletCharacter.LFunction χ (β₂ : ℂ) = 0 → β₁ = β₂) := by
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  set L_0 : ℝ := Real.log (3 * (N : ℝ))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have harg_ge6 : (6 : ℝ) ≤ 3 * (N : ℝ) := by linarith
  have hL_gt : (5 / 3 : ℝ) < L_0 :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) harg_ge6)
  have hL_pos : 0 < L_0 := by linarith
  have hL_eq : Real.log ((N : ℝ) * (|(0 : ℝ)| + 3)) = L_0 := by simp [L_0, mul_comm]
  set δ : ℝ := 1 / (1250 * L_0)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2000 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_le900 : σ ≤ 1 + 1 / 900 := by linarith
  have hσ_le30 : σ ≤ 1 + 1 / 30 := by linarith
  have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
  have hinv_eq : 1 / (σ - 1) = 1250 * L_0 := by
    rw [hσ_m1]; dsimp only [δ]; rw [one_div, inv_div]; ring
  have hinv_le : 1 / (σ - 1) ≤ 1250 * Real.log ((N : ℝ) * (|(0 : ℝ)| + 3)) := by
    rw [hL_eq, hinv_eq]
  have hreal := dirichlet_real_one_add_logDeriv_nonneg hχ2 hσ1
  have htriv1 := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
  have hzeta1 := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 hσ_le30
  have hterm1_bound : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤
      (1250 + 3) * L_0 := by
    have h4_le : (4 : ℝ) ≤ 3 * L_0 := by linarith
    linarith only [htriv1, hzeta1, hinv_eq, h4_le]
  have hβ_in : ∀ {β : ℝ}, 1 - 1 / (18732 * L_0) ≤ β → β < 1 →
      ((β : ℂ) ∈ Metric.closedBall (σ : ℂ) (3 / 8) ∧
        (1170 : ℝ) * L_0 ≤ 1 / (σ - β)) := fun {β} hlo hlt => by
    have h1mβ : 1 - β ≤ 1 / (18732 * L_0) := by linarith
    have h1mβ_lt : 1 - β < 1 / 30000 := by
      refine h1mβ.trans_lt ?_; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hcb : (β : ℂ) ∈ Metric.closedBall (σ : ℂ) (3 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (by linarith)]
      linarith
    have hσ_mβ_pos : 0 < σ - β := by linarith
    have hσ_mβ_le : σ - β ≤ (19982 / (1250 * 18732)) / L_0 := by
      calc σ - β = δ + (1 - β) := by dsimp only [σ]; ring
        _ ≤ 1 / (1250 * L_0) + 1 / (18732 * L_0) := by gcongr
        _ = (19982 / (1250 * 18732)) / L_0 := by field_simp [hL_pos.ne']; ring
    have hlb1 : (1170 : ℝ) * L_0 ≤ 1 / (σ - β) := by
      rw [le_div_iff₀ hσ_mβ_pos]
      calc (1170 : ℝ) * L_0 * (σ - β)
          ≤ (1170 : ℝ) * L_0 * ((19982 / (1250 * 18732)) / L_0) := by gcongr
        _ ≤ 1 := by field_simp [hL_pos.ne']; norm_num
    exact ⟨hcb, hlb1⟩
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball (σ : ℂ) 1) :=
    (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
  constructor
  · intro β hlo hlt hz0
    obtain ⟨hcb, h1_lb⟩ := hβ_in hlo hlt
    have hord1 : 1 ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat :=
      one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb) hz0
    have hord_lt2 : (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat < 2 := by
      by_contra hge2
      have hge2' : (2 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat := by
        exact_mod_cast not_lt.mp hge2
      have hL0 := dirichletL_re_neg_logDeriv_le_of_inv_delta_le hN2 hχ hσ1 hσ_le900
        (y := 0) (t := 0) (by simp) hinv_le {(β : ℂ)} (fun ρ hρ => by
          rw [Finset.mem_singleton] at hρ; subst hρ; simpa using ⟨hcb, hz0⟩)
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Finset.sum_singleton, hL_eq] at hL0
      have hre_β : (1 / ((σ : ℂ) - (β : ℂ))).re = 1 / (σ - β) := by
        simpa using (re_inv_sub_same_im (σ := σ) (β := β) (t := 0))
      rw [hre_β] at hL0
      have hpos : 0 < 1 / (σ - β) := by linarith
      have hmul : 2 * (1 / (σ - β)) ≤
          ((analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat : ℝ) * (1 / (σ - β)) := by
        nlinarith only [hge2', hpos]
      linarith only [hreal, hterm1_bound, hL0, hmul, h1_lb, hL_pos]
    have hord_eq1 : (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hord_lt2) hord1
    have hnt := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf
      (convex_ball (σ : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos)
      (Metric.closedBall_subset_ball (by norm_num) hcb)
      ((hf (σ : ℂ) (Metric.mem_ball_self one_pos)).analyticOrderAt_eq_zero.mpr hf0 ▸
        WithTop.coe_ne_top)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
    rw [← hk] at hord_eq1 ⊢
    simp only [ENat.toNat_natCast] at hord_eq1
    rw [hord_eq1]; rfl
  · intro β₁ β₂ hlo1 hlt1 hlo2 hlt2 hz1 hz2
    by_contra hne
    have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := fun h => hne (by exact_mod_cast h)
    obtain ⟨hcb1, h1_lb1⟩ := hβ_in hlo1 hlt1
    obtain ⟨hcb2, h1_lb2⟩ := hβ_in hlo2 hlt2
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β₁ : ℂ)).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb1) hz1
    have hord2 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β₂ : ℂ)).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb2) hz2
    have hL0 := dirichletL_re_neg_logDeriv_le_of_inv_delta_le hN2 hχ hσ1 hσ_le900
      (y := 0) (t := 0) (by simp) hinv_le {(β₁ : ℂ), (β₂ : ℂ)} (fun ρ hρ => by
        rcases Finset.mem_insert.mp hρ with rfl | h2
        · simpa using ⟨hcb1, hz1⟩
        · rw [Finset.mem_singleton] at h2; subst h2; simpa using ⟨hcb2, hz2⟩)
    simp only [Complex.ofReal_zero, mul_zero, add_zero, hL_eq] at hL0
    rw [Finset.sum_pair hneC] at hL0
    have hre1 : (1 / ((σ : ℂ) - (β₁ : ℂ))).re = 1 / (σ - β₁) := by
      simpa using (re_inv_sub_same_im (σ := σ) (β := β₁) (t := 0))
    have hre2 : (1 / ((σ : ℂ) - (β₂ : ℂ))).re = 1 / (σ - β₂) := by
      simpa using (re_inv_sub_same_im (σ := σ) (β := β₂) (t := 0))
    rw [hre1, hre2] at hL0
    have hpos1 : 0 < 1 / (σ - β₁) := by linarith
    have hpos2 : 0 < 1 / (σ - β₂) := by linarith
    have hsum_lb : 1 / (σ - β₁) + 1 / (σ - β₂) ≤
        ((analyticOrderAt (DirichletCharacter.LFunction χ) (β₁ : ℂ)).toNat : ℝ) * (1 / (σ - β₁)) +
          ((analyticOrderAt (DirichletCharacter.LFunction χ) (β₂ : ℂ)).toNat : ℝ) * (1 / (σ - β₂)) := by
      nlinarith only [hord1, hord2, hpos1, hpos2]
    linarith only [hreal, hterm1_bound, hL0, hsum_lb, h1_lb1, h1_lb2, hL_pos]

end

#print axioms two_le_of_char_ne_one
#print axioms LFunction_conj_of_sq_eq_one
#print axioms dirichletL_nonreal_deLaValleePoussin_zero_free
#print axioms dirichletL_real_deLaValleePoussin_zero_free_off_real
#print axioms dirichletL_real_siegel_zero_at_most_one_simple

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
