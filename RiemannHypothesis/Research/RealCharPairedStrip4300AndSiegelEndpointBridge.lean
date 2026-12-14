module

public import RiemannHypothesis.Research.DirichletEulerTailGRHBridge
public import RiemannHypothesis.Research.EstermannSplitAbelEngine
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge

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

/-!
# Real-Character Paired Off-Axis Widening (`1/4300`) & Siegel Endpoint Bridge (`1/1100`)

Unifies `C3PairedOffAxisWidening` and `C3RealCandidates` cleanly under `RiemannHypothesis.Research`:
1. `dirichletL_real_stechkin_zero_free_off_real_4300` and
   `dirichletEulerTail_ne_zero_real_stechkin_off_real_4300` (off-real zero-free strip `1/4300`,
   retaining the conjugate zero in the `R45` disk at small height).
2. `dirichletL_real_siegel_zero_at_most_one_simple_1100` (simplicity & uniqueness of any real
   zero on `[1 - 1/(1100 log(3N)), 1)`).
3. `dirichletL_no_real_zero_iff_endpoint_pos_1100` (single-endpoint equivalence for zero-freeness
   on `[b, 1]` with `1 - 1/(1100 log(3N)) ≤ b ≤ 1`).
-/

private lemma trivChar_logDeriv_re_le_1000 (N : ℕ) [NeZero N] {L : ℝ} (hL_gt : (5 / 3 : ℝ) < L) :
    let δ : ℝ := 1 / (1000 * L)
    let σ : ℝ := 1 + δ
    1 < σ ∧ δ < 1 / 1600 ∧ 1 / (σ - 1) = 1000 * L ∧
      (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤
        (1000 + 12 / 5) * L := by
  have hL_pos : 0 < L := by linarith
  set δ : ℝ := 1 / (1000 * L)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 1600 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hinv_eq : 1 / (σ - 1) = 1000 * L := by
    rw [show σ - 1 = δ by dsimp only [σ]; ring]
    dsimp only [δ]; rw [one_div, inv_div]; ring
  have htriv := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
  have hzeta := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
  have h4 : (4 : ℝ) ≤ (12 / 5 : ℝ) * L := by linarith
  refine ⟨hσ1, hδ_lt, hinv_eq, ?_⟩
  linarith only [htriv, hzeta, hinv_eq, h4]

/-- The conjugate zero at separation `v` pays the principal pole at doubled height. -/
private theorem conjugate_pays_pole {δ a v : ℝ} (hd : 0 < δ) (ha : δ ≤ a) (h4 : a ≤ 4 * δ) :
    δ / (δ ^ 2 + v ^ 2) ≤ 4 * (a / (a ^ 2 + v ^ 2)) := by
  have ha0 : 0 < a := hd.trans_le ha
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg ha0.le hd.le) (sub_nonneg.mpr h4),
    mul_nonneg (by linarith only [hd, ha] : 0 ≤ 4 * a - δ) (sq_nonneg v)]

/-- A local zero and its distinct conjugate both contribute in the `R45` disk at small height. -/
private theorem off_real_conjugate_pair_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {s : ℂ} (ht : s.im ≠ 0)
    (hz : DirichletCharacter.LFunction χ s = 0) {σ : ℝ} (hσ : 1 < σ)
    (hσhi : σ ≤ 1 + 1 / 600) (ha : 0 < σ - s.re)
    (hwin : σ - s.re + 2 * |s.im| ≤ 2 / 5)
    (hinv : 1 / (σ - 1) ≤ 1000 * Real.log ((N : ℝ) * (|s.im| + 3))) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (s.im : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (s.im : ℂ))).re ≤
      42 * Real.log ((N : ℝ) * (|s.im| + 3)) - 1 / (σ - s.re)
      - (σ - s.re) / ((σ - s.re) ^ 2 + (2 * s.im) ^ 2) := by
  set z : ℂ := (σ : ℂ) + Complex.I * (s.im : ℂ)
  have hzsub : z - s = ((σ - s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z]
  have hzconj : z - starRingEnd ℂ s =
      ((σ - s.re : ℝ) : ℂ) + Complex.I * ((2 * s.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z]
    ring
  have hsc : s ∈ Metric.closedBall z (2 / 5) := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hzsub, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    linarith [abs_nonneg s.im]
  have hcc : starRingEnd ℂ s ∈ Metric.closedBall z (2 / 5) := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hzconj]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    exact hwin
  have hconj : DirichletCharacter.LFunction χ (starRingEnd ℂ s) = 0 := by
    rw [LFunction_conj_of_sq_eq_one hχ hχ2 s, hz, map_zero]
  have hdiff : s ≠ starRingEnd ℂ s := fun h => by
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    exact ht (by linarith)
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball z 1) :=
    (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction χ z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [z]; linarith)
  have hord (w : ℂ) (hw : w ∈ Metric.closedBall z (2 / 5))
      (hw0 : DirichletCharacter.LFunction χ w = 0) :
      (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) w).toNat := by
    exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
      (Metric.closedBall_subset_ball (by norm_num) hw) hw0
  have hbound := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) (two_le_of_char_ne_one hχ) hχ
    hσ (by linarith only [hσhi]) (y := s.im) (t := s.im) (by linarith [abs_nonneg s.im]) hinv
    16 (by norm_num) 42 (by norm_num) {s, starRingEnd ℂ s} (fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact ⟨hsc, hz⟩
      · rw [Finset.mem_singleton] at h; subst w; exact ⟨hcc, hconj⟩)
  have hrec1 : (1 / (z - s)).re = 1 / (σ - s.re) := by
    rw [hzsub, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hrec2 : (1 / (z - starRingEnd ℂ s)).re =
      (σ - s.re) / ((σ - s.re) ^ 2 + (2 * s.im) ^ 2) := by
    rw [hzconj, one_div, Complex.inv_re, Complex.normSq_apply]
    simp; ring
  rw [Finset.sum_pair hdiff] at hbound
  change (-deriv (DirichletCharacter.LFunction χ) z /
    DirichletCharacter.LFunction χ z).re ≤ _ at hbound ⊢
  dsimp only [z] at hrec1 hrec2
  rw [hrec1, hrec2] at hbound
  have hone := mul_le_mul_of_nonneg_right (hord s hsc hz) (by positivity : 0 ≤ 1 / (σ - s.re))
  have htwo := mul_le_mul_of_nonneg_right (hord _ hcc hconj)
    (by positivity : 0 ≤ (σ - s.re) / ((σ - s.re) ^ 2 + (2 * s.im) ^ 2))
  linarith only [hone, htwo, hbound]

/-- Off-real zero-free strip (`1 / 4300`) for any nonprincipal real Dirichlet character.
At small height retain both conjugate zeros in the log-derivative disk. -/
theorem dirichletL_real_stechkin_zero_free_off_real_4300 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) {s : ℂ} (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (4300 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
  · intro hz0; set β : ℝ := s.re; set t : ℝ := s.im
    set L_N : ℝ := Real.log ((N : ℝ) * (|t| + 3))
    have hL_gt : (5 / 3 : ℝ) < L_N :=
      lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))
    have hL_pos : 0 < L_N := by linarith
    set δ : ℝ := 1 / (1000 * L_N)
    have hδ_pos : 0 < δ := by positivity
    set σ : ℝ := 1 + δ
    obtain ⟨hσ1, hδ_lt, hinv_eq, ht0_bd⟩ := trivChar_logDeriv_re_le_1000 N hL_gt
    have hσ_mβ_pos : 0 < σ - β := by linarith [not_le.mp hs1]
    have h_gain : (1000 : ℝ) * 4300 / 5300 = 1000 * 4300 / (1000 + 4300) := by norm_num
    have h_zero_lb : (1000 * 4300 / 5300 : ℝ) * L_N ≤ 1 / (σ - β) := by
      rw [h_gain, show σ - β = 1 / (1000 * L_N) + (1 - β) by dsimp only [σ, δ]; ring]
      exact inv_delta_add_one_sub_ge (D := 1000) (R_s := 4300) (L := L_N) (β := β) (by norm_num)
        (by norm_num) hL_pos (not_le.mp hs1) hs
    have h1mβ_lt : 1 - β < 1 / 5000 := (by linarith [hs] : 1 - β ≤ 1 / (4300 * L_N)).trans_lt
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hρ_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [β, t]
    have h341 := dirichlet_three_four_one_logDeriv_nonneg χ hσ1 t
    have hρ_cb : s ∈ Metric.closedBall ((σ : ℂ) + Complex.I * (t : ℂ)) (2 / 5) := by
      rw [hρ_eq]
      exact mem_closedBall_strip (not_le.mp hs1) hs
        (by rw [show σ - 1 = δ by dsimp only [σ]; ring]; exact hδ_pos)
        (by
          rw [show σ - 1 = δ by dsimp only [σ]; ring]
          have : 1 / (4300 * L_N) < 1 / 4300 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith)
    have ht1 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 (by linarith)
      (by linarith [abs_nonneg t]) (by rw [hinv_eq]) 16 (by norm_num) 42 (by norm_num) {s}
      (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hρ_cb, hz0⟩)
    rw [Finset.sum_singleton, show (1 / (((σ : ℂ) + Complex.I * (t : ℂ)) - s)).re = 1 / (σ - β) from
      by rw [hρ_eq]; exact re_inv_sub_same_im] at ht1
    have ht1_bd : (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        42 * L_N - 1 / (σ - β) := by
      have hord : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) s).toNat := by
        exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos
          ((LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _))
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith))
          (Metric.closedBall_subset_ball (by norm_num) hρ_cb) hz0
      have hpos1 : 0 < 1 / (σ - β) := div_pos one_pos hσ_mβ_pos
      nlinarith only [ht1, hord, hpos1]
    have htriv_2t := trivChar_neg_logDeriv_sub_zeta_norm_le (N := N)
      (s := (σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simp; linarith)
    have hlogN_le : Real.log (N : ℝ) ≤ L_N :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
    have htriv_re_le :
        (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N))
            ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
            ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤
        (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
          riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re + L_N := by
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
      have hzeta_2t := zeta_re_neg_logDeriv_R45 (B_arg := (N : ℝ)) (D_max := 1000) (L_lb := 5 / 3)
        (c_bc := 42) (y := 2 * t) (t := t) hσ1 (by linarith)
        (by rw [abs_mul, abs_two]; linarith only [ht_half])
        (by rw [abs_mul, abs_two]; linarith [abs_nonneg t])
        (by linarith) (by norm_num) (by norm_num) hL_gt (by rw [hinv_eq]) 16 hm16 hc42 ∅
        (fun _ h => by simp at h)
      simp only [Finset.sum_empty, sub_zero] at hzeta_2t
      rw [show (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) = (σ : ℂ) + 2 * Complex.I * (t : ℂ) by
        push_cast; ring] at hzeta_2t
      let C_num : ℝ := 3 * (1000 + 12 / 5) + 4 * (42 - 1000 * 4300 / 5300) + 43
      have hC_neg : C_num < 0 := by dsimp only [C_num]; norm_num
      have hsum_le : 0 ≤ C_num * L_N := by
        dsimp only [C_num]; linarith only [h341, ht0_bd, ht1_bd, htriv_re_le, hzeta_2t, h_zero_lb]
      nlinarith only [hC_neg, hL_pos, hsum_le]
    · have ht_lt_half : |t| < 1 / 2 := not_le.mp ht_half
      have harg3 : (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) := by
        push_cast; ring
      have hne1 : (σ : ℂ) + 2 * Complex.I * (t : ℂ) ≠ 1 := fun h => by
        have hre := congrArg Complex.re h
        simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re] at hre; linarith
      have hre_2t : 1 ≤ ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re := by
        simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re]; linarith
      have hsplit := neg_zeta_logDeriv_eq_zeta1 hne1 (riemannZeta_ne_zero_of_one_le_re hre_2t)
      have hpole_2t : (1 / (((σ : ℂ) + 2 * Complex.I * (t : ℂ)) - 1)).re =
          δ / (δ ^ 2 + (2 * t) ^ 2) := by
        rw [show (σ : ℂ) + 2 * Complex.I * (t : ℂ) - 1 = (δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) by
            dsimp only [σ]; push_cast; ring,
          one_div, Complex.inv_re]
        have hre_num : ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re = δ := by simp
        have hns : Complex.normSq ((δ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) =
            δ ^ 2 + (2 * t) ^ 2 := by
          rw [Complex.normSq_apply]; simp; ring
        rw [hre_num, hns]
      have hd_2t : δ ^ 2 ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ * (σ - 1) := by
        have hre_ge : δ ≤ ‖((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1‖ := by
          have h1 := Complex.abs_re_le_norm (((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) - 1)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at h1
          exact (le_abs_self _).trans (by simpa [show σ - 1 = δ by dsimp only [σ]; ring] using h1)
        rw [show σ - 1 = δ by dsimp only [σ]; ring, sq]
        exact mul_le_mul_of_nonneg_right hre_ge hδ_pos.le
      have hB_2t : Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2)) ≤ (64 / 5 : ℝ) * L_N := by
        have harg_le : 104 * (1251 / 1250 : ℝ) / (δ ^ 2) ≤ 2 ^ 28 * L_N ^ 2 := by
          have hinv : 1 / δ ^ 2 = 1000 ^ 2 * L_N ^ 2 := by
            dsimp only [δ]; rw [div_pow, one_pow, one_div, inv_div]; ring
          calc 104 * (1251 / 1250 : ℝ) / (δ ^ 2)
              = 104 * (1251 / 1250 : ℝ) * (1 / δ ^ 2) := by ring
            _ = 104 * (1251 / 1250 : ℝ) * (1000 ^ 2 * L_N ^ 2) := by rw [hinv]
            _ = (104 * (1251 / 1250 : ℝ) * 1000 ^ 2) * L_N ^ 2 := by ring
            _ ≤ 2 ^ 28 * L_N ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L_N)
        calc Real.log (104 * (1251 / 1250 : ℝ) / (δ ^ 2))
            ≤ Real.log (2 ^ 28 * L_N ^ 2) := Real.log_le_log (by positivity) harg_le
          _ = 28 * Real.log 2 + 2 * Real.log L_N := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
          _ ≤ 28 * (7 / 10) + L_N := by
              linarith only [log_two_lt_seven_tenths, two_mul_log_le_self hL_pos]
          _ ≤ (64 / 5 : ℝ) * L_N := by nlinarith only [hL_gt]
      have hz1_2t := zeta1_re_neg_logDeriv_le_box hσ1 (by linarith)
        (by rw [abs_mul, abs_two]; linarith only [ht_lt_half])
        (sq_pos_of_pos hδ_pos) hd_2t hB_2t ∅ (fun _ h => by simp at h)
      simp only [Finset.sum_empty, sub_zero] at hz1_2t
      change (-deriv riemannZeta₁ ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
          riemannZeta₁ ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
        (16 / 3 : ℝ) * ((64 / 5 : ℝ) * L_N) at hz1_2t
      rw [← harg3] at hz1_2t
      have hzeta_2t_le : (-deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) /
          riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re ≤ δ / (δ ^ 2 + (2 * t) ^ 2) + 69 * L_N := by
        rw [hsplit, Complex.sub_re, sub_eq_add_neg, ← Complex.neg_re, ← neg_div]
        linarith only [hpole_2t, hz1_2t, hL_pos]
      have hd_le : δ ≤ σ - β := by dsimp only [σ]; linarith [not_le.mp hs1]
      by_cases ht_near : |t| ≤ 1 / 10
      · have ha4 : σ - β ≤ 4 * δ := by
          have hcut : 1 / (4300 * L_N) ≤ 3 * δ := by
            dsimp only [δ]; field_simp [hL_pos.ne']; norm_num
          dsimp only [σ]; linarith only [hcut, hs]
        have hpair := off_real_conjugate_pair_bound hχ hχ2 ht_ne hz0 hσ1
          (by linarith : σ ≤ 1 + 1 / 600) hσ_mβ_pos
          (by change σ - β + 2 * |t| ≤ 2 / 5; dsimp only [σ]; linarith) (by rw [hinv_eq])
        have hpay := conjugate_pays_pole (v := 2 * t) hδ_pos hd_le ha4
        change (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
          42 * L_N - 1 / (σ - β) - (σ - β) / ((σ - β) ^ 2 + (2 * t) ^ 2) at hpair
        linarith only [h341, ht0_bd, hpair, htriv_re_le, hzeta_2t_le, h_zero_lb, hpay, hL_pos]
      · have hv : (1 / 25 : ℝ) ≤ δ ^ 2 + (2 * t) ^ 2 := by
          have hlow : (1 / 10 : ℝ) < |t| := not_le.mp ht_near
          nlinarith only [sq_abs t, sq_nonneg δ,
            mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 10) hlow.le]
        have hsmall : δ / (δ ^ 2 + (2 * t) ^ 2) ≤ 25 * δ :=
          (div_le_div_of_nonneg_left hδ_pos.le (by norm_num : (0 : ℝ) < 1 / 25) hv).trans_eq (by ring)
        have hdsmall : 25 * δ ≤ (9 / 1000) * L_N := by
          dsimp only [δ]; field_simp [hL_pos.ne']; nlinarith only [sq_nonneg (L_N - 5 / 3), hL_gt]
        linarith only [h341, ht0_bd, ht1_bd, htriv_re_le, hzeta_2t_le,
          h_zero_lb, hsmall, hdsmall, hL_pos]

/-- Removing any finite Euler prefix preserves the widened `1 / 4300` off-real strip. -/
theorem dirichletEulerTail_ne_zero_real_stechkin_off_real_4300 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) (B : ℕ)
    {s : ℂ} (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (4300 * Real.log ((q : ℝ) * (|s.im| + 3))) ≤ s.re) :
    dirichletEulerTail χ B s ≠ 0 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 1 < Real.log ((q : ℝ) * (|s.im| + 3)) :=
    lt_of_lt_of_le one_lt_log_three
      (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im]))
  have hdiv : 1 / (4300 * Real.log ((q : ℝ) * (|s.im| + 3))) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  rw [ne_eq, dirichletEulerTail_eq_zero_iff_of_re_pos χ B (by linarith)]
  exact dirichletL_real_stechkin_zero_free_off_real_4300 hχ2 hχ ht_ne hs

/-- For each nonprincipal real character the real half-line starting at
`1 - 1/(1100 log(3N))` contains at most one zero, counting multiplicity. -/
theorem dirichletL_real_siegel_zero_at_most_one_simple_1100 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    (∀ β : ℝ, 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ) = 1) ∧
    (∀ β₁ β₂ : ℝ, 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β₁ →
      1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β₂ →
      DirichletCharacter.LFunction χ (β₁ : ℂ) = 0 →
      DirichletCharacter.LFunction χ (β₂ : ℂ) = 0 → β₁ = β₂) := by
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  let L_0 : ℝ := Real.log (3 * (N : ℝ))
  have hL_gt : (5 / 3 : ℝ) < L_0 :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < L_0 := by linarith
  have hL_eq : Real.log ((N : ℝ) * (|(0 : ℝ)| + 3)) = L_0 := by simp [L_0, mul_comm]
  set δ : ℝ := 1 / (1000 * L_0)
  set σ : ℝ := 1 + δ
  obtain ⟨hσ1, hδ_lt, hinv_eq, hterm1_bound⟩ := trivChar_logDeriv_re_le_1000 N hL_gt
  have hσ_le500 : σ ≤ 1 + 1 / 500 := by linarith
  have hinv_le : 1 / (σ - 1) ≤ 1000 * Real.log ((N : ℝ) * (|(0 : ℝ)| + 3)) := by
    rw [hL_eq, hinv_eq]
  have hreal := dirichlet_real_one_add_logDeriv_nonneg hχ2 hσ1
  have hlt_one {β : ℝ} (hz : DirichletCharacter.LFunction χ (β : ℂ) = 0) : β < 1 := by
    by_contra! h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using h) hz
  have hβ_in {β : ℝ} (hlo : 1 - 1 / (1100 * L_0) ≤ β) (hlt : β < 1) :
      (β : ℂ) ∈ Metric.closedBall (σ : ℂ) (2 / 5) ∧
        (11000 / 21 : ℝ) * L_0 ≤ 1 / (σ - β) := by
    constructor
    · have hnear : 1 - β < 1 / 1000 := (by linarith : 1 - β ≤ 1 / (1100 * L_0)).trans_lt
        (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (by linarith)]
      linarith
    · rw [show σ - β = 1 / (1000 * L_0) + (1 - β) by dsimp only [σ, δ]; ring]
      have hbound := inv_delta_add_one_sub_ge (D := 1000) (R_s := 1100) (L := L_0)
        (β := β) (by norm_num) (by norm_num) hL_pos hlt hlo
      convert hbound using 1
      ring
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball (σ : ℂ) 1) :=
    (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
  constructor
  · intro β hlo hz0
    have hlt := hlt_one hz0
    obtain ⟨hcb, h1_lb⟩ := hβ_in hlo hlt
    have hord1 : 1 ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat :=
      one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb) hz0
    have hord_lt2 : (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat < 2 := by
      by_contra hge2
      have hge2' : (2 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat := by
        exact_mod_cast not_lt.mp hge2
      have hcb_m : (β : ℂ) ∈ Metric.closedBall (((1 + 1 / (1000 * L_0) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) (2 / 5) := by
        simpa [σ, δ] using hcb
      have hL0 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 hσ_le500
        (y := 0) (t := 0) (by simp) hinv_le 16 (by norm_num) 42 (by norm_num) {(β : ℂ)}
        (fun ρ hρ => by rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hcb_m, hz0⟩)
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
  · intro β₁ β₂ hlo1 hlo2 hz1 hz2
    have hlt1 := hlt_one hz1
    have hlt2 := hlt_one hz2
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
    have hcb1_m : (β₁ : ℂ) ∈ Metric.closedBall (((1 + 1 / (1000 * L_0) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) (2 / 5) := by
      simpa [σ, δ] using hcb1
    have hcb2_m : (β₂ : ℂ) ∈ Metric.closedBall (((1 + 1 / (1000 * L_0) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) (2 / 5) := by
      simpa [σ, δ] using hcb2
    have hL0 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 hσ_le500
      (y := 0) (t := 0) (by simp) hinv_le 16 (by norm_num) 42 (by norm_num) {(β₁ : ℂ), (β₂ : ℂ)}
      (fun ρ hρ => by
        rcases Finset.mem_insert.mp hρ with rfl | h2
        · exact ⟨hcb1_m, hz1⟩
        · rw [Finset.mem_singleton] at h2; subst h2; exact ⟨hcb2_m, hz2⟩)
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

/-- One endpoint value tests the entire closed real interval from that endpoint to one. -/
theorem dirichletL_no_real_zero_iff_endpoint_pos_1100 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {b : ℝ} (hb : 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ b) (hb1 : b ≤ 1) :
    (∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) ↔
    0 < (DirichletCharacter.LFunction χ (b : ℂ)).re := by
  let F := DirichletCharacter.LFunction χ
  let f : ℝ → ℝ := fun x => (F (x : ℂ)).re
  have hcont : Continuous f := Complex.continuous_re.comp
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  have hcast (x : ℝ) : (f x : ℂ) = F (x : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (EstermannSplitAbelEngine.LFunction_im_eq_zero_of_real hχ hχ2 x).symm
  have hzero (x : ℝ) : f x = 0 ↔ F (x : ℂ) = 0 := by rw [← hcast]; simp
  have h1 : 0 < f 1 := by simpa [f, F] using EstermannSplitAbelEngine.LFunction_apply_one_re_pos hχ hχ2
  obtain ⟨hsimple, hunique⟩ := dirichletL_real_siegel_zero_at_most_one_simple_1100 hχ2 hχ
  constructor
  · intro hfree
    change 0 < f b
    by_contra! h
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hb1 hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f b) (f 1) from ⟨h, h1.le⟩)
    exact hfree x hx ((hzero x).mp hx0)
  · intro hpos x hx hx0
    change 0 < f b at hpos
    have hxz := (hzero x).mpr hx0
    have hleft : b < x := lt_of_le_of_ne hx.1 (fun he => hpos.ne' (he ▸ hxz))
    have hright : x < 1 := lt_of_le_of_ne hx.2 (fun he => h1.ne' (he ▸ hxz))
    have hnonneg (t : ℝ) (ht : t ∈ Set.Icc b 1) : 0 ≤ f t := by
      by_contra! hneg
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht.1 hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f t) (f b) from ⟨hneg.le, hpos.le⟩)
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc ht.2 hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f t) (f 1) from ⟨hneg.le, h1.le⟩)
      have huv := hunique u v (hb.trans hu.1) ((hb.trans ht.1).trans hv.1)
        ((hzero u).mp hu0) ((hzero v).mp hv0)
      have hut : u = t := le_antisymm hu.2 (huv ▸ hv.1)
      exact hneg.ne (hut ▸ hu0)
    have hmin : IsLocalMin f x := by
      filter_upwards [Icc_mem_nhds hleft hright] with t ht
      exact hxz ▸ hnonneg t ht
    have ha : AnalyticAt ℂ F (x : ℂ) := LFunction_analyticOnNhd_univ hχ _ (Set.mem_univ _)
    have hd := ha.differentiableAt.hasDerivAt
    have hreal := hd.real_of_complex
    have hre : (deriv F (x : ℂ)).re = 0 := hmin.hasDerivAt_eq_zero hreal
    have hder : deriv F (x : ℂ) = 0 := by
      have hcmp := hreal.ofReal_comp
      change HasDerivAt (fun t : ℝ => (f t : ℂ)) _ x at hcmp
      simp_rw [hcast] at hcmp
      rw [hd.comp_ofReal.unique hcmp, hre, Complex.ofReal_zero]
    have hord : analyticOrderAt (deriv F) (x : ℂ) = 0 := analyticOrderAt_deriv_of_pos ha
      (n := 0) (by simpa using hsimple x (hb.trans hx.1) hx0)
    exact (ha.deriv.analyticOrderAt_eq_zero.mp hord) hder

end

end ExactFlickerTheorem.RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge
