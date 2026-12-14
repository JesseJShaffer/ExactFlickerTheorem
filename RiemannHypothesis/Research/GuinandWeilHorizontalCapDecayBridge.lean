module

public import RiemannHypothesis.Research.GuinandWeilStripBoundsAndZeroCountBridge
public import RiemannHypothesis.Research.GuinandWeilFiniteRectContourBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (isSingleSourceFlicker)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate (WeilExplicitPositivityContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge (TrueWeilExplicitFormulaContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  GuinandWeilContourMellinExplicitBridge GuinandWeilFiniteRectContourBridge GuinandWeilStripBoundsAndZeroCountBridge
  AbelSummationGrowthEngine ZetaZeroFreeStrip DirichletZeroFreeStripAndSiegel

@[expose] public section

-- PART A: PIGEONHOLE GOOD HEIGHTS & UNIFORM HORIZONTAL CAP BOUNDS

theorem pigeonhole_good_height (n : ℕ) (S : Finset ℝ) :
    ∃ T δ : ℝ, 0 < δ ∧ (n : ℝ) + δ < T ∧ T < (n : ℝ) + 1 - δ ∧ (∀ y ∈ S, δ ≤ |T - y|) ∧ 1 / δ ≤ 2 * ((S.card : ℝ) + 2) := by
  set K : ℕ := S.card + 1; set δ : ℝ := 1 / (2 * ((K : ℝ) + 1)); set t : ℕ → ℝ := fun j => (n : ℝ) + ((j : ℝ) + 1) / ((K : ℝ) + 1)
  have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set Bad := (Finset.range K).filter (fun j => ∃ y ∈ S, |t j - y| < δ)
  have hbad_le : Bad.card ≤ S.card := by
    refine (Finset.card_le_card (fun j hj => by obtain ⟨hj_r, y, hy, hlt⟩ := Finset.mem_filter.mp hj; exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hj_r, hlt⟩⟩)).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ y ∈ S, ((Finset.range K).filter (fun j => |t j - y| < δ)).card ≤ ∑ _y ∈ S, 1 := Finset.sum_le_sum fun y _ => Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
          have hdiff : |t j₁ - t j₂| < 1 / ((K : ℝ) + 1) := by
            have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2; rw [abs_sub_comm (t j₂) y] at h2
            exact (abs_sub_le _ y _).trans_lt ((add_lt_add h1 h2).trans_eq (by dsimp only [δ]; field_simp [hK_pos.ne']; ring))
          have heq_t : |t j₁ - t j₂| = |(j₁ : ℝ) - (j₂ : ℝ)| / ((K : ℝ) + 1) := by dsimp only [t]; rw [show (n : ℝ) + ((j₁ : ℝ) + 1) / ((K : ℝ) + 1) - ((n : ℝ) + ((j₂ : ℝ) + 1) / ((K : ℝ) + 1)) = ((j₁ : ℝ) - (j₂ : ℝ)) / ((K : ℝ) + 1) by ring, abs_div, abs_of_pos hK_pos]
          rw [heq_t, div_lt_div_iff_of_pos_right hK_pos] at hdiff; by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)] at hdiff; linarith
          · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hlt
            rw [abs_of_pos (by linarith)] at hdiff; linarith
      _ = S.card := by simp
  have hpos_card : 0 < (Finset.range K \ Bad).card := by
    have hs := Finset.card_sdiff_add_card_inter (Finset.range K) Bad; simp only [Finset.card_range] at hs
    have hK_eq : K = S.card + 1 := rfl
    linarith [(Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range K) (s₂ := Bad))).trans hbad_le]
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_card
  obtain ⟨hj_r, hj_nb⟩ := Finset.mem_sdiff.mp hj; rw [Finset.mem_range] at hj_r
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
  have hjK : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_r
  refine ⟨t j, δ, by positivity, by dsimp only [t, δ]; rw [add_lt_add_iff_left]; exact (div_lt_div_of_pos_left one_pos hK_pos (by linarith)).trans_le (div_le_div_of_nonneg_right hj1 hK_pos.le),
    by dsimp only [t, δ]; have hle : ((j : ℝ) + 1) / ((K : ℝ) + 1) ≤ 1 - 1 / ((K : ℝ) + 1) := by rw [le_sub_iff_add_le, ← add_div, div_le_one hK_pos]; linarith
       linarith [div_lt_div_of_pos_left one_pos hK_pos (by linarith : (K : ℝ) + 1 < 2 * ((K : ℝ) + 1))],
    fun y hy => not_lt.mp fun hlt => hj_nb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_r, y, hy, hlt⟩),
    by dsimp only [δ, K]; rw [one_div_one_div]; push_cast; ring_nf; linarith⟩

private lemma good_height_seq_of_zeroLayer (N : ℕ) [NeZero N] {Λ : ℂ → ℂ} {Z_layer : ℕ → Finset ℂ} {C₁ σ : ℝ} (hσ : 1 < σ)
    (hLayer : ∀ n : ℕ, (∀ ρ ∈ Z_layer n, 1 ≤ (analyticOrderAt Λ ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → Λ ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt Λ ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4))))
    (hre : ∀ ρ : ℂ, Λ ρ = 0 → 0 < ρ.re ∧ ρ.re < 1) :
    ∃ T δ : ℕ → ℝ, ∀ n : ℕ, 0 < δ n ∧ (n : ℝ) + δ n < T n ∧ T n < (n : ℝ) + 1 - δ n ∧
      1 / δ n ≤ 2 * (C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4)) + 2) ∧
      (∀ ρ : ℂ, Λ ρ = 0 → ∀ z : ℂ, |z.im| = T n → δ n ≤ ‖z - ρ‖) ∧
      (∀ z ∈ Set.Icc (1 - σ) σ ×ℂ Set.Icc (-(T n)) (T n), (z.re = 1 - σ ∨ z.re = σ ∨ z.im = -(T n) ∨ z.im = T n) → Λ z ≠ 0) := by
  choose T δ hT_good using fun n => pigeonhole_good_height n ((Z_layer n).image (fun ρ => |ρ.im|))
  refine ⟨T, δ, fun n => ?_⟩; obtain ⟨hδ_pos, hT_lo, hT_hi, hS_dist, hinv_δ⟩ := hT_good n; have hT_pos : 0 < T n := lt_trans (by positivity) hT_lo
  have hS_cnt : ((((Z_layer n).image (fun ρ => |ρ.im|)).card : ℝ)) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4)) := by
    calc ((((Z_layer n).image (fun ρ => |ρ.im|)).card : ℝ)) ≤ ((Z_layer n).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ∑ _ρ ∈ Z_layer n, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ Z_layer n, ((analyticOrderAt Λ ρ).toNat : ℝ) := Finset.sum_le_sum fun ρ hρ => by exact_mod_cast (hLayer n).1 ρ hρ
      _ ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4)) := (hLayer n).2.2
  have hdist : ∀ ρ : ℂ, Λ ρ = 0 → ∀ z : ℂ, |z.im| = T n → δ n ≤ ‖z - ρ‖ := fun ρ hρ0 z hz => by
    have h1 : δ n ≤ |T n - abs ρ.im| := by
      by_cases hlo : |ρ.im| < (n : ℝ)
      · exact (by linarith : δ n ≤ T n - |ρ.im|).trans (le_abs_self _)
      · by_cases hhi : |ρ.im| < (n : ℝ) + 1
        · exact hS_dist |ρ.im| (Finset.mem_image.mpr ⟨ρ, (hLayer n).2.1 ρ (hre ρ hρ0).1 (hre ρ hρ0).2 (not_lt.mp hlo) hhi hρ0, rfl⟩)
        · exact (by linarith [not_lt.mp hhi] : δ n ≤ |ρ.im| - T n).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    exact h1.trans (hz ▸ (abs_abs_sub_abs_le_abs_sub z.im ρ.im).trans (Complex.abs_im_le_norm (z - ρ)))
  refine ⟨hδ_pos, hT_lo, hT_hi, hinv_δ.trans (by linarith), hdist, fun z _ hbd hz0 => ?_⟩
  have hrz := hre z hz0; rcases hbd with h | h | h | h
  · linarith
  · linarith
  · have := hdist z hz0 z (by rw [h, abs_neg, abs_of_pos hT_pos]); rw [sub_self, norm_zero] at this; linarith
  · have := hdist z hz0 z (by rw [h, abs_of_pos hT_pos]); rw [sub_self, norm_zero] at this; linarith

private lemma horiz_logDeriv_bound_of_ball (N n : ℕ) [NeZero N] {F : ℂ → ℂ} {σ T δ C₁ C_cnt C_ld : ℝ}
    (_hσ : 1 < σ) (hT_lt : T < (n : ℝ) + 1) (hδ : 0 < δ) (_hC₁ : 0 < C₁) (hC_cnt : 0 < C_cnt) (hC_ld : 0 < C_ld)
    (hinv_δ : 1 / δ ≤ 2 * (C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4)) + 2)) {sgn_T : ℝ} (hsgn : |sgn_T| = T)
    (Z_ball : Finset ℂ) (hZ_dist : ∀ ρ ∈ Z_ball, ∀ z : ℂ, |z.im| = T → δ ≤ ‖z - ρ‖)
    (hZ_cnt : ∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℝ) ≤ C_cnt * Real.log ((N : ℝ) * (|sgn_T| + 4)))
    (hZ_ld : ∀ z ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * (sgn_T : ℂ)) (σ + 1 / 2), (∀ ρ ∈ Z_ball, z ≠ ρ) →
      ‖logDeriv F z - ∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ C_ld * Real.log ((N : ℝ) * (|sgn_T| + 4)))
    {u : ℝ} (hu_lo : 1 / 2 ≤ u) (hu_hi : u ≤ σ) :
    ‖logDeriv F ((u : ℂ) + (sgn_T : ℂ) * Complex.I)‖ ≤ (2 * C_ld + 4 * C_cnt * (C₁ + 2)) * (Real.log ((N : ℝ) * ((n : ℝ) + 4))) ^ 2 := by
  set z : ℂ := (u : ℂ) + (sgn_T : ℂ) * Complex.I
  have hz_cb : z ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * (sgn_T : ℂ)) (σ + 1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show z - (((σ + 1 : ℝ) : ℂ) + Complex.I * (sgn_T : ℂ)) = ((u - (σ + 1) : ℝ) : ℂ) by dsimp only [z]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
  have hz_ne : ∀ ρ ∈ Z_ball, z ≠ ρ := fun ρ hρ h => by have := hZ_dist ρ hρ z (by simpa [z] using hsgn); rw [h, sub_self, norm_zero] at this; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have h1_lt_log4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) * ((n : ℝ) + 4)) :=
    h1_lt_log4.trans (Real.log_le_log (by norm_num) (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]))
  have hlog_cmp : Real.log ((N : ℝ) * (|sgn_T| + 4)) ≤ 2 * Real.log ((N : ℝ) * ((n : ℝ) + 4)) := by
    rw [show 2 * Real.log ((N : ℝ) * ((n : ℝ) + 4)) = Real.log (((N : ℝ) * ((n : ℝ) + 4)) ^ 2) by rw [Real.log_pow]; ring]
    exact Real.log_le_log (by positivity) ((mul_le_mul (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2)
      (by rw [hsgn]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity] : |sgn_T| + 4 ≤ ((n : ℝ) + 4) ^ 2) (by positivity) (by positivity)).trans_eq (mul_pow (N : ℝ) ((n : ℝ) + 4) 2).symm)
  have hterm : ∀ ρ ∈ Z_ball, ‖((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ ((analyticOrderAt F ρ).toNat : ℝ) * (1 / δ) := fun ρ hρ => by
    rw [norm_mul, Complex.norm_natCast, norm_inv, inv_eq_one_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one hδ (hZ_dist ρ hρ z (by simpa [z] using hsgn))) (Nat.cast_nonneg _)
  have hsum_le : ‖∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ (C_cnt * Real.log ((N : ℝ) * (|sgn_T| + 4))) * (1 / δ) :=
    (norm_sum_le Z_ball _).trans ((Finset.sum_le_sum hterm).trans (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hZ_cnt (by positivity)))
  have htri : ‖logDeriv F z‖ ≤ ‖logDeriv F z - ∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹‖ + ‖∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹‖ := by
    simpa [sub_add_cancel] using norm_add_le (logDeriv F z - ∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹) (∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹)
  have h1 : ‖logDeriv F z‖ ≤ C_ld * (2 * Real.log ((N : ℝ) * ((n : ℝ) + 4))) + C_cnt * (2 * Real.log ((N : ℝ) * ((n : ℝ) + 4))) * (2 * ((C₁ + 2) * Real.log ((N : ℝ) * ((n : ℝ) + 4)))) :=
    htri.trans (add_le_add ((hZ_ld z hz_cb hz_ne).trans (mul_le_mul_of_nonneg_left hlog_cmp hC_ld.le))
      (hsum_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlog_cmp hC_cnt.le) (hinv_δ.trans (by nlinarith)) (by positivity) (by positivity))))
  have hL_le_sq : Real.log ((N : ℝ) * ((n : ℝ) + 4)) ≤ (Real.log ((N : ℝ) * ((n : ℝ) + 4))) ^ 2 := by nlinarith [hlog_ge1]
  nlinarith [h1, hL_le_sq, hC_ld, hC_cnt]

theorem completedLFunction_good_height_and_horiz_bound {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {σ : ℝ} (hσ : 1 < σ) :
    ∃ Z_layer : ℕ → Finset ℂ, ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ n : ℕ, (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ DirichletCharacter.completedLFunction χ ρ = 0 ∧ 1 ≤ (analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat) ∧
        (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → DirichletCharacter.completedLFunction χ ρ = 0 → ρ ∈ Z_layer n) ∧
        (∑ ρ ∈ Z_layer n, ((analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4)))) ∧
      ∃ T : ℕ → ℝ, ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ T n < (n : ℝ) + 1 ∧
        (∀ z ∈ Set.Icc (1 - σ) σ ×ℂ Set.Icc (-(T n)) (T n), (z.re = 1 - σ ∨ z.re = σ ∨ z.im = -(T n) ∨ z.im = T n) → DirichletCharacter.completedLFunction χ z ≠ 0) ∧
        ∀ u ∈ Set.Icc (1 - σ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ‖logDeriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤
            C₂ * (Real.log ((N : ℝ) * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1)) := by
  have hχ_ne1 : χ ≠ 1 := fun h => by rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have hχi_ne1 : χ⁻¹ ≠ 1 := fun h => hχ_ne1 (by simpa using congrArg Inv.inv h)
  obtain ⟨Z_layer, C₁, hC₁, hLayer⟩ := completedLFunction_unitStrip_zeroLayer hN2 h_prim
  obtain ⟨T, δ, hgood⟩ := good_height_seq_of_zeroLayer N hσ (fun n => ⟨fun ρ hρ => ((hLayer n).1 ρ hρ).2.2.2.2.2, (hLayer n).2.1, (hLayer n).2.2⟩) (fun _ => completedLFunction_zero_re_mem_Ioo hN2 h_prim)
  obtain ⟨C_ca, hC_ca, C_la, hC_la, hBa⟩ := dirichletL_ball_peeled hN2 hχ_ne1 hσ; obtain ⟨C_cb, hC_cb, C_lb, hC_lb, hBb⟩ := dirichletL_ball_peeled hN2 hχi_ne1 hσ
  obtain ⟨Cγa, hCγa, hγa⟩ := logDeriv_gammaFactor_strip_bound χ (b := σ) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith); obtain ⟨Cγb, hCγb, hγb⟩ := logDeriv_gammaFactor_strip_bound χ⁻¹ (b := σ) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
  set C₂ : ℝ := max (2 * C_la + 4 * C_ca * (C₁ + 2)) (2 * C_lb + 4 * C_cb * (C₁ + 2)) + ‖Complex.log (N : ℂ)‖ + 1; set C₃ : ℝ := max Cγa Cγb + 1
  refine ⟨Z_layer, C₁, C₂, C₃, hC₁, by positivity, by positivity, hLayer, T, fun n hn => ?_⟩
  obtain ⟨hδ_pos, hT_lo, hT_hi, hinv_δ, hdist_χ, hbdry⟩ := hgood n; have hT_pos : 0 < T n := lt_trans (by positivity) hT_lo
  have hdist_χi : ∀ ρ : ℂ, DirichletCharacter.completedLFunction χ⁻¹ ρ = 0 → ∀ z : ℂ, |z.im| = T n → δ n ≤ ‖z - ρ‖ := fun ρ hρ0 z hz => by
    have hΛ0 : DirichletCharacter.completedLFunction χ (1 - ρ) = 0 := by
      have hfe := h_prim.completedLFunction_one_sub ρ; rw [hρ0, mul_zero] at hfe; exact hfe
    have h1 := hdist_χ (1 - ρ) hΛ0 (1 - z) (by simpa [abs_neg] using hz)
    rw [show (1 - z) - (1 - ρ) = ρ - z by ring, norm_sub_rev] at h1; exact h1
  have hright : ∀ {ψ : DirichletCharacter ℂ N} {C_c C_l C_g : ℝ}, ψ ≠ 1 → 0 < C_c → 0 < C_l → 0 < C_g → (∀ ρ, DirichletCharacter.completedLFunction ψ ρ = 0 → ∀ z : ℂ, |z.im| = T n → δ n ≤ ‖z - ρ‖) →
      (∀ T' : ℝ, ∃ Z_ball : Finset ℂ, (∀ ρ ∈ Z_ball, ρ ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * (T' : ℂ)) (σ + 5 / 8) ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧ 1 ≤ (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat) ∧
        (∀ ρ ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * (T' : ℂ)) (σ + 5 / 8), DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_ball) ∧
        (∑ ρ ∈ Z_ball, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤ C_c * Real.log ((N : ℝ) * (|T'| + 4))) ∧
        ∀ z ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * (T' : ℂ)) (σ + 1 / 2), (∀ ρ ∈ Z_ball, z ≠ ρ) →
          ‖logDeriv (DirichletCharacter.LFunction ψ) z - ∑ ρ ∈ Z_ball, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ C_l * Real.log ((N : ℝ) * (|T'| + 4))) →
      (∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ σ → ‖logDeriv ψ.gammaFactor z‖ ≤ C_g * Real.exp (Real.pi * |z.im|)) →
      ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        ‖logDeriv (DirichletCharacter.completedLFunction ψ) ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤
          (2 * C_l + 4 * C_c * (C₁ + 2)) * (Real.log ((N : ℝ) * ((n : ℝ) + 4))) ^ 2 + C_g * Real.exp (Real.pi * ((n : ℝ) + 1)) := by
    intro ψ C_c C_l C_g hψ_ne1 hCc hCl hCg hdist_ψ hB hγ u hu sgn hsgn; set z : ℂ := (u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I
    have hz_im : |z.im| = T n := by rcases hsgn with rfl | rfl <;> simp [z, abs_neg, abs_of_pos hT_pos]
    have hz_re : 0 < z.re := by simp [z]; linarith [hu.1]
    have hL_ne0 : DirichletCharacter.LFunction ψ z ≠ 0 := fun hL0 => by
      have hgam_ne : ψ.gammaFactor z ≠ 0 := by
        rcases ψ.even_or_odd with he | ho
        · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hz_re
        · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
      have := hdist_ψ z (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inr (by linarith)), div_eq_zero_iff] at hL0; exact hL0.resolve_right hgam_ne) z hz_im; rw [sub_self, norm_zero] at this; linarith
    obtain ⟨Z_ball, hZp, _, hZc, hZld⟩ := hB (sgn * T n)
    have hL_bd := horiz_logDeriv_bound_of_ball N n (T := T n) hσ (by linarith) hδ_pos hC₁ hCc hCl hinv_δ (by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]) Z_ball (fun ρ hρ w hw => by
      have hcb : ‖ρ - (((σ + 1 : ℝ) : ℂ) + Complex.I * ((sgn * T n : ℝ) : ℂ))‖ ≤ σ + 5 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hZp ρ hρ).1
      have hre := abs_le.mp ((Complex.abs_re_le_norm (ρ - _)).trans hcb); simp at hre
      have hgam_ne : ψ.gammaFactor ρ ≠ 0 := by
        rcases ψ.even_or_odd with he | ho
        · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
        · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
      have hLρ := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ ρ (Or.inr (by linarith)); rw [(hZp ρ hρ).2.1] at hLρ
      exact hdist_ψ ρ ((div_eq_zero_iff.mp hLρ.symm).resolve_right hgam_ne) w hw) hZc hZld hu.1 hu.2
    have hγ_bd : ‖logDeriv ψ.gammaFactor z‖ ≤ C_g * Real.exp (Real.pi * ((n : ℝ) + 1)) :=
      (hγ z (by rw [show z.re = u by simp [z]]; exact hu.1) (by rw [show z.re = u by simp [z]]; exact hu.2)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [hz_im]; linarith) Real.pi_pos.le)) hCg.le)
    rw [logDeriv_completedLFunction_eq_LFunction_add_gammaFactor hψ_ne1 hz_re hL_ne0]; exact (norm_add_le _ _).trans (add_le_add hL_bd hγ_bd)
  refine ⟨by linarith, by linarith, hbdry, fun u hu sgn hsgn => ?_⟩
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) * ((n : ℝ) + 4)) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    have h1_lt_log4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact h1_lt_log4.trans (Real.log_le_log (by norm_num) (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]))
  rcases le_or_gt (1 / 2 : ℝ) u with hu_r | hu_l
  · have h1 := hright hχ_ne1 hC_ca hC_la hCγa hdist_χ hBa hγa u ⟨hu_r, hu.2⟩ sgn hsgn
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith [norm_nonneg (Complex.log (N : ℂ))])) (sq_nonneg _)) (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) (Real.exp_pos _).le))
  · set z : ℂ := (u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I
    have h1mz_eq : 1 - z = ((1 - u : ℝ) : ℂ) + (((-sgn) * T n : ℝ) : ℂ) * Complex.I := by dsimp only [z]; push_cast; ring
    have h1mz_nz : DirichletCharacter.completedLFunction χ⁻¹ (1 - z) ≠ 0 := fun h0 => by
      have := hdist_χi (1 - z) h0 (1 - z) (by rw [h1mz_eq]; rcases hsgn with rfl | rfl <;> simp [abs_neg, abs_of_pos hT_pos]); rw [sub_self, norm_zero] at this; linarith
    rw [show z = 1 - (1 - z) by ring, logDeriv_completedLFunction_one_sub hN2 h_prim h1mz_nz, norm_neg, h1mz_eq]
    have h1 := hright hχi_ne1 hC_cb hC_lb hCγb hdist_χi hBb hγb (1 - u) ⟨by linarith, by linarith [hu.1]⟩ (-sgn) (hsgn.elim (fun h => Or.inr (by simp [h])) (fun h => Or.inl (by simp [h])))
    have hlog_sq : 1 ≤ (Real.log ((N : ℝ) * ((n : ℝ) + 4))) ^ 2 := one_le_pow₀ hlog_ge1
    have hC2 : 2 * C_lb + 4 * C_cb * (C₁ + 2) + ‖Complex.log (N : ℂ)‖ ≤ C₂ := by dsimp only [C₂]; linarith [le_max_right (2 * C_la + 4 * C_ca * (C₁ + 2)) (2 * C_lb + 4 * C_cb * (C₁ + 2))]
    have hC3 : Cγb ≤ C₃ := by dsimp only [C₃]; linarith [le_max_right Cγa Cγb]
    exact (norm_add_le _ _).trans ((add_le_add h1 le_rfl).trans (by nlinarith [Real.exp_pos (Real.pi * ((n : ℝ) + 1)), norm_nonneg (Complex.log (N : ℂ))]))

theorem xiZeta_good_height_and_horiz_bound {σ : ℝ} (hσ : 1 < σ) :
    ∃ Z_layer : ℕ → Finset ℂ, ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ n : ℕ, (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ xiZeta ρ = 0 ∧ 1 ≤ (analyticOrderAt xiZeta ρ).toNat) ∧
        (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → xiZeta ρ = 0 → ρ ∈ Z_layer n) ∧
        (∑ ρ ∈ Z_layer n, ((analyticOrderAt xiZeta ρ).toNat : ℝ) ≤ C₁ * Real.log ((n : ℝ) + 4))) ∧
      ∃ T : ℕ → ℝ, ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ T n < (n : ℝ) + 1 ∧
        (∀ z ∈ Set.Icc (1 - σ) σ ×ℂ Set.Icc (-(T n)) (T n), (z.re = 1 - σ ∨ z.re = σ ∨ z.im = -(T n) ∨ z.im = T n) → xiZeta z ≠ 0) ∧
        ∀ u ∈ Set.Icc (1 - σ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ‖logDeriv completedRiemannZeta ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤
            C₂ * (Real.log ((n : ℝ) + 4)) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1)) := by
  obtain ⟨Z_layer, C₁, hC₁, hLayer⟩ := xiZeta_unitStrip_zeroLayer
  obtain ⟨T, δ, hgood⟩ := good_height_seq_of_zeroLayer 1 hσ (fun n => ⟨fun ρ hρ => ((hLayer n).1 ρ hρ).2.2.2.2.2, (hLayer n).2.1, by simpa using (hLayer n).2.2⟩) (fun _ => xiZeta_zero_re_mem_Ioo)
  obtain ⟨C_c, hC_c, C_l, hC_l, hB⟩ := zeta1_ball_peeled hσ; obtain ⟨CΓ, hCΓ, hΓ⟩ := logDeriv_gammaℝ_strip_bound (b := σ) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
  set C₂ : ℝ := (2 * C_l + 4 * C_c * (C₁ + 2)) + 1; set C₃ : ℝ := CΓ + 1
  refine ⟨Z_layer, C₁, C₂, C₃, hC₁, by positivity, by positivity, hLayer, T, fun n hn => ?_⟩
  obtain ⟨hδ_pos, hT_lo, hT_hi, hinv_δ, hdist_all, hbdry⟩ := hgood n; have hT_pos : 0 < T n := lt_trans (by positivity) hT_lo
  have hTn2 : 2 ≤ T n := by have h2n : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
  have hright : ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖logDeriv completedRiemannZeta ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤ C₂ * (Real.log ((n : ℝ) + 4)) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1)) := by
    intro u hu sgn hsgn; set z : ℂ := (u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I
    have hz_im : |z.im| = T n := by rcases hsgn with rfl | rfl <;> simp [z, abs_neg, abs_of_pos hT_pos]
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at hz_im; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at hz_im; linarith
    have hxi_ne0 : xiZeta z ≠ 0 := fun h0 => by have := hdist_all z h0 z hz_im; rw [sub_self, norm_zero] at this; linarith
    have hζ_ne0 : riemannZeta z ≠ 0 := fun h0 => hxi_ne0 (by
      have hcrz0 : completedRiemannZeta z = 0 := by rw [riemannZeta_def_of_ne_zero hz0, div_eq_zero_iff] at h0; exact h0.resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z]; linarith [hu.1]))
      rw [xiZeta_eq_mul_completedRiemannZeta hz0 hz1, hcrz0, mul_zero])
    have hζ₁_ne0 : riemannZeta₁ z ≠ 0 := fun h0 => hζ_ne0 (by rw [riemannZeta_eq_inv_sub_mul hz1, h0, mul_zero])
    have hld_ζ : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
      have hev : riemannZeta =ᶠ[𝓝 z] fun w => (w - 1)⁻¹ * riemannZeta₁ w := Filter.eventually_of_mem (isOpen_ne.mem_nhds hz1) fun _ hw => riemannZeta_eq_inv_sub_mul hw
      have hinv_ld : logDeriv (fun w => (w - 1)⁻¹) z = -(z - 1)⁻¹ := by
        have hd := ((hasDerivAt_id' z).sub_const 1).inv (sub_ne_zero.mpr hz1)
        rw [logDeriv_apply, show (fun w : ℂ => (w - 1)⁻¹) = (fun x => x - 1)⁻¹ from rfl, hd.deriv]
        field_simp [sub_ne_zero.mpr hz1]
      have hfa : (fun w : ℂ => (w - 1)⁻¹) z ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz1)
      have hfd : DifferentiableAt ℂ (fun w : ℂ => (w - 1)⁻¹) z := (differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hz1)
      rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_fun_mul z hfa hζ₁_ne0 hfd (riemannZeta₁_analyticOnNhd_univ z trivial).differentiableAt, hinv_ld]
    obtain ⟨Z_ball, hZp, _, hZc, hZld⟩ := hB (sgn * T n)
    have hZc' : ∑ ρ ∈ Z_ball, ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) ≤ C_c * Real.log (((1 : ℕ) : ℝ) * (|sgn * T n| + 4)) := by simpa only [Nat.cast_one, one_mul] using hZc
    have hZld' : ∀ w ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * ((sgn * T n : ℝ) : ℂ)) (σ + 1 / 2), (∀ ρ ∈ Z_ball, w ≠ ρ) →
        ‖logDeriv riemannZeta₁ w - ∑ ρ ∈ Z_ball, ((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) * (w - ρ)⁻¹‖ ≤ C_l * Real.log (((1 : ℕ) : ℝ) * (|sgn * T n| + 4)) := by simpa only [Nat.cast_one, one_mul] using hZld
    have hsgn_abs : |sgn * T n| = T n := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hζ₁_bd := horiz_logDeriv_bound_of_ball 1 n (T := T n) (sgn_T := sgn * T n) hσ (by linarith) hδ_pos hC₁ hC_c hC_l hinv_δ hsgn_abs Z_ball (fun ρ hρ w hw => by
      have hcb : ‖ρ - (((σ + 1 : ℝ) : ℂ) + Complex.I * ((sgn * T n : ℝ) : ℂ))‖ ≤ σ + 5 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hZp ρ hρ).1
      have hre := abs_le.mp ((Complex.abs_re_le_norm (ρ - _)).trans hcb); simp at hre
      have hre_pos : 0 < ρ.re := by linarith
      exact hdist_all ρ (by rw [xiZeta_eq_mul_zeta1_of_re_pos hre_pos, (hZp ρ hρ).2.1, mul_zero]) w hw) hZc' hZld' hu.1 hu.2
    simp only [Nat.cast_one, one_mul] at hζ₁_bd
    have hzm1_le : ‖-(z - 1)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))]; exact le_trans (by linarith : 1 ≤ T n) (hz_im ▸ (by simpa using Complex.abs_im_le_norm (z - 1)))
    have h1_lt_log4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hlog_ge1 : 1 ≤ (Real.log ((n : ℝ) + 4)) ^ 2 := one_le_pow₀ (h1_lt_log4.trans (Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])))
    have hΓ_bd : ‖logDeriv Complex.Gammaℝ z‖ ≤ CΓ * Real.exp (Real.pi * ((n : ℝ) + 1)) :=
      (hΓ z (by rw [show z.re = u by simp [z]]; exact hu.1) (by rw [show z.re = u by simp [z]]; exact hu.2)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [hz_im]; linarith) Real.pi_pos.le)) hCΓ.le)
    rw [logDeriv_completedRiemannZeta_eq_zeta_add_gamma (by simp [z]; linarith [hu.1]) hz1 hζ_ne0, hld_ζ]
    calc ‖-(z - 1)⁻¹ + logDeriv riemannZeta₁ z + logDeriv Complex.Gammaℝ z‖ ≤ ‖-(z - 1)⁻¹‖ + ‖logDeriv riemannZeta₁ z‖ + ‖logDeriv Complex.Gammaℝ z‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + (2 * C_l + 4 * C_c * (C₁ + 2)) * (Real.log ((n : ℝ) + 4)) ^ 2 + CΓ * Real.exp (Real.pi * ((n : ℝ) + 1)) := add_le_add (add_le_add hzm1_le hζ₁_bd) hΓ_bd
      _ ≤ C₂ * (Real.log ((n : ℝ) + 4)) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1)) := by dsimp only [C₂, C₃]; nlinarith [Real.exp_pos (Real.pi * ((n : ℝ) + 1))]
  refine ⟨by linarith, by linarith, hbdry, fun u hu sgn hsgn => ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) u with hu_r | hu_l
  · exact hright u ⟨hu_r, hu.2⟩ sgn hsgn
  · set z : ℂ := (u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I
    have h1mz_eq : 1 - z = ((1 - u : ℝ) : ℂ) + (((-sgn) * T n : ℝ) : ℂ) * Complex.I := by dsimp only [z]; push_cast; ring
    have h1mz_im : |(1 - z).im| = T n := by rw [h1mz_eq]; rcases hsgn with rfl | rfl <;> simp [abs_neg, abs_of_pos hT_pos]
    have h10 : 1 - z ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at h1mz_im; linarith
    have h11 : 1 - z ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at h1mz_im; linarith
    have h1nz : completedRiemannZeta (1 - z) ≠ 0 := fun h0 => by
      have := hdist_all (1 - z) (by rw [xiZeta_eq_mul_completedRiemannZeta h10 h11, h0, mul_zero]) (1 - z) h1mz_im; rw [sub_self, norm_zero] at this; linarith
    rw [show z = 1 - (1 - z) by ring, logDeriv_completedRiemannZeta_one_sub h10 h11 h1nz, norm_neg, h1mz_eq]
    exact hright (1 - u) ⟨by linarith, by linarith [hu.1]⟩ (-sgn) (hsgn.elim (fun h => Or.inr (by simp [h])) (fun h => Or.inl (by simp [h])))

-- SECTION 1: HORIZONTAL CAP DECAY & SUMMABILITY OF GAUSSIAN LAYER BOUNDS

private lemma exp_sub_sq_le_geom {α : ℝ} (hα : 0 < α) (M t₀ : ℝ) :
    ∃ K > 0, ∀ n : ℕ, Real.exp (M * (n : ℝ) - ((n : ℝ) - |t₀|) ^ 2 / (2 * α)) ≤ K * ((Real.exp 1)⁻¹) ^ n := by
  set C₀ : ℝ := |t₀| * (M + 1) + α * (M + 1) ^ 2 / 2
  refine ⟨Real.exp C₀, Real.exp_pos _, fun n => ?_⟩
  have hsq : 0 ≤ ((n : ℝ) - |t₀| - α * (M + 1)) ^ 2 := sq_nonneg _
  have hbound : (M + 1) * (n : ℝ) - ((n : ℝ) - |t₀|) ^ 2 / (2 * α) ≤ C₀ := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * α)]; dsimp only [C₀]; nlinarith
  calc Real.exp (M * (n : ℝ) - ((n : ℝ) - |t₀|) ^ 2 / (2 * α)) = Real.exp (((M + 1) * (n : ℝ) - ((n : ℝ) - |t₀|) ^ 2 / (2 * α)) - (n : ℝ)) := by ring_nf
    _ ≤ Real.exp (C₀ - (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp C₀ * ((Real.exp 1)⁻¹) ^ n := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_natCast_mul, inv_pow]

theorem tendsto_logSq_add_exp_mul_gauss_zero {α : ℝ} (hα : 0 < α) (c₁ c₂ N_r t₀ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hN : 1 ≤ N_r) :
    Tendsto (fun n : ℕ => (c₁ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + c₂ * Real.exp (Real.pi * ((n : ℝ) + 1))) *
      Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α))) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := exp_sub_sq_le_geom hα (Real.pi + 1) t₀
  set A : ℝ := c₁ * (2 * (Real.log N_r) ^ 2 + 2 * (4 * Real.exp 4)) + c₂ * Real.exp Real.pi + 1
  have hA : 0 < A := by positivity
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one))).const_mul (A * K))
  have hlog2 : (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 ≤ (2 * (Real.log N_r) ^ 2 + 2 * (4 * Real.exp 4)) * Real.exp (Real.pi * (n : ℝ)) := by
    rw [Real.log_mul (by linarith) (by positivity)]
    have h1 := log_abs_add_four_pow_le_exp 2 (n : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg n), show max ((2 : ℕ) : ℝ) 1 = 2 by norm_num] at h1
    have hsq : (Real.log N_r + Real.log ((n : ℝ) + 4)) ^ 2 ≤ 2 * (Real.log N_r) ^ 2 + 2 * (Real.log ((n : ℝ) + 4)) ^ 2 := by nlinarith [sq_nonneg (Real.log N_r - Real.log ((n : ℝ) + 4))]
    have hexp : Real.exp (n : ℝ) ≤ Real.exp (Real.pi * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n])
    have h1e : 1 ≤ Real.exp (Real.pi * (n : ℝ)) := Real.one_le_exp (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
    nlinarith [sq_nonneg (Real.log N_r), Real.exp_pos 4]
  have hfac : c₁ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + c₂ * Real.exp (Real.pi * ((n : ℝ) + 1)) ≤ A * Real.exp ((Real.pi + 1) * (n : ℝ)) := by
    have heq1 : Real.exp (Real.pi * ((n : ℝ) + 1)) = Real.exp Real.pi * Real.exp (Real.pi * (n : ℝ)) := by rw [mul_add, mul_one, Real.exp_add]; ring
    have heq2 : Real.exp (Real.pi * (n : ℝ)) ≤ Real.exp ((Real.pi + 1) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog2' : (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 ≤ (2 * (Real.log N_r) ^ 2 + 2 * (4 * Real.exp 4)) * Real.exp ((Real.pi + 1) * (n : ℝ)) :=
      hlog2.trans (mul_le_mul_of_nonneg_left heq2 (by positivity))
    have hterm1 : c₁ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 ≤ c₁ * (2 * (Real.log N_r) ^ 2 + 2 * (4 * Real.exp 4)) * Real.exp ((Real.pi + 1) * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hlog2' hc₁).trans_eq (by ring)
    have hterm2 : c₂ * Real.exp (Real.pi * ((n : ℝ) + 1)) ≤ c₂ * Real.exp Real.pi * Real.exp ((Real.pi + 1) * (n : ℝ)) := by
      rw [heq1]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heq2 (Real.exp_pos Real.pi).le) hc₂).trans_eq (by ring)
    dsimp only [A]; linarith [Real.exp_pos ((Real.pi + 1) * (n : ℝ))]
  calc (c₁ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + c₂ * Real.exp (Real.pi * ((n : ℝ) + 1))) * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α))
      ≤ A * Real.exp ((Real.pi + 1) * (n : ℝ) - ((n : ℝ) - |t₀|) ^ 2 / (2 * α)) :=
          (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    _ ≤ A * K * ((Real.exp 1)⁻¹) ^ n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK n) hA.le

theorem summable_log_mul_gauss_nat {α : ℝ} (hα : 0 < α) (C N_r t₀ : ℝ) (hC : 0 ≤ C) (hN : 1 ≤ N_r) :
    Summable (fun n : ℕ => C * Real.log (N_r * ((n : ℝ) + 4)) * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α))) := by
  obtain ⟨K, _, hK⟩ := exp_sub_sq_le_geom hα 1 t₀
  set A : ℝ := C * (Real.log N_r + Real.exp 4) + 1
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg hC (add_nonneg (Real.log_nonneg hN) (Real.exp_pos 4).le)) zero_le_one
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg hC (Real.log_nonneg (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]))) (Real.exp_pos _).le) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one))).mul_left (A * K))
  have h1 := log_abs_add_four_pow_le_exp 1 (n : ℝ); rw [pow_one, pow_one, Nat.cast_one, max_self, one_mul, abs_of_nonneg (Nat.cast_nonneg n)] at h1
  have hlog_le : C * Real.log (N_r * ((n : ℝ) + 4)) ≤ A * Real.exp (1 * (n : ℝ)) := by
    rw [Real.log_mul (by linarith) (by positivity), one_mul]
    have h1e : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
    have ht1 : C * Real.log N_r ≤ C * Real.log N_r * Real.exp (n : ℝ) := le_mul_of_one_le_right (mul_nonneg hC (Real.log_nonneg hN)) h1e
    have ht2 : C * Real.log ((n : ℝ) + 4) ≤ C * Real.exp 4 * Real.exp (n : ℝ) := by nlinarith [h1, hC]
    dsimp only [A]; linarith [Real.exp_pos (n : ℝ)]
  calc C * Real.log (N_r * ((n : ℝ) + 4)) * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α))
      ≤ A * Real.exp (1 * (n : ℝ) - ((n : ℝ) - |t₀|) ^ 2 / (2 * α)) :=
          (mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    _ ≤ A * K * ((Real.exp 1)⁻¹) ^ n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK n) hA_nn

private lemma horizTerm_tendsto_zero_of_bound (Λ : ℂ → ℂ) {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    {σ C₂ C₃ N_r : ℝ} (hσ : 1 < σ) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hN : 1 ≤ N_r) (T : ℕ → ℝ)
    (hT : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ ∀ u ∈ Set.Icc (1 - σ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖logDeriv Λ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤ C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) :
    let Φ := gaussianToeplitzWeilKernel S α t₀ x c
    Tendsto (fun n : ℕ => (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
       (∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))))) atTop (𝓝 0) := by
  dsimp only; set Φ := gaussianToeplitzWeilKernel S α t₀ x c
  obtain ⟨C_strip, hCs_pos, hCs⟩ := gaussianToeplitzWeilKernel_strip_norm_le S hα (by linarith : 0 ≤ σ - 1 / 2) t₀ x c
  set M_pre : ℝ := (1 / Real.pi) * C_strip * (2 * σ - 1)
  have hM_nn : 0 ≤ M_pre := mul_nonneg (mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) hCs_pos.le) (by linarith)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_logSq_add_exp_mul_gauss_zero hα C₂ C₃ N_r t₀ hC₂.le hC₃.le hN).const_mul M_pre) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 2 (Nat.ceil |t₀| + 1))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn; obtain ⟨hT_gt, hbd⟩ := hT n hn2
  have hn_t0 : |t₀| ≤ (n : ℝ) := (Nat.le_ceil |t₀|).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 2 _) hn))
  have hEdge : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))‖ ≤
        (C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) * C_strip * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) * (2 * σ - 1) := by
    intro sgn hsgn
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - σ) (b := σ) (C := (C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) * C_strip * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)))
      (f := fun u : ℝ => logDeriv Λ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) fun u hu => by
      rw [Set.uIoc_of_le (by linarith)] at hu; have huIcc : u ∈ Set.Icc (1 - σ) σ := ⟨hu.1.le, hu.2⟩
      have hre_le : |((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)).re| ≤ σ - 1 / 2 := by
        have hre_eq : ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)).re = u - 1 / 2 := by simp
        rw [hre_eq]; exact abs_le.mpr ⟨by linarith [huIcc.1], by linarith [huIcc.2]⟩
      have him_eq : ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)).im = sgn * T n := by simp
      have hsq_ge : ((n : ℝ) - |t₀|) ^ 2 ≤ (sgn * T n - t₀) ^ 2 := by
        have habs : (n : ℝ) - |t₀| ≤ |sgn * T n - t₀| := by
          have ht := abs_sub_abs_le_abs_sub (sgn * T n) t₀
          have hsgn_abs : |sgn| = 1 := hsgn.elim (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
          rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (lt_trans (by positivity) hT_gt)] at ht; linarith
        rw [← sq_abs (sgn * T n - t₀)]; exact pow_le_pow_left₀ (by linarith) habs 2
      have hexp_le : Real.exp (-((sgn * T n - t₀) ^ 2) / (2 * α)) ≤ Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (by positivity))
      have hΦ_bd : ‖Φ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))‖ ≤ C_strip * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) :=
        (hCs _ hre_le).trans (by rw [him_eq]; exact mul_le_mul_of_nonneg_left hexp_le hCs_pos.le)
      rw [norm_mul]; exact (mul_le_mul (hbd u huIcc sgn hsgn) hΦ_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact hnorm_le.trans_eq (by rw [show σ - (1 - σ) = 2 * σ - 1 by ring, abs_of_pos (by linarith : 0 < 2 * σ - 1)])
  have hpi_n : ‖1 / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsub := norm_sub_le (∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))
    (∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))
  have hm1 := hEdge (-1) (Or.inr rfl); simp only [neg_one_mul] at hm1
  have hp1 := hEdge 1 (Or.inl rfl); simp only [one_mul] at hp1
  rw [norm_mul, hpi_n]; calc (1 / (2 * Real.pi)) * ‖_‖ ≤ (1 / (2 * Real.pi)) * (2 * ((C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) * C_strip * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) * (2 * σ - 1))) :=
        mul_le_mul_of_nonneg_left (hsub.trans (by linarith)) (one_div_nonneg.mpr (by positivity))
    _ = M_pre * ((C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α))) := by dsimp only [M_pre]; field_simp [Real.pi_pos.ne']

-- SECTION 2: VERTICAL INTEGRALS & COUNTABLE LAYER-ENUMERATED ZERO SUM CONVERGENCE

noncomputable def layerEnumRho (Z_layer : ℕ → Finset ℂ) (k : ℕ) : ℂ :=
  let p := Nat.unpair k; let L := (Z_layer p.1).toList
  if h : p.2 < L.length then L[p.2] else (1 / 2 : ℂ)

noncomputable def layerEnumMult (Z_layer : ℕ → Finset ℂ) (Λ : ℂ → ℂ) (k : ℕ) : ℕ :=
  let p := Nat.unpair k; let L := (Z_layer p.1).toList
  if h : p.2 < L.length then (analyticOrderAt Λ L[p.2]).toNat else 0

private lemma layer_row_sum_eq (Z_layer : ℕ → Finset ℂ) (Λ : ℂ → ℂ) (n : ℕ) (g : ℂ → ℝ) :
    (Summable fun j : ℕ => (layerEnumMult Z_layer Λ (Nat.pair n j) : ℝ) * g (layerEnumRho Z_layer (Nat.pair n j))) ∧
    ∑' j : ℕ, (layerEnumMult Z_layer Λ (Nat.pair n j) : ℝ) * g (layerEnumRho Z_layer (Nat.pair n j)) =
      ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * g z := by
  set L := (Z_layer n).toList
  have hzero : ∀ j ∉ Finset.range L.length, (layerEnumMult Z_layer Λ (Nat.pair n j) : ℝ) * g (layerEnumRho Z_layer (Nat.pair n j)) = 0 := fun j hj => by
    rw [Finset.mem_range, not_lt] at hj; dsimp only [layerEnumMult]; rw [Nat.unpair_pair]
    split_ifs with hlt
    · exact False.elim ((not_lt.mpr hj) hlt)
    · simp
  refine ⟨summable_of_ne_finset_zero hzero, (tsum_eq_sum hzero).trans ?_⟩
  refine Finset.sum_bij (fun j hj => L[j]'(Finset.mem_range.mp hj))
    (fun j hj => Finset.mem_toList.mp (List.getElem_mem _))
    (fun j₁ _ j₂ _ heq => (Finset.nodup_toList (Z_layer n)).getElem_inj_iff.mp heq)
    (fun z hz => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hz); exact ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    (fun j hj => by
      dsimp only [layerEnumMult, layerEnumRho]; simp only [Nat.unpair_pair]
      have hjt : j < (Z_layer n).toList.length := Finset.mem_range.mp hj
      simp only [hjt, ↓reduceDIte]; rfl)

private lemma layerEnum_zeroSum_tendsto {N : ℕ} [NeZero N] (Λ : ℂ → ℂ) (Z_layer : ℕ → Finset ℂ) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hLayer : ∀ n : ℕ, (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ Λ ρ = 0 ∧ 1 ≤ (analyticOrderAt Λ ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → Λ ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt Λ ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4))))
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ T n < (n : ℝ) + 1)
    (Z_rect : ℕ → Finset ℂ) (hZp : ∀ n : ℕ, 2 ≤ n → ∀ ρ ∈ Z_rect n, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T n ∧ Λ ρ = 0)
    (hZm : ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im| < T n → Λ ρ = 0 → ρ ∈ Z_rect n) :
    let Φ := gaussianToeplitzWeilKernel S α t₀ x c
    let ρ := layerEnumRho Z_layer; let m := layerEnumMult Z_layer Λ
    Summable (fun k : ℕ => (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re) ∧
    Tendsto (fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re)
      atTop (𝓝 (∑' k : ℕ, (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re)) := by
  dsimp only; set Φ := gaussianToeplitzWeilKernel S α t₀ x c; set ρ := layerEnumRho Z_layer; set m := layerEnumMult Z_layer Λ
  obtain ⟨C_strip, hCs_pos, hCs⟩ := gaussianToeplitzWeilKernel_strip_norm_le S hα (by norm_num : (0 : ℝ) ≤ 1 / 2) t₀ x c
  set K₀ : ℕ := Nat.ceil |t₀|; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hrow_abs : ∀ n : ℕ, (Summable fun j : ℕ => |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re|) ∧
      ∑' j : ℕ, |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| = ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * |(Φ (z - (1 / 2 : ℂ))).re| := fun n => by
    have hr := layer_row_sum_eq Z_layer Λ n (fun z => |(Φ (z - (1 / 2 : ℂ))).re|)
    have hpt : ∀ j : ℕ, (m (Nat.pair n j) : ℝ) * |(Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| =
        |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| := fun j =>
      (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] :
        |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| =
          (m (Nat.pair n j) : ℝ) * |(Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re|).symm
    exact ⟨hr.1.congr hpt, hr.2.symm ▸ tsum_congr fun j => (hpt j).symm⟩
  have hlayer_bd : ∀ n : ℕ, K₀ ≤ n →
      ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * |(Φ (z - (1 / 2 : ℂ))).re| ≤
        (C₁ * C_strip) * Real.log ((N : ℝ) * ((n : ℝ) + 4)) * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) := fun n hn => by
    have hn_t0 : |t₀| ≤ (n : ℝ) := (Nat.le_ceil |t₀|).trans (by exact_mod_cast hn)
    refine (Finset.sum_le_sum (g := fun z => ((analyticOrderAt Λ z).toNat : ℝ) * (C_strip * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)))) fun z hz => ?_).trans ?_
    · have hzp := (hLayer n).1 z hz
      have hre : |(z - (1 / 2 : ℂ)).re| ≤ 1 / 2 := by
        have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        rw [Complex.sub_re, h12]; exact abs_le.mpr ⟨by linarith [hzp.1], by linarith [hzp.2.1]⟩
      have hsq : ((n : ℝ) - |t₀|) ^ 2 ≤ ((z - (1 / 2 : ℂ)).im - t₀) ^ 2 := by
        rw [show (z - (1 / 2 : ℂ)).im = z.im by simp, ← sq_abs (z.im - t₀)]
        exact pow_le_pow_left₀ (by linarith) (by have := abs_sub_abs_le_abs_sub z.im t₀; linarith [hzp.2.2.1]) 2
      have hΦ_le : |(Φ (z - (1 / 2 : ℂ))).re| ≤ C_strip * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) :=
        (Complex.abs_re_le_norm _).trans ((hCs _ hre).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))) hCs_pos.le))
      exact mul_le_mul_of_nonneg_left hΦ_le (Nat.cast_nonneg _)
    · rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (hLayer n).2.2 (by positivity)).trans_eq (by ring)
  have hrow_sum_abs : Summable fun n : ℕ => ∑' j : ℕ, |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| :=
    (summable_nat_add_iff K₀).mp ((summable_log_mul_gauss_nat hα (C₁ * C_strip) (N : ℝ) t₀ (by positivity) hN1).comp_injective (add_left_injective K₀) |>.of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun n => (hrow_abs (n + K₀)).2.symm ▸ hlayer_bd (n + K₀) (Nat.le_add_left K₀ n))
  have hpair_abs : Summable fun p : ℕ × ℕ => |(m (Nat.pair p.1 p.2) : ℝ) * (Φ (ρ (Nat.pair p.1 p.2) - (1 / 2 : ℂ))).re| :=
    (summable_prod_of_nonneg fun _ => abs_nonneg _).mpr ⟨fun n => (hrow_abs n).1, hrow_sum_abs⟩
  have hsum_main : Summable (fun k : ℕ => (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re) :=
    (Equiv.summable_iff Nat.pairEquiv).mp (show Summable ((fun k : ℕ => (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re) ∘ Nat.pairEquiv) from hpair_abs.of_abs)
  have hrow_sum : Summable fun n : ℕ => ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * (Φ (z - (1 / 2 : ℂ))).re := by
    have h1 := hrow_sum_abs.congr fun n => (hrow_abs n).2
    exact h1.of_norm_bounded_eventually (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]))
  have htsum_eq : ∑' k : ℕ, (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re = ∑' n : ℕ, ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * (Φ (z - (1 / 2 : ℂ))).re := by
    let f_k : ℕ → ℝ := fun k => (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re
    have hprod_sum : Summable (fun p : ℕ × ℕ => f_k (Nat.pair p.1 p.2)) := hpair_abs.of_abs
    have h1 : ∑' k : ℕ, f_k k = ∑' p : ℕ × ℕ, f_k (Nat.pair p.1 p.2) := (Nat.pairEquiv.tsum_eq f_k).symm
    have h2 : ∑' p : ℕ × ℕ, f_k (Nat.pair p.1 p.2) = ∑' n : ℕ, ∑' j : ℕ, f_k (Nat.pair n j) :=
      hprod_sum.tsum_prod' fun n => (layer_row_sum_eq Z_layer Λ n (fun z => (Φ (z - (1 / 2 : ℂ))).re)).1
    exact h1.trans (h2.trans (tsum_congr fun n => (layer_row_sum_eq Z_layer Λ n (fun z => (Φ (z - (1 / 2 : ℂ))).re)).2))
  refine ⟨hsum_main, ?_⟩
  set g : ℂ → ℝ := fun z => ((analyticOrderAt Λ z).toNat : ℝ) * (Φ (z - (1 / 2 : ℂ))).re
  set S_part : ℕ → Finset ℂ := fun M => (Finset.range M).biUnion Z_layer
  have hdisj : Pairwise (fun i j => Disjoint (Z_layer i) (Z_layer j)) := fun i j hij => Finset.disjoint_left.mpr fun z hzi hzj => by
    have hi := (hLayer i).1 z hzi; have hj := (hLayer j).1 z hzj; rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      linarith
  have hS_part_sum : ∀ M : ℕ, ∑ z ∈ S_part M, g z = ∑ j ∈ Finset.range M, ∑ z ∈ Z_layer j, g z := fun M =>
    Finset.sum_biUnion fun i _ j _ hij => hdisj hij
  have hZ_rect_eq : ∀ n : ℕ, (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re = ∑ z ∈ Z_rect n, g z := fun n => by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun z _ => by dsimp only [g]; simp [Complex.mul_re]
  have h_diff_to_0 : Tendsto (fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re - ∑ j ∈ Finset.range n, ∑ z ∈ Z_layer j, g z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hrow_sum_abs.congr fun n => (hrow_abs n).2).tendsto_atTop_zero
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn; obtain ⟨hT_gt, hT_lt⟩ := hT n hn
    have hsub1 : S_part n ⊆ Z_rect n := fun z hz => by
      obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hz; have hzp := (hLayer j).1 z hzj
      have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      exact hZm n hn z hzp.1 hzp.2.1 (by linarith) hzp.2.2.2.2.1
    have hsub2 : Z_rect n ⊆ S_part (n + 1) := fun z hz => by
      obtain ⟨h0, h1, him, hΛ0⟩ := hZp n hn z hz
      exact Finset.mem_biUnion.mpr ⟨Nat.floor |z.im|, Finset.mem_range.mpr (by exact_mod_cast (by linarith [Nat.floor_le (abs_nonneg z.im)] : (Nat.floor |z.im| : ℝ) < (n : ℝ) + 1)),
        (hLayer _).2.1 z h0 h1 (Nat.floor_le (abs_nonneg z.im)) (Nat.lt_floor_add_one _) hΛ0⟩
    rw [hZ_rect_eq n, ← hS_part_sum n, ← Finset.sum_sdiff hsub1, add_sub_cancel_right]
    refine (norm_sum_le (Z_rect n \ S_part n) g).trans ((Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
      obtain ⟨hz2, hnz1⟩ := Finset.mem_sdiff.mp hz; rcases Finset.mem_biUnion.mp (hsub2 hz2) with ⟨j, hj, hzj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
      · exact False.elim (hnz1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hlt, hzj⟩))
      · exact hzj) fun _ _ _ => norm_nonneg _).trans_eq (Finset.sum_congr rfl fun z _ => by simp [g, Real.norm_eq_abs]))
  have h_id : (fun n : ℕ => ((∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re -
      ∑ j ∈ Finset.range n, ∑ z ∈ Z_layer j, g z) + ∑ j ∈ Finset.range n, ∑ z ∈ Z_layer j, g z) =
      fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re :=
    funext fun _ => sub_add_cancel _ _
  have h_lim_eq : 0 + ∑' j : ℕ, ∑ z ∈ Z_layer j, g z = ∑' k : ℕ, (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re := by
    rw [zero_add, ← htsum_eq]
  exact h_lim_eq ▸ h_id ▸ (h_diff_to_0.add hrow_sum.tendsto_sum_tsum_nat)

-- SECTION 3: UNCONDITIONAL WALL #1 DISCHARGE (`ContourResidueShiftContract`) & WIRING

noncomputable def dirichletArchAndPoleSide {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (N_cut : ℕ) (α t₀ σ : ℝ) (f : ℕ → ℂ) : ℝ :=
  let Φ := primeLogGaussianWeilKernel N_cut α t₀ f
  (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) +
   ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, (logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))))).re

noncomputable def zetaArchAndPoleSide (N_cut : ℕ) (α t₀ σ : ℝ) (f : ℕ → ℂ) : ℝ :=
  let Φ := primeLogGaussianWeilKernel N_cut α t₀ f
  (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) +
   ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) +
   Φ (-1 / 2 : ℂ) + Φ (1 / 2 : ℂ)).re

theorem primitive_dirichlet_contourResidueShiftContract_discharge {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ,
      (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ DirichletCharacter.completedLFunction χ (ρ k) = 0)) ∧
      ContourResidueShiftContract χ N_cut α t₀ σ (dirichletArchAndPoleSide χ N_cut α t₀ σ)
        (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) := by
  obtain ⟨Z_layer, C₁, C₂, C₃, hC₁, hC₂, hC₃, hLayer, T, hT⟩ := completedLFunction_good_height_and_horiz_bound hN2 h_prim hσ
  refine ⟨layerEnumRho Z_layer, layerEnumMult Z_layer (DirichletCharacter.completedLFunction χ), fun k => ?_, fun f _ => ?_⟩
  · simp only [layerEnumRho, layerEnumMult]; split_ifs with h
    · have hzp := (hLayer _).1 _ (Finset.mem_toList.mp (List.getElem_mem h)); exact ⟨hzp.1, hzp.2.1, Or.inr hzp.2.2.2.2.1⟩
    · exact ⟨by norm_num, by norm_num, Or.inl rfl⟩
  · set Φ := primeLogGaussianWeilKernel N_cut α t₀ f
    set Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
    set Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    have hInt := vertical_gamma_and_L_integrable χ N_cut hα t₀ hσ f
    have hT_atTop : Tendsto T atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn => (hT n hn).1.le) tendsto_natCast_atTop_atTop
    have hT_neg : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT_atTop
    have hRect_ex : ∀ n : ℕ, ∃ Z_rect : Finset ℂ, 2 ≤ n →
        (∀ ρ ∈ Z_rect, 1 - σ < ρ.re ∧ ρ.re < σ ∧ -T n < ρ.im ∧ ρ.im < T n ∧ DirichletCharacter.completedLFunction χ ρ = 0 ∧
          1 ≤ (analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat) ∧
        (∀ ρ : ℂ, 1 - σ < ρ.re → ρ.re < σ → -T n < ρ.im → ρ.im < T n → DirichletCharacter.completedLFunction χ ρ = 0 → ρ ∈ Z_rect) ∧
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) +
              logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) +
              logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t) +
          (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            ((∫ u : ℝ in (1 - σ)..σ, logDeriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I) *
                Φ ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
             (∫ u : ℝ in (1 - σ)..σ, logDeriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) *
                Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))) =
          ∑ ρ ∈ Z_rect, ((analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ)) := fun n => by
      by_cases hn : 2 ≤ n
      · obtain ⟨Z, hZp, hZm, _, hSplit⟩ := finiteRectContour_split_identity hN2 h_prim (Finset.range N_cut) α t₀ (fun k => Real.log (k : ℝ)) f hσ (lt_trans (by positivity) (hT n hn).1) (hT n hn).2.2.1
        exact ⟨Z, fun _ => ⟨hZp, hZm, by simpa [Φ, Φ_fwd, Φ_mir, primeLogGaussianWeilKernel] using hSplit⟩⟩
      · exact ⟨∅, fun h => False.elim (hn h)⟩
    choose Z_rect hZ_all using hRect_ex
    have hRHS := (layerEnum_zeroSum_tendsto (N := N) (DirichletCharacter.completedLFunction χ) Z_layer hC₁ hLayer (Finset.range N_cut) hα t₀ (fun k => Real.log (k : ℝ)) f T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.1⟩) Z_rect
      (fun n hn ρ hρ => have hz := (hZ_all n hn).1 ρ hρ; have hre := completedLFunction_zero_re_mem_Ioo hN2 h_prim hz.2.2.2.2.1; ⟨hre.1, hre.2, abs_lt.mpr ⟨hz.2.2.1, hz.2.2.2.1⟩, hz.2.2.2.2.1⟩)
      (fun n hn ρ hr0 hr1 him hΛ0 => (hZ_all n hn).2.1 ρ (by linarith) (by linarith) (abs_lt.mp him).1 (abs_lt.mp him).2 hΛ0)).2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    have hHoriz := horizTerm_tendsto_zero_of_bound (DirichletCharacter.completedLFunction χ) (Finset.range N_cut) hα t₀ (fun k => Real.log (k : ℝ)) f hσ hC₂ hC₃ hN1 T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.2.2⟩)
    have hI1 := (MeasureTheory.intervalIntegral_tendsto_integral hInt.1 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hI2 := (MeasureTheory.intervalIntegral_tendsto_integral hInt.2.1 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hI3 := (MeasureTheory.intervalIntegral_tendsto_integral hInt.2.2.1 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hI4 := (MeasureTheory.intervalIntegral_tendsto_integral hInt.2.2.2.1 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hLHS : Tendsto (fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt (DirichletCharacter.completedLFunction χ) z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re)
        atTop (𝓝 (dirichletArchAndPoleSide χ N_cut α t₀ σ f + primeSideContourFunctional χ N_cut α t₀ σ f)) := by
      have hC_raw := Complex.continuous_re.continuousAt.tendsto.comp (((hI1.add hI3).add (hI2.add hI4)).add hHoriz)
      have hprime_eq : primeSideContourFunctional χ N_cut α t₀ σ f =
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
           ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t)).re := by
        unfold primeSideContourFunctional; dsimp only
        have hf_eq : (fun t : ℝ => deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) *
                gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
              deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) *
                gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) =
            fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t +
              logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t := funext fun _ => by simp only [logDeriv_apply]; rfl
        rw [hf_eq, integral_add hInt.1 hInt.2.1, mul_add]
      have hC_eq : ((((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t)) +
            (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) +
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), (logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t)) + 0).re =
          dirichletArchAndPoleSide χ N_cut α t₀ σ f + primeSideContourFunctional χ N_cut α t₀ σ f := by
        rw [hprime_eq]; unfold dirichletArchAndPoleSide; dsimp only; simp only [add_zero, Complex.add_re]; ring
      have hC_lim : Tendsto (Complex.re ∘ fun n : ℕ => (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t)) +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t)) +
          (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            ((∫ u : ℝ in (1 - σ)..σ, logDeriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
             (∫ u : ℝ in (1 - σ)..σ, logDeriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))))
          atTop (𝓝 (dirichletArchAndPoleSide χ N_cut α t₀ σ f + primeSideContourFunctional χ N_cut α t₀ σ f)) := hC_eq ▸ hC_raw
      refine hC_lim.congr' ((eventually_ge_atTop 2).mono fun n hn => by
        dsimp only [Function.comp_apply]; have hsp := (hZ_all n hn).2.2
        have h1 : (fun t : ℝ => (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) = fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t + logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t := funext fun _ => add_mul _ _ _
        have h2 : (fun t : ℝ => (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t) = fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t + (logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t := funext fun _ => by ring
        rw [h1, h2, intervalIntegral.integral_add hInt.1.intervalIntegrable hInt.2.2.1.intervalIntegrable, intervalIntegral.integral_add hInt.2.1.intervalIntegrable hInt.2.2.2.1.intervalIntegrable, mul_add, mul_add] at hsp; exact congrArg Complex.re hsp)
    exact tendsto_nhds_unique hLHS (by simpa [Φ, primeLogGaussianWeilKernel] using hRHS)

theorem riemannZeta_contourResidueShiftContract_discharge
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ,
      (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ xiZeta (ρ k) = 0)) ∧
      ContourResidueShiftContract (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ (zetaArchAndPoleSide N_cut α t₀ σ)
        (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) := by
  obtain ⟨Z_layer, C₁, C₂, C₃, hC₁, hC₂, hC₃, hLayer, T, hT⟩ := xiZeta_good_height_and_horiz_bound hσ
  refine ⟨layerEnumRho Z_layer, layerEnumMult Z_layer xiZeta, fun k => ?_, fun f _ => ?_⟩
  · simp only [layerEnumRho, layerEnumMult]; split_ifs with h
    · have hzp := (hLayer _).1 _ (Finset.mem_toList.mp (List.getElem_mem h)); exact ⟨hzp.1, hzp.2.1, Or.inr hzp.2.2.2.2.1⟩
    · exact ⟨by norm_num, by norm_num, Or.inl rfl⟩
  · set Φ := primeLogGaussianWeilKernel N_cut α t₀ f
    set Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
    set Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    have hInt := vertical_gamma_and_L_integrable (1 : DirichletCharacter ℂ 1) N_cut hα t₀ hσ f
    have hL1 : Integrable (fun t : ℝ => logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) := by
      simpa only [Φ_fwd, Φ, DirichletCharacter.LFunction_modOne_eq] using hInt.1
    have hL2 : Integrable (fun t : ℝ => logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) := by
      simpa only [Φ_mir, Φ, inv_one, DirichletCharacter.LFunction_modOne_eq] using hInt.2.1
    have hT_atTop : Tendsto T atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn => (hT n hn).1.le) tendsto_natCast_atTop_atTop
    have hT_neg : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT_atTop
    have hRect_ex : ∀ n : ℕ, ∃ Z_rect : Finset ℂ, 2 ≤ n →
        (∀ ρ ∈ Z_rect, 1 - σ < ρ.re ∧ ρ.re < σ ∧ -T n < ρ.im ∧ ρ.im < T n ∧ xiZeta ρ = 0 ∧ 1 ≤ (analyticOrderAt xiZeta ρ).toNat) ∧
        (∀ ρ : ℂ, 1 - σ < ρ.re → ρ.re < σ → -T n < ρ.im → ρ.im < T n → xiZeta ρ = 0 → ρ ∈ Z_rect) ∧
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) +
              logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) +
              logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_mir t) +
          (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            ((∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I) *
                Φ ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
             (∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) *
                Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))) + Φ (-1 / 2 : ℂ) + Φ (1 / 2 : ℂ) =
          ∑ ρ ∈ Z_rect, ((analyticOrderAt xiZeta ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ)) := fun n => by
      by_cases hn : 2 ≤ n
      · obtain ⟨Z, hZp, hZm, hSplit⟩ := zeta_finiteRectContour_split_identity (Finset.range N_cut) α t₀ (fun k => Real.log (k : ℝ)) f hσ (lt_trans (by positivity) (hT n hn).1) (hT n hn).2.2.1
        have hs : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) +
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_mir t) +
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ((∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
              (∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))) =
            (∑ ρ ∈ Z, ((analyticOrderAt xiZeta ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ))) - Φ (-1 / 2 : ℂ) - Φ (1 / 2 : ℂ) := by simpa [Φ, Φ_fwd, Φ_mir, primeLogGaussianWeilKernel] using hSplit
        exact ⟨Z, fun _ => ⟨hZp, hZm, by linear_combination hs⟩⟩
      · exact ⟨∅, fun h => False.elim (hn h)⟩
    choose Z_rect hZ_all using hRect_ex
    have hRHS := (layerEnum_zeroSum_tendsto (N := 1) xiZeta Z_layer hC₁ (fun n => by simpa using hLayer n) (Finset.range N_cut) hα t₀ (fun k => Real.log (k : ℝ)) f T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.1⟩) Z_rect
      (fun n hn ρ hρ => have hz := (hZ_all n hn).1 ρ hρ; have hre := xiZeta_zero_re_mem_Ioo hz.2.2.2.2.1; ⟨hre.1, hre.2, abs_lt.mpr ⟨hz.2.2.1, hz.2.2.2.1⟩, hz.2.2.2.2.1⟩)
      (fun n hn ρ hr0 hr1 him hΛ0 => (hZ_all n hn).2.1 ρ (by linarith) (by linarith) (abs_lt.mp him).1 (abs_lt.mp him).2 hΛ0)).2
    have hHoriz := horizTerm_tendsto_zero_of_bound completedRiemannZeta (Finset.range N_cut) hα t₀ (fun k => Real.log (k : ℝ)) f hσ hC₂ hC₃ le_rfl T (fun n hn => ⟨(hT n hn).1, by simpa using (hT n hn).2.2.2⟩)
    have hI1 := (MeasureTheory.intervalIntegral_tendsto_integral hL1 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hI2 := (MeasureTheory.intervalIntegral_tendsto_integral hL2 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hI3 := (MeasureTheory.intervalIntegral_tendsto_integral hInt.2.2.2.2.1 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hI4 := (MeasureTheory.intervalIntegral_tendsto_integral hInt.2.2.2.2.2 hT_neg hT_atTop).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hLHS : Tendsto (fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt xiZeta z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re)
        atTop (𝓝 (zetaArchAndPoleSide N_cut α t₀ σ f + primeSideContourFunctional (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ f)) := by
      have hC_raw := Complex.continuous_re.continuousAt.tendsto.comp (((hI1.add hI3).add (hI2.add hI4)).add ((hHoriz.add (tendsto_const_nhds (x := Φ (-1 / 2 : ℂ)))).add (tendsto_const_nhds (x := Φ (1 / 2 : ℂ)))))
      have hprime_eq : primeSideContourFunctional (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ f =
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
           ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t)).re := by
        unfold primeSideContourFunctional; dsimp only
        have hf_eq : (fun t : ℝ => deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + Complex.I * (t : ℂ)) *
                gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
              deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
              DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) *
                gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) =
            fun t : ℝ => logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t +
              logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t := funext fun _ => by simp only [inv_one, DirichletCharacter.LFunction_modOne_eq, logDeriv_apply]; rfl
        rw [hf_eq, integral_add hL1 hL2, mul_add]
      have hC_eq : ((((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t)) +
            (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) +
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ (t : ℝ), logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t)) +
            ((0 + Φ (-1 / 2 : ℂ)) + Φ (1 / 2 : ℂ))).re =
          zetaArchAndPoleSide N_cut α t₀ σ f + primeSideContourFunctional (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ f := by
        rw [hprime_eq]; unfold zetaArchAndPoleSide; dsimp only; simp only [zero_add, Complex.add_re]; ring
      have hC_lim : Tendsto (Complex.re ∘ fun n : ℕ => (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t)) +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T n)..(T n), logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t)) +
          (((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            ((∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
             (∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))) + Φ (-1 / 2 : ℂ)) + Φ (1 / 2 : ℂ)))
          atTop (𝓝 (zetaArchAndPoleSide N_cut α t₀ σ f + primeSideContourFunctional (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ f)) := hC_eq ▸ hC_raw
      refine hC_lim.congr' ((eventually_ge_atTop 2).mono fun n hn => by
        dsimp only [Function.comp_apply]; have hsp := (hZ_all n hn).2.2
        have h1 : (fun t : ℝ => (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) = fun t : ℝ => logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t := funext fun _ => add_mul _ _ _
        have h2 : (fun t : ℝ => (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_mir t) = fun t : ℝ => logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t := funext fun _ => add_mul _ _ _
        rw [h1, h2, intervalIntegral.integral_add hL1.intervalIntegrable hInt.2.2.2.2.1.intervalIntegrable, intervalIntegral.integral_add hL2.intervalIntegrable hInt.2.2.2.2.2.intervalIntegrable, mul_add, mul_add] at hsp; rw [← hsp]; congr 1; ring)
    exact tendsto_nhds_unique hLHS (by simpa [Φ, primeLogGaussianWeilKernel] using hRHS)

theorem primitive_dirichlet_weilExplicitFormula_unconditional_discharge {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ DirichletCharacter.completedLFunction χ (ρ k) = 0)) ∧
      (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
        dirichletArchAndPoleSide χ N_cut α t₀ σ f + (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
          ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      ((∀ k : ℕ, (ρ k).re = 1 / 2) →
        TrueWeilExplicitFormulaContract (fun f => dirichletArchAndPoleSide χ N_cut α t₀ σ f + (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)
          (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
        WeilExplicitPositivityContract (fun f => dirichletArchAndPoleSide χ N_cut α t₀ σ f + (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)) := by
  obtain ⟨ρ, m, hρ, hCon⟩ := primitive_dirichlet_contourResidueShiftContract_discharge hN2 h_prim N_cut hα t₀ hσ
  have hW := weilExplicitFormulaIdentity_discharge_of_contour_residue_shift χ N_cut hα t₀ hσ (dirichletArchAndPoleSide χ N_cut α t₀ σ) ρ m; exact ⟨ρ, m, hρ, hW.1 hCon, fun hcrit => hW.2 hcrit hCon⟩

theorem riemannZeta_weilExplicitFormula_unconditional_discharge (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ xiZeta (ρ k) = 0)) ∧
      (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
        zetaArchAndPoleSide N_cut α t₀ σ f + (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
          ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      ((∀ k : ℕ, (ρ k).re = 1 / 2) →
        TrueWeilExplicitFormulaContract (fun f => zetaArchAndPoleSide N_cut α t₀ σ f + (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)
          (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
        WeilExplicitPositivityContract (fun f => zetaArchAndPoleSide N_cut α t₀ σ f + (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)) := by
  obtain ⟨ρ, m, hρ, hCon⟩ := riemannZeta_contourResidueShiftContract_discharge N_cut hα t₀ hσ
  have hW := weilExplicitFormulaIdentity_discharge_of_contour_residue_shift (1 : DirichletCharacter ℂ 1) N_cut hα t₀ hσ (zetaArchAndPoleSide N_cut α t₀ σ) ρ m; exact ⟨ρ, m, hρ, hW.1 hCon, fun hcrit => hW.2 hcrit hCon⟩

theorem guinandWeil_wall1_unconditional_discharge_summary :
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive → ∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
        ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, ContourResidueShiftContract χ N_cut α t₀ σ (dirichletArchAndPoleSide χ N_cut α t₀ σ)
            (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re)) ∧
    (∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
      ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, ContourResidueShiftContract (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ (zetaArchAndPoleSide N_cut α t₀ σ)
          (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re)) :=
  ⟨fun hN2 _ h_prim N_cut _ hα t₀ _ hσ => let ⟨ρ, m, _, h⟩ := primitive_dirichlet_contourResidueShiftContract_discharge hN2 h_prim N_cut hα t₀ hσ; ⟨ρ, m, h⟩,
   fun N_cut _ hα t₀ _ hσ => let ⟨ρ, m, _, h⟩ := riemannZeta_contourResidueShiftContract_discharge N_cut hα t₀ hσ; ⟨ρ, m, h⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge
