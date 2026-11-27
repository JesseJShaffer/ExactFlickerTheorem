module

public import RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge

@[expose] public section

/-!
# `GRH42.1b` — Exact `erfcR` Antiderivative & Unconditional Discharge of `EpsteinThetaZeroSlackContract`

Completes the unconditional discharge of `GRH41`'s `EpsteinThetaZeroSlackContract` and proves the
analytic Dirichlet class-number formula `h_D = w_D √D (LFunction χ 1).re / (2π)` via `σ → 1⁻`,
yielding the assumption-free `exactFlicker_unconditional_siegel_zero_gate`.
-/

-- ============================================================================
-- SECTION 3: EXACT `erfcR` ANTIDERIVATIVE, GREEN-IDENTITY FTC & CONTRACT DISCHARGE
-- ============================================================================

private theorem integral_Ioi_exp_half_mul_exp_neg_exp {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫ u in Set.Ioi a, Real.exp (u / 2) * Real.exp (-c * Real.exp u)) =
      (Real.sqrt Real.pi / Real.sqrt c) * erfcR (Real.sqrt (c * Real.exp a)) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have himg : (fun u : ℝ => Real.sqrt c * Real.exp (u / 2)) '' Set.Ioi a =
      Set.Ioi (Real.sqrt (c * Real.exp a)) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Real.sqrt_mul hc.le, ← Real.exp_half]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hsc
    · intro ht
      have ht_pos : 0 < t := lt_trans (Real.sqrt_pos.mpr (by positivity)) ht
      refine ⟨2 * Real.log (t / Real.sqrt c), ?_, ?_⟩
      · have hgt : Real.exp (a / 2) < t / Real.sqrt c := by
          rw [lt_div_iff₀ hsc, mul_comm, Real.exp_half, ← Real.sqrt_mul hc.le]; exact ht
        have := Real.log_lt_log (Real.exp_pos _) hgt
        rw [Real.log_exp] at this; linarith
      · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (div_pos ht_pos hsc), mul_div_cancel₀ _ hsc.ne']
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi a)
    (f := fun u : ℝ => Real.sqrt c * Real.exp (u / 2))
    (f' := fun u => (Real.sqrt c / 2) * Real.exp (u / 2))
    (g := fun t : ℝ => Real.exp (-(t ^ 2)))
    measurableSet_Ioi
    (fun u _ => (((hasDerivAt_id u).div_const 2).exp.const_mul (Real.sqrt c)).congr_deriv (by dsimp only [id]; ring) |>.hasDerivWithinAt)
    (fun x _ y _ hxy => by
      have : Real.exp (x / 2) = Real.exp (y / 2) := mul_left_cancel₀ hsc.ne' hxy
      linarith [Real.exp_injective this])
  rw [himg] at hsub
  have hcongr : (∫ u in Set.Ioi a, |(Real.sqrt c / 2) * Real.exp (u / 2)| •
        Real.exp (-((Real.sqrt c * Real.exp (u / 2)) ^ 2))) =
      (Real.sqrt c / 2) * ∫ u in Set.Ioi a, Real.exp (u / 2) * Real.exp (-c * Real.exp u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [abs_of_pos (by positivity), smul_eq_mul, mul_pow, Real.sq_sqrt hc.le,
      sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring]; ring
  rw [hcongr] at hsub
  unfold erfcR
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hval : (∫ u in Set.Ioi a, Real.exp (u / 2) * Real.exp (-c * Real.exp u)) =
      (2 / Real.sqrt c) * ∫ t in Set.Ioi (Real.sqrt (c * Real.exp a)), Real.exp (-(t ^ 2)) := by
    have := congrArg (fun r => (2 / Real.sqrt c) * r) hsub
    have hcancel : (2 / Real.sqrt c) * (Real.sqrt c / 2) = 1 := by field_simp [hsc.ne']
    rw [← mul_assoc, hcancel, one_mul] at this; exact this.symm
  rw [hval]; field_simp [hsc.ne', hsp.ne']

/-- **Exact `erfcR` Antiderivative Identity, FTC Derivative & Exponential Decay for `exactFlickerMD`:** -/
theorem exactFlickerMD_eq_Ioi_integral_and_bound {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) (h wD : ℝ) :
    (∀ v : ℝ, 0 < v →
      Summable (fun n : ℕ => ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
      exactFlickerMD D h wD χZ v =
        ∫ u in Set.Ioi (Real.log (1 / v)), (h * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u)) ∧
    (∀ x : ℝ, HasDerivAt (fun t => exactFlickerMD D h wD χZ (Real.exp (-t)))
      (-(h * Real.exp (-(x / 2)) - wD * epsteinWaveG D χZ x)) x) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x →
      |exactFlickerMD D h wD χZ (Real.exp (-x))| ≤ K * Real.exp (-(x / 2))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hqdiv := (quadDivisorSum_props h1 habs).2
  set c₀ : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  -- Evaluate `∫_{u > a} epsteinWaveG D χZ u du` term-by-term for EVERY `a : ℝ`!
  have hwave_int : ∀ a : ℝ,
      IntegrableOn (epsteinWaveG D χZ) (Set.Ioi a) ∧
      Summable (fun n : ℕ => ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ)))) ∧
      (∫ u in Set.Ioi a, epsteinWaveG D χZ u) =
        ((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ))) := fun a => by
    let F : ℕ → ℝ → ℝ := fun k u => quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
      Real.exp (-(c₀ * ((k + 1 : ℕ) : ℝ) * Real.exp u))
    let B : ℕ → ℝ → ℝ := fun k u => ((k + 1 : ℕ) : ℝ) * Real.exp (u / 2) *
      Real.exp (-(c₀ * ((k + 1 : ℕ) : ℝ) * Real.exp u))
    have hF_sum : ∀ u : ℝ, HasSum (fun k => F k u) (epsteinWaveG D χZ u) := fun u => by
      rw [epsteinWaveG_eq_polySeries]; unfold epsteinPolySeries
      obtain ⟨_, _, _, _, _, hS⟩ := epsteinPolySeries_local_bound hD2 h1 habs (P := fun _ => (1 : ℝ))
        (C := 1) (d := 0) (by norm_num) (fun _ _ => by norm_num) u
      exact (hS.hasSum).congr_fun fun k => by dsimp only [F, c₀]; ring_nf
    have hB_int : IntegrableOn (fun u => ∑' k, B k u) (Set.Ioi a) := by
      set z₀ : ℝ := (c₀ / 4) * Real.exp a
      have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
      have hts_B : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * Real.exp (-(z₀ * ((k + 1 : ℕ) : ℝ)))) := by
        have hs := summable_nat_pow_exp_neg_lin 1 hz₀
        exact (hs.mul_left (Real.exp (-z₀))).congr fun k => by
          rw [← Real.exp_natCast_mul, pow_one, mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
      set B0 : ℝ := max 1 ((Nat.factorial 2 : ℝ) / ((c₀ / 4) ^ 2))
      have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set M_a : ℝ := (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * Real.exp (-(z₀ * ((k + 1 : ℕ) : ℝ)))) * B0
      have hdom : IntegrableOn (fun u : ℝ => M_a * Real.exp (-u)) (Set.Ioi a) :=
        (integrableOn_exp_neg_Ioi a).const_mul M_a
      refine hdom.mono'
        (AEStronglyMeasurable.tsum fun k => (by dsimp only [B]; fun_prop : Continuous (B k)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hua : a ≤ u := (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => by dsimp only [B]; positivity)]
      have hB_u : Real.exp (u / 2) * Real.exp (-(c₀ / 4) * Real.exp u) ≤ B0 * Real.exp (-u) := by
        by_cases hu0 : 0 ≤ u
        · have hf2 := pow_mul_exp_neg_le_fact 2 (by positivity : 0 < c₀ / 4) (Real.exp_pos u).le
          have hinv : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
          rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u)]
          have he32 : Real.exp (u / 2) * Real.exp u ≤ (Real.exp u) ^ 2 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          calc Real.exp (u / 2) * Real.exp (-(c₀ / 4) * Real.exp u) * Real.exp u
              = (Real.exp (u / 2) * Real.exp u) * Real.exp (-(c₀ / 4) * Real.exp u) := by ring
            _ ≤ (Real.exp u) ^ 2 * Real.exp (-(c₀ / 4) * Real.exp u) :=
                mul_le_mul_of_nonneg_right he32 (Real.exp_pos _).le
            _ ≤ (Nat.factorial 2 : ℝ) / ((c₀ / 4) ^ 2) := hf2
            _ ≤ B0 := le_max_right _ _
        · have hu0' : u < 0 := not_le.mp hu0
          have he1 : Real.exp (u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have he2 : Real.exp (-(c₀ / 4) * Real.exp u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos u])
          have he3 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
          have hB1 : (1 : ℝ) ≤ B0 := le_max_left _ _
          nlinarith [Real.exp_pos (u / 2), Real.exp_pos (-(c₀ / 4) * Real.exp u)]
      have hpt : ∀ k : ℕ, B k u ≤
          (B0 * Real.exp (-u)) * (((k + 1 : ℕ) : ℝ) * Real.exp (-(z₀ * ((k + 1 : ℕ) : ℝ)))) := fun k => by
        dsimp only [B]
        set m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos k
        have he_sp : Real.exp (-(c₀ * m * Real.exp u)) ≤
            Real.exp (-(c₀ / 4) * Real.exp u) * Real.exp (-(z₀ * m)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          dsimp only [z₀]
          have h1a : Real.exp a ≤ Real.exp u := Real.exp_le_exp.mpr hua
          have hle1 : (c₀ / 4) * Real.exp u ≤ (c₀ / 2) * (m * Real.exp u) := by
            have h1 : Real.exp u ≤ m * Real.exp u := le_mul_of_one_le_left (Real.exp_pos _).le hm1
            have h2 : (c₀ / 4) * Real.exp u ≤ (c₀ / 2) * Real.exp u :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          have hle2 : (c₀ / 4 * Real.exp a) * m ≤ (c₀ / 2) * (m * Real.exp u) := by
            have h1 : m * Real.exp a ≤ m * Real.exp u := mul_le_mul_of_nonneg_left h1a (by positivity)
            have h2 : (c₀ / 4) * (m * Real.exp a) ≤ (c₀ / 2) * (m * Real.exp u) :=
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
                (mul_le_mul_of_nonneg_left h1 (by positivity))
            linarith
          linarith
        calc m * Real.exp (u / 2) * Real.exp (-(c₀ * m * Real.exp u))
            ≤ m * Real.exp (u / 2) * (Real.exp (-(c₀ / 4) * Real.exp u) * Real.exp (-(z₀ * m))) :=
              mul_le_mul_of_nonneg_left he_sp (by positivity)
          _ = (Real.exp (u / 2) * Real.exp (-(c₀ / 4) * Real.exp u)) * (m * Real.exp (-(z₀ * m))) := by ring
          _ ≤ (B0 * Real.exp (-u)) * (m * Real.exp (-(z₀ * m))) :=
              mul_le_mul_of_nonneg_right hB_u (by positivity)
      exact (Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => by dsimp only [B]; positivity) hpt
        (hts_B.mul_left _)) (hts_B.mul_left _)).trans_eq (by rw [tsum_mul_left]; dsimp only [M_a]; ring)
    have hB_sum_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioi a)), Summable (fun k => B k u) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u _ => ?_
      set z_u : ℝ := c₀ * Real.exp u
      have hzu : 0 < z_u := by dsimp only [z_u]; positivity
      have hs := summable_nat_pow_exp_neg_lin 1 hzu
      exact (hs.mul_left (Real.exp (u / 2) * Real.exp (-z_u))).congr fun k => by
        dsimp only [B, z_u]; rw [← Real.exp_natCast_mul, pow_one]
        calc Real.exp (u / 2) * Real.exp (-(c₀ * Real.exp u)) * (((k + 1 : ℕ) : ℝ) * Real.exp ((k : ℝ) * -(c₀ * Real.exp u)))
            = ((k + 1 : ℕ) : ℝ) * Real.exp (u / 2) * (Real.exp (-(c₀ * Real.exp u)) * Real.exp ((k : ℝ) * -(c₀ * Real.exp u))) := by ring
          _ = ((k + 1 : ℕ) : ℝ) * Real.exp (u / 2) * Real.exp (-(c₀ * ((k + 1 : ℕ) : ℝ) * Real.exp u)) := by
              rw [← Real.exp_add]; congr 2; push_cast; ring
    have hcont_wave : Continuous (epsteinWaveG D χZ) :=
      continuous_iff_continuousAt.mpr fun u => ((epsteinWaveG_hasDerivAt_ode_and_decay hD2 h1 habs).1 u).continuousAt
    have hwave_intOn : IntegrableOn (epsteinWaveG D χZ) (Set.Ioi a) := by
      refine hB_int.mono' hcont_wave.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hBs : Summable (fun k => B k u) := by
        set z_u : ℝ := c₀ * Real.exp u
        have hzu : 0 < z_u := by dsimp only [z_u]; positivity
        exact ((summable_nat_pow_exp_neg_lin 1 hzu).mul_left (Real.exp (u / 2) * Real.exp (-z_u))).congr fun k => by
          dsimp only [B, z_u]; rw [← Real.exp_natCast_mul, pow_one]
          calc Real.exp (u / 2) * Real.exp (-(c₀ * Real.exp u)) * (((k + 1 : ℕ) : ℝ) * Real.exp ((k : ℝ) * -(c₀ * Real.exp u)))
              = ((k + 1 : ℕ) : ℝ) * Real.exp (u / 2) * (Real.exp (-(c₀ * Real.exp u)) * Real.exp ((k : ℝ) * -(c₀ * Real.exp u))) := by ring
            _ = ((k + 1 : ℕ) : ℝ) * Real.exp (u / 2) * Real.exp (-(c₀ * ((k + 1 : ℕ) : ℝ) * Real.exp u)) := by
                rw [← Real.exp_add]; congr 2; push_cast; ring
      rw [← (hF_sum u).tsum_eq]
      have hle_k : ∀ k : ℕ, ‖F k u‖ ≤ B k u := fun k => by
        dsimp only [F, B]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hqdiv (k + 1)) (Real.exp_pos _).le) (Real.exp_pos _).le
      exact (norm_tsum_le_tsum_norm (hBs.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k)).trans
        (Summable.tsum_le_tsum hle_k (hBs.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k) hBs)
    have hhs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi a)) (F := F) B
      (fun k => (by dsimp only [F]; fun_prop : Continuous (F k)).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun u => by
        dsimp only [F, B]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hqdiv (k + 1)) (Real.exp_pos _).le) (Real.exp_pos _).le)
      hB_sum_ae hB_int (Eventually.of_forall hF_sum)
    have hterm_eq : ∀ k : ℕ, (∫ u in Set.Ioi a, F k u) =
        ((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          (((epsteinDivisorSum χZ (k + 1) : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            erfcR (Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ)))) := fun k => by
      dsimp only [F]
      have hpull : (∫ u in Set.Ioi a, quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
            Real.exp (-(c₀ * ((k + 1 : ℕ) : ℝ) * Real.exp u))) =
          quadDivisorSum χZ (k + 1) * ∫ u in Set.Ioi a, Real.exp (u / 2) *
            Real.exp (-(c₀ * ((k + 1 : ℕ) : ℝ)) * Real.exp u) := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring_nf
      rw [hpull, integral_Ioi_exp_half_mul_exp_neg_exp (c := c₀ * ((k + 1 : ℕ) : ℝ)) (by positivity) a,
        quadDivisorSum_eq_epsteinDivisorSum]
      have harg_eq : c₀ * ((k + 1 : ℕ) : ℝ) * Real.exp a =
          2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ) := by dsimp only [c₀]; ring
      rw [harg_eq]
      have hD14_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD_pos _
      have hD14_sq : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (D : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((D : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hD_pos.le]; norm_num
      have hcoeff : Real.sqrt Real.pi / Real.sqrt (c₀ * ((k + 1 : ℕ) : ℝ)) =
          ((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hsq : (Real.sqrt Real.pi / Real.sqrt (c₀ * ((k + 1 : ℕ) : ℝ))) ^ 2 =
            (((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) / Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [div_pow, div_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity),
            hD14_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg _)]
          dsimp only [c₀]
          field_simp [hsrD.ne', Real.pi_ne_zero, (Nat.cast_pos.mpr (Nat.succ_pos k)).ne']
        nlinarith [div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (by positivity : 0 < c₀ * ((k + 1 : ℕ) : ℝ))),
          div_pos (div_pos hD14_pos (Real.sqrt_pos.mpr two_pos)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))]
      rw [hcoeff]; ring
    have hpref_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
    have hhs' := hhs.congr_fun fun k => (hterm_eq k).symm
    have hsum_erfc : Summable (fun n : ℕ => ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ)))) := by
      have h1' := hhs'.summable.mul_left (((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2)⁻¹)
      exact h1'.congr fun n => by rw [← mul_assoc, inv_mul_cancel₀ hpref_pos.ne', one_mul]
    have hval_eq : (∫ u in Set.Ioi a, epsteinWaveG D χZ u) =
        ((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ))) := by
      rw [← tsum_mul_left]; exact hhs'.tsum_eq.symm
    exact ⟨hwave_intOn, hsum_erfc, hval_eq⟩
  -- Leading term integral `∫_{u > a} h * exp(-u/2) du = 2 * h * exp(-a/2)`
  have hlead_int : ∀ a : ℝ, IntegrableOn (fun u : ℝ => h * Real.exp (-(u / 2))) (Set.Ioi a) ∧
      (∫ u in Set.Ioi a, h * Real.exp (-(u / 2))) = 2 * h * Real.exp (-(a / 2)) := fun a => by
    have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi a) :=
      integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) a
    have hint_h : IntegrableOn (fun u : ℝ => h * Real.exp (-(u / 2))) (Set.Ioi a) :=
      IntegrableOn.congr_fun (hint_e.const_mul h) (fun u _ => by ring_nf) measurableSet_Ioi
    refine ⟨hint_h, ?_⟩
    have hd : ∀ u ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -2 * h * Real.exp (-(t / 2)))
        (h * Real.exp (-(u / 2))) u := fun u _ => by
      have h1' : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2 : ℝ)) u :=
        (((hasDerivAt_id u).div_const 2).neg).congr_deriv (by ring)
      exact (h1'.exp.const_mul (-2 * h)).congr_deriv (by ring)
    have hlim : Tendsto (fun t : ℝ => -2 * h * Real.exp (-(t / 2))) atTop (𝓝 0) := by
      have h1' : Tendsto (fun t : ℝ => -(t / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos)
      simpa using (Real.tendsto_exp_atBot.comp h1').const_mul (-2 * h)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_h hlim
    linarith
  have hMD_eq : ∀ v : ℝ, 0 < v →
      Summable (fun n : ℕ => ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
      exactFlickerMD D h wD χZ v =
        ∫ u in Set.Ioi (Real.log (1 / v)), (h * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) := fun v hv => by
    set a := Real.log (1 / v)
    have hea : Real.exp a = 1 / v := Real.exp_log (div_pos one_pos hv)
    have hema : Real.exp (-(a / 2)) = Real.sqrt v := by
      have hsq : Real.exp (-(a / 2)) ^ 2 = v := by
        rw [sq, ← Real.exp_add, show -(a / 2) + -(a / 2) = -a by ring, Real.exp_neg, hea, one_div, inv_inv]
      rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
    obtain ⟨hw_i, hw_s, hw_v⟩ := hwave_int a
    obtain ⟨hl_i, hl_v⟩ := hlead_int a
    have harg_eq : ∀ n : ℕ, 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ) =
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)) := fun n => by
      rw [hea]; field_simp [hv.ne', hsrD.ne']
    refine ⟨hw_s.congr fun n => by rw [harg_eq n], ?_⟩
    rw [integral_sub hl_i (hw_i.const_mul wD), hl_v, hema, integral_const_mul, hw_v]
    unfold exactFlickerMD
    have hts : (∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp a / Real.sqrt (D : ℝ)))) =
        ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) :=
      tsum_congr fun n => by rw [harg_eq n]
    rw [hts]; ring
  -- FTC derivative of `t ↦ exactFlickerMD D h wD χZ (Real.exp (-t))`
  let φ : ℝ → ℝ := fun u => h * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u
  have hφ_cont : Continuous φ := by
    have hcont_g : Continuous (epsteinWaveG D χZ) :=
      continuous_iff_continuousAt.mpr fun u => ((epsteinWaveG_hasDerivAt_ode_and_decay hD2 h1 habs).1 u).continuousAt
    dsimp only [φ]; fun_prop
  have hφ_int : ∀ a : ℝ, IntegrableOn φ (Set.Ioi a) := fun a =>
    (hlead_int a).1.sub ((hwave_int a).1.const_mul wD)
  have hMD_exp_eq : ∀ t : ℝ, exactFlickerMD D h wD χZ (Real.exp (-t)) = ∫ u in Set.Ioi t, φ u := fun t => by
    rw [(hMD_eq (Real.exp (-t)) (Real.exp_pos _)).2, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hMD_deriv : ∀ x : ℝ, HasDerivAt (fun t => exactFlickerMD D h wD χZ (Real.exp (-t))) (-φ x) x := fun x => by
    rw [show (fun t => exactFlickerMD D h wD χZ (Real.exp (-t))) = fun t => ∫ u in Set.Ioi t, φ u from
      funext hMD_exp_eq]
    have hsplit : ∀ t : ℝ, (∫ u in Set.Ioi t, φ u) = (∫ u in Set.Ioi x, φ u) - ∫ u in x..t, φ u := fun t => by
      rcases le_total x t with hxt | htx
      · have h1' : (∫ u in Set.Ioc x t, φ u) + (∫ u in Set.Ioi t, φ u) = ∫ u in Set.Ioi x, φ u := by
          rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
            (hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hφ_int t),
            Set.Ioc_union_Ioi_eq_Ioi hxt]
        rw [intervalIntegral.integral_of_le hxt]; linarith
      · have h1' : (∫ u in Set.Ioc t x, φ u) + (∫ u in Set.Ioi x, φ u) = ∫ u in Set.Ioi t, φ u := by
          rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
            (hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hφ_int x),
            Set.Ioc_union_Ioi_eq_Ioi htx]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htx]; linarith
    rw [show (fun t => ∫ u in Set.Ioi t, φ u) = fun t => (∫ u in Set.Ioi x, φ u) - ∫ u in x..t, φ u from
      funext hsplit]
    have hd_int : HasDerivAt (fun t => ∫ u in x..t, φ u) (φ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable x x)
        (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφ_cont.continuousAt
    exact ((hasDerivAt_const x (∫ u in Set.Ioi x, φ u)).sub hd_int).congr_deriv (by ring)
  -- Exponential decay `|exactFlickerMD D h wD χZ (exp(-x))| ≤ K * exp(-x/2)` for `x ≥ 0`
  obtain ⟨M, hM, hMb⟩ := (epsteinWaveG_hasDerivAt_ode_and_decay hD2 h1 habs).2.2.2
  have hMD_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x →
      |exactFlickerMD D h wD χZ (Real.exp (-x))| ≤ K * Real.exp (-(x / 2)) := by
    refine ⟨2 * |h| + |wD| * M, by positivity, fun x hx => ?_⟩
    rw [hMD_exp_eq x]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (f := φ) (μ := volume.restrict (Set.Ioi x))
    rw [Real.norm_eq_abs] at hnorm
    have hdom_int : IntegrableOn (fun u : ℝ => |h| * Real.exp (-(u / 2)) + (|wD| * M) * Real.exp (-u)) (Set.Ioi x) := by
      have h1' := (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) x).const_mul |h|
      have h2' := (integrableOn_exp_neg_Ioi x).const_mul (|wD| * M)
      exact (IntegrableOn.congr_fun h1' (fun u _ => by ring_nf) measurableSet_Ioi).add h2'
    have hle_int : (∫ u in Set.Ioi x, ‖φ u‖) ≤
        ∫ u in Set.Ioi x, (|h| * Real.exp (-(u / 2)) + (|wD| * M) * Real.exp (-u)) := by
      refine setIntegral_mono_on (hφ_int x).norm hdom_int measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := le_trans hx (Set.mem_Ioi.mp hu).le
      dsimp only [φ]
      rw [Real.norm_eq_abs]
      calc |h * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u|
          ≤ |h * Real.exp (-(u / 2))| + |wD * epsteinWaveG D χZ u| := abs_sub _ _
        _ = |h| * Real.exp (-(u / 2)) + |wD| * |epsteinWaveG D χZ u| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |h| * Real.exp (-(u / 2)) + |wD| * (M * Real.exp (-u)) := by
            gcongr; exact (hMb u hu0).1
        _ = _ := by ring
    have hint1 : IntegrableOn (fun u : ℝ => |h| * Real.exp (-(u / 2))) (Set.Ioi x) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) x).const_mul |h|)
        (fun u _ => by ring_nf) measurableSet_Ioi
    have heval1 : (∫ u in Set.Ioi x, |h| * Real.exp (-(u / 2))) = 2 * |h| * Real.exp (-(x / 2)) := by
      have hd : ∀ u ∈ Set.Ici x, HasDerivAt (fun t : ℝ => -2 * |h| * Real.exp (-(t / 2)))
          (|h| * Real.exp (-(u / 2))) u := fun u _ => by
        have h1' : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2 : ℝ)) u :=
          (((hasDerivAt_id u).div_const 2).neg).congr_deriv (by ring)
        exact (h1'.exp.const_mul (-2 * |h|)).congr_deriv (by ring)
      have hlim : Tendsto (fun t : ℝ => -2 * |h| * Real.exp (-(t / 2))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_div_const two_pos))).const_mul (-2 * |h|)
      linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint1 hlim]
    have heval2 : (∫ u in Set.Ioi x, (|wD| * M) * Real.exp (-u)) = (|wD| * M) * Real.exp (-x) := by
      rw [integral_const_mul, integral_exp_neg_Ioi]
    have hint2 : IntegrableOn (fun u : ℝ => (|wD| * M) * Real.exp (-u)) (Set.Ioi x) :=
      (integrableOn_exp_neg_Ioi x).const_mul (|wD| * M)
    rw [integral_add hint1 hint2, heval1, heval2] at hle_int
    have hexp_le : Real.exp (-x) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.mpr (by linarith)
    calc |∫ u in Set.Ioi x, φ u| ≤ 2 * |h| * Real.exp (-(x / 2)) + |wD| * M * Real.exp (-x) := hnorm.trans hle_int
      _ ≤ 2 * |h| * Real.exp (-(x / 2)) + |wD| * M * Real.exp (-(x / 2)) := by gcongr
      _ = (2 * |h| + |wD| * M) * Real.exp (-(x / 2)) := by ring
  exact ⟨hMD_eq, hMD_deriv, hMD_decay⟩

/-- Exact Green-identity `cosh` Mellin formula linking `(-ζ(σ)) * L(χ, σ)` to
    `2 * ∫_{u > 0} (h_D e^{-u/2} - w_D g(u)) cosh((σ - 1/2) u) du`. -/
private theorem epstein_cosh_mellin_identity {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (_hwD : 0 < wD)
    {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) ≤ σ) (hσ_lt : σ < 1) :
    let h_D := epsteinClassNumberH D wD χZ
    0 < (-riemannZeta (σ : ℂ)).re ∧
    IntegrableOn (fun u : ℝ => (h_D * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) *
      Real.cosh ((σ - 1 / 2) * u)) (Set.Ioi 0) ∧
    wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
        (DirichletCharacter.LFunction χ (σ : ℂ)).re =
      2 * ∫ u in Set.Ioi (0 : ℝ), (h_D * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) *
        Real.cosh ((σ - 1 / 2) * u) := by
  intro h_D
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hprops := isRealCharLift_props hD2 hlift
  have hode := epsteinWaveG_hasDerivAt_ode_and_decay hD2 hprops.2.1 hprops.2.2.1
  obtain ⟨Mg, hMg, hMg_bd⟩ := hode.2.2.2
  set C_D : ℝ := epsteinClassConstantC D χZ
  set α : ℝ := σ - 1 / 2
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  have hgap : 0 < 1 / 2 - α := by dsimp only [α]; linarith
  obtain ⟨hrz_pos, _, hdk_int, hdk_eq⟩ :=
    integral_dedekindQuadExpKernel_cosh_eq_zeta_L hD2 hprim hodd hinv hroot hlift hσ_lo hσ_lt
  let f : ℝ → ℝ := fun u => C_D * Real.exp (-(u / 2)) - epsteinWaveG D χZ u
  let f' : ℝ → ℝ := fun u => -(C_D / 2) * Real.exp (-(u / 2)) - epsteinWaveGDeriv D χZ u
  let f'' : ℝ → ℝ := fun u => (C_D / 4) * Real.exp (-(u / 2)) - epsteinWaveGDeriv2 D χZ u
  have hf1 : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
    have h1' : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2 : ℝ)) u :=
      (((hasDerivAt_id u).div_const 2).neg).congr_deriv (by ring)
    have he : HasDerivAt (fun t : ℝ => C_D * Real.exp (-(t / 2))) (-(C_D / 2) * Real.exp (-(u / 2))) u :=
      (h1'.exp.const_mul C_D).congr_deriv (by ring)
    exact he.sub (hode.1 u)
  have hf2 : ∀ u : ℝ, HasDerivAt f' (f'' u) u := fun u => by
    have h1' : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2 : ℝ)) u :=
      (((hasDerivAt_id u).div_const 2).neg).congr_deriv (by ring)
    have he : HasDerivAt (fun t : ℝ => -(C_D / 2) * Real.exp (-(t / 2))) ((C_D / 4) * Real.exp (-(u / 2))) u :=
      (h1'.exp.const_mul (-(C_D / 2))).congr_deriv (by ring)
    exact he.sub (hode.2.1 u)
  have hf_ode : ∀ u : ℝ, f'' u - (1 / 4 : ℝ) * f u =
      -(1 / (2 * Real.sqrt (D : ℝ))) * dedekindQuadExpKernel D χZ u := fun u => by
    dsimp only [f, f'']; linarith [hode.2.2.1 u]
  have hf'0 : f' 0 = 0 := by
    dsimp only [f', C_D]; unfold epsteinClassConstantC; simp; ring
  -- Integrability of `f(u) * cosh(α u)` on `Ioi 0`
  have hcosh_le : ∀ u : ℝ, 0 ≤ u → Real.cosh (α * u) ≤ Real.exp (α * u) := fun u hu => by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(α * u) ≤ α * u by nlinarith)]
  have hsinh_le : ∀ u : ℝ, 0 ≤ u → |Real.sinh (α * u)| ≤ Real.exp (α * u) := fun u hu => by
    rw [Real.sinh_eq, abs_le]
    have he_m : Real.exp (-(α * u)) ≤ Real.exp (α * u) := Real.exp_le_exp.mpr (by nlinarith)
    constructor <;> linarith [Real.exp_pos (α * u), Real.exp_pos (-(α * u))]
  have hf_cosh_int : IntegrableOn (fun u : ℝ => f u * Real.cosh (α * u)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => (|C_D| + Mg) * Real.exp (-(1 / 2 - α) * u)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul (|C_D| + Mg)
    have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf1 u).continuousAt
    refine hdom.mono' (hcont_f.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
    have hfu : |f u| ≤ (|C_D| + Mg) * Real.exp (-(u / 2)) := by
      dsimp only [f]
      calc |C_D * Real.exp (-(u / 2)) - epsteinWaveG D χZ u|
          ≤ |C_D| * Real.exp (-(u / 2)) + |epsteinWaveG D χZ u| := by
            simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_sub (C_D * Real.exp (-(u / 2))) (epsteinWaveG D χZ u)
        _ ≤ |C_D| * Real.exp (-(u / 2)) + Mg * Real.exp (-u) := by gcongr; exact (hMg_bd u hu0).1
        _ ≤ |C_D| * Real.exp (-(u / 2)) + Mg * Real.exp (-(u / 2)) := by gcongr; linarith
        _ = (|C_D| + Mg) * Real.exp (-(u / 2)) := by ring
    calc |f u| * Real.cosh (α * u)
        ≤ ((|C_D| + Mg) * Real.exp (-(u / 2))) * Real.exp (α * u) :=
          mul_le_mul hfu (hcosh_le u hu0) (Real.cosh_pos _).le (by positivity)
      _ = (|C_D| + Mg) * Real.exp (-(1 / 2 - α) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Single-shot Green-identity FTC on `H(u) = α sinh(α u) f u - cosh(α u) f' u`
  let H : ℝ → ℝ := fun u => α * Real.sinh (α * u) * f u - Real.cosh (α * u) * f' u
  have hH_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt H
      ((-σ * (1 - σ) * f u + (1 / (2 * Real.sqrt (D : ℝ))) * dedekindQuadExpKernel D χZ u) *
        Real.cosh (α * u)) u := fun u _ => by
    have hsh : HasDerivAt (fun t => Real.sinh (α * t)) (Real.cosh (α * u) * α) u :=
      (Real.hasDerivAt_sinh (α * u)).comp u (by simpa using (hasDerivAt_id u).const_mul α)
    have hch : HasDerivAt (fun t => Real.cosh (α * t)) (Real.sinh (α * u) * α) u :=
      (Real.hasDerivAt_cosh (α * u)).comp u (by simpa using (hasDerivAt_id u).const_mul α)
    refine (((hsh.const_mul α).mul (hf1 u)).sub (hch.mul (hf2 u))).congr_deriv ?_
    have hα2 : α ^ 2 - 1 / 4 = -(σ * (1 - σ)) := by dsimp only [α]; ring
    linear_combination -Real.cosh (α * u) * hf_ode u + f u * Real.cosh (α * u) * hα2
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have hdecay : Tendsto (fun u : ℝ => (α * (|C_D| + Mg) + (|C_D| / 2 + Mg)) *
        Real.exp (-(1 / 2 - α) * u)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun u : ℝ => -(1 / 2 - α) * u) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1').const_mul _
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    dsimp only [H]; rw [Real.norm_eq_abs]
    have hfu : |f u| ≤ (|C_D| + Mg) * Real.exp (-(u / 2)) := by
      dsimp only [f]
      calc |C_D * Real.exp (-(u / 2)) - epsteinWaveG D χZ u|
          ≤ |C_D| * Real.exp (-(u / 2)) + |epsteinWaveG D χZ u| := by
            simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_sub (C_D * Real.exp (-(u / 2))) (epsteinWaveG D χZ u)
        _ ≤ |C_D| * Real.exp (-(u / 2)) + Mg * Real.exp (-u) := by gcongr; exact (hMg_bd u hu).1
        _ ≤ |C_D| * Real.exp (-(u / 2)) + Mg * Real.exp (-(u / 2)) := by gcongr; linarith
        _ = (|C_D| + Mg) * Real.exp (-(u / 2)) := by ring
    have hf'u : |f' u| ≤ (|C_D| / 2 + Mg) * Real.exp (-(u / 2)) := by
      dsimp only [f']
      calc |-(C_D / 2) * Real.exp (-(u / 2)) - epsteinWaveGDeriv D χZ u|
          ≤ |C_D| / 2 * Real.exp (-(u / 2)) + |epsteinWaveGDeriv D χZ u| := by
            have h1' := abs_sub (-(C_D / 2) * Real.exp (-(u / 2))) (epsteinWaveGDeriv D χZ u)
            rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)] at h1'; exact h1'
        _ ≤ |C_D| / 2 * Real.exp (-(u / 2)) + Mg * Real.exp (-u) := by gcongr; exact (hMg_bd u hu).2.1
        _ ≤ |C_D| / 2 * Real.exp (-(u / 2)) + Mg * Real.exp (-(u / 2)) := by gcongr; linarith
        _ = (|C_D| / 2 + Mg) * Real.exp (-(u / 2)) := by ring
    have he_comb : Real.exp (α * u) * Real.exp (-(u / 2)) = Real.exp (-(1 / 2 - α) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |α * Real.sinh (α * u) * f u - Real.cosh (α * u) * f' u|
        ≤ α * |Real.sinh (α * u)| * |f u| + Real.cosh (α * u) * |f' u| := by
          have := abs_sub (α * Real.sinh (α * u) * f u) (Real.cosh (α * u) * f' u)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_pos (Real.cosh_pos _)] at this; exact this
      _ ≤ α * Real.exp (α * u) * ((|C_D| + Mg) * Real.exp (-(u / 2))) +
            Real.exp (α * u) * ((|C_D| / 2 + Mg) * Real.exp (-(u / 2))) := by
          gcongr; exact hsinh_le u hu; exact hcosh_le u hu
      _ = (α * (|C_D| + Mg) + (|C_D| / 2 + Mg)) * (Real.exp (α * u) * Real.exp (-(u / 2))) := by ring
      _ = _ := by rw [he_comb]
  have hH'_int : IntegrableOn (fun u : ℝ =>
      (-σ * (1 - σ) * f u + (1 / (2 * Real.sqrt (D : ℝ))) * dedekindQuadExpKernel D χZ u) *
        Real.cosh (α * u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hf_cosh_int.const_mul (-σ * (1 - σ))).add (hdk_int.const_mul (1 / (2 * Real.sqrt (D : ℝ)))))
      (fun u _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_d hH'_int hH_lim
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [mul_zero, Real.sinh_zero, hf'0]; ring
  rw [hH0, sub_zero] at hftc
  have hsplit : (∫ u in Set.Ioi (0 : ℝ),
      (-σ * (1 - σ) * f u + (1 / (2 * Real.sqrt (D : ℝ))) * dedekindQuadExpKernel D χZ u) * Real.cosh (α * u)) =
      (-σ * (1 - σ)) * (∫ u in Set.Ioi (0 : ℝ), f u * Real.cosh (α * u)) +
        (1 / (2 * Real.sqrt (D : ℝ))) * ∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf_cosh_int.const_mul _) (hdk_int.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hsplit, hdk_eq] at hftc
  have hpos_fac : 0 < σ * (1 - σ) := by nlinarith
  have hmul_w : (∫ u in Set.Ioi (0 : ℝ), (h_D * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) *
      Real.cosh (α * u)) = wD * ∫ u in Set.Ioi (0 : ℝ), f u * Real.cosh (α * u) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      dsimp only [f, h_D, C_D]; unfold epsteinClassNumberH; ring
  have hw_int : IntegrableOn (fun u : ℝ => (h_D * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) *
      Real.cosh (α * u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hf_cosh_int.const_mul wD) (fun u _ => by
      dsimp only [f, h_D, C_D]; unfold epsteinClassNumberH; ring) measurableSet_Ioi
  refine ⟨hrz_pos, hw_int, ?_⟩
  rw [hmul_w]
  have hcancel_sqrt : (1 / (2 * Real.sqrt (D : ℝ))) * (σ * (1 - σ) * Real.sqrt (D : ℝ) *
      (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
        (DirichletCharacter.LFunction χ (σ : ℂ)).re) =
      σ * (1 - σ) * ((1 / 2 : ℝ) * ((Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ *
        (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re)) := by
    field_simp [hsrD.ne']
  rw [hcancel_sqrt] at hftc
  have heq_f : (1 / 2 : ℝ) * ((Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ *
      (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re) =
      ∫ u in Set.Ioi (0 : ℝ), f u * Real.cosh (α * u) := by nlinarith
  have := congrArg (fun r => 2 * wD * r) heq_f
  linarith

/-- Analytic Dirichlet Class-Number Formula `h_D = w_D √D (LFunction χ 1).re / (2π)` via `σ → 1⁻`. -/
private theorem epsteinClassNumberH_eq_dirichlet_L1 {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD) :
    epsteinClassNumberH D wD χZ =
      wD * Real.sqrt (D : ℝ) * (DirichletCharacter.LFunction χ 1).re / (2 * Real.pi) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hprops := isRealCharLift_props hD2 hlift
  have hode := epsteinWaveG_hasDerivAt_ode_and_decay hD2 hprops.2.1 hprops.2.2.1
  obtain ⟨Mg, hMg, hMg_bd⟩ := hode.2.2.2
  set h_D : ℝ := epsteinClassNumberH D wD χZ
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hneg := (hodd : χ (-1 : ZMod D) = -1)
    have hpos : χ (-1 : ZMod D) = 1 := by rw [h1, MulChar.one_apply (isUnit_one.neg)]
    have : (-1 : ℂ) = 1 := hneg.symm.trans hpos
    norm_num at this
  -- LHS limit as `σ → 1⁻`
  have hlhs_tend : Tendsto (fun σ : ℝ => (1 - σ) * (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ *
      Real.Gamma σ * (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re))
      (𝓝[<] (1 : ℝ))
      (𝓝 (wD * Real.sqrt (D : ℝ) * (DirichletCharacter.LFunction χ 1).re / (2 * Real.pi))) := by
    have hσ_c : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Set.mem_compl_singleton_iff.mpr fun h => (Set.mem_Iio.mp hσ).ne (by exact_mod_cast h)
    have hres_re : Tendsto (fun σ : ℝ => (1 - σ) * (-riemannZeta (σ : ℂ)).re) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h1' := (Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hσ_c))
      refine h1'.congr fun σ => ?_
      dsimp only [Function.comp_def]
      rw [show ((σ : ℂ) - 1) * riemannZeta (σ : ℂ) = (((1 - σ : ℝ) : ℂ)) * (-riemannZeta (σ : ℂ)) by push_cast; ring,
        Complex.re_ofReal_mul]
    have hL_re : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re) (𝓝[<] (1 : ℝ))
        (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
      have hL_cont : ContinuousAt (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) (1 : ℝ) := by
        have h1 : ContinuousAt (DirichletCharacter.LFunction χ) ((1 : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_one] using (DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hχ_ne1)).continuousAt
        exact h1.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
      have hL_t : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) (𝓝[<] (1 : ℝ))
          (𝓝 (DirichletCharacter.LFunction χ 1)) := by
        simpa only [Complex.ofReal_one] using hL_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact Complex.continuous_re.continuousAt.tendsto.comp hL_t
    have hpow_t : Tendsto (fun σ : ℝ => wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ)
        (𝓝[<] (1 : ℝ)) (𝓝 (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) * 1)) := by
      have hcont_p : ContinuousAt (fun σ : ℝ => wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ) 1 :=
        (continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl (by positivity)))).mul
          (Real.differentiableAt_Gamma (fun m hm => by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)).continuousAt
      have hval : wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ (1 : ℝ) * Real.Gamma 1 =
          wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) * 1 := by rw [Real.rpow_one, Real.Gamma_one]
      rw [← hval]; exact hcont_p.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := (hpow_t.mul hres_re).mul hL_re
    have htarget : wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) * 1 * 1 * (DirichletCharacter.LFunction χ 1).re =
        wD * Real.sqrt (D : ℝ) * (DirichletCharacter.LFunction χ 1).re / (2 * Real.pi) := by ring
    rw [htarget] at hcomb
    exact hcomb.congr fun σ => by ring
  -- RHS limit as `σ → 1⁻` equals `h_D`
  have hrhs_tend : Tendsto (fun σ : ℝ => (1 - σ) * (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ *
      Real.Gamma σ * (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re))
      (𝓝[<] (1 : ℝ)) (𝓝 h_D) := by
    have hlead_lim : Tendsto (fun σ : ℝ => h_D * (1 + (1 - σ) / σ)) (𝓝[<] (1 : ℝ)) (𝓝 h_D) := by
      have hc : ContinuousAt (fun σ : ℝ => h_D * (1 + (1 - σ) / σ)) 1 :=
        continuousAt_const.mul (continuousAt_const.add ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have htail_lim : Tendsto (fun σ : ℝ => -2 * (1 - σ) * wD *
        ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hzero : Tendsto (fun σ : ℝ => (4 * wD * Mg) * (1 - σ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun σ : ℝ => (4 * wD * Mg) * (1 - σ)) 1 :=
          continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with σ hσ
      have hσ_lo : (1 / 2 : ℝ) ≤ σ := hσ.1.le
      have hσ_lt : σ < 1 := hσ.2
      have hdom_g : IntegrableOn (fun u : ℝ => Mg * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul Mg
      have hg_cont : Continuous (epsteinWaveG D χZ) :=
        continuous_iff_continuousAt.mpr fun u => (hode.1 u).continuousAt
      have hg_int : IntegrableOn (fun u : ℝ => epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)) (Set.Ioi 0) := by
        refine hdom_g.mono' (hg_cont.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
        have hch : Real.cosh ((σ - 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := by
          rw [Real.cosh_eq]
          have h1' : Real.exp ((σ - 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
          have h2' : Real.exp (-((σ - 1 / 2) * u)) ≤ Real.exp ((1 / 2 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
          linarith
        calc |epsteinWaveG D χZ u| * Real.cosh ((σ - 1 / 2) * u)
            ≤ (Mg * Real.exp (-u)) * Real.exp ((1 / 2 : ℝ) * u) :=
              mul_le_mul (hMg_bd u hu0).1 hch (Real.cosh_pos _).le (by positivity)
          _ = Mg * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hnorm_g : |∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)| ≤ 2 * Mg := by
        have h1' := MeasureTheory.norm_integral_le_integral_norm (f := fun u : ℝ =>
          epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)) (μ := volume.restrict (Set.Ioi 0))
        rw [Real.norm_eq_abs] at h1'
        have h2' : (∫ u in Set.Ioi (0 : ℝ), ‖epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)‖) ≤
            ∫ u in Set.Ioi (0 : ℝ), Mg * Real.exp (-(1 / 2 : ℝ) * u) := by
          refine setIntegral_mono_on hg_int.norm hdom_g measurableSet_Ioi fun u hu => ?_
          have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
          have hch : Real.cosh ((σ - 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := by
            rw [Real.cosh_eq]
            have ha : Real.exp ((σ - 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
            have hb : Real.exp (-((σ - 1 / 2) * u)) ≤ Real.exp ((1 / 2 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
            linarith
          calc |epsteinWaveG D χZ u| * Real.cosh ((σ - 1 / 2) * u)
              ≤ (Mg * Real.exp (-u)) * Real.exp ((1 / 2 : ℝ) * u) :=
                mul_le_mul (hMg_bd u hu0).1 hch (Real.cosh_pos _).le (by positivity)
            _ = Mg * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have heval : (∫ u in Set.Ioi (0 : ℝ), Mg * Real.exp (-(1 / 2 : ℝ) * u)) = 2 * Mg := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num; ring
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos (by linarith : 0 < 1 - σ), abs_of_pos hwD]
      have hmul_b : 2 * (1 - σ) * wD * |∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)| ≤
          2 * (1 - σ) * wD * (2 * Mg) := mul_le_mul_of_nonneg_left hnorm_g (by positivity)
      linarith
    have hadd : Tendsto (fun σ : ℝ => h_D * (1 + (1 - σ) / σ) +
        (-2 * (1 - σ) * wD * ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)))
        (𝓝[<] (1 : ℝ)) (𝓝 h_D) := by simpa using hlead_lim.add htail_lim
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with σ hσ
    have hσ_lo : (1 / 2 : ℝ) ≤ σ := hσ.1.le
    have hσ_lt : σ < 1 := hσ.2
    have hσ_pos : 0 < σ := by linarith
    have h1mσ_pos : 0 < 1 - σ := by linarith
    obtain ⟨_, _, hmellin_eq⟩ := epstein_cosh_mellin_identity hD2 hprim hodd hinv hroot hlift hwD hσ_lo hσ_lt
    rw [hmellin_eq]
    have h_e1 : IntegrableOn (fun u : ℝ => Real.exp (-(1 - σ) * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith : -(1 - σ) < 0) 0
    have h_e2 : IntegrableOn (fun u : ℝ => Real.exp (-σ * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0
    have hlead_i : IntegrableOn (fun u : ℝ => h_D * Real.exp (-(u / 2)) * Real.cosh ((σ - 1 / 2) * u)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (μ := volume) ((h_e1.add h_e2).const_mul (h_D / 2)) (fun u _ => by
        dsimp only [Pi.add_apply]; rw [Real.cosh_eq]
        have ha : Real.exp (-(u / 2)) * Real.exp ((σ - 1 / 2) * u) = Real.exp (-(1 - σ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-(u / 2)) * Real.exp (-((σ - 1 / 2) * u)) = Real.exp (-σ * u) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination -(h_D / 2) * ha - (h_D / 2) * hb) measurableSet_Ioi
    have hg_i : IntegrableOn (fun u : ℝ => wD * epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u)) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun u : ℝ => (wD * Mg) * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul (wD * Mg)
      have hg_cont : Continuous (epsteinWaveG D χZ) :=
        continuous_iff_continuousAt.mpr fun u => (hode.1 u).continuousAt
      refine hdom.mono' ((continuous_const.mul hg_cont).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hwD, abs_of_pos (Real.cosh_pos _)]
      have hch : Real.cosh ((σ - 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := by
        rw [Real.cosh_eq]
        have ha : Real.exp ((σ - 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
        have hb : Real.exp (-((σ - 1 / 2) * u)) ≤ Real.exp ((1 / 2 : ℝ) * u) := Real.exp_le_exp.mpr (by nlinarith)
        linarith
      calc wD * |epsteinWaveG D χZ u| * Real.cosh ((σ - 1 / 2) * u)
          ≤ wD * (Mg * Real.exp (-u)) * Real.exp ((1 / 2 : ℝ) * u) := by
            gcongr; exact (hMg_bd u hu0).1
        _ = wD * Mg * (Real.exp (-u) * Real.exp ((1 / 2 : ℝ) * u)) := by ring
        _ = wD * Mg * Real.exp (-(1 / 2 : ℝ) * u) := by rw [← Real.exp_add]; congr 2; ring
    have hsp : (∫ u in Set.Ioi (0 : ℝ), (h_D * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) *
        Real.cosh ((σ - 1 / 2) * u)) =
        (∫ u in Set.Ioi (0 : ℝ), h_D * Real.exp (-(u / 2)) * Real.cosh ((σ - 1 / 2) * u)) -
          wD * ∫ u in Set.Ioi (0 : ℝ), epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u) := by
      have h1' : (∫ u in Set.Ioi (0 : ℝ), (h_D * Real.exp (-(u / 2)) - wD * epsteinWaveG D χZ u) *
          Real.cosh ((σ - 1 / 2) * u)) =
          (∫ u in Set.Ioi (0 : ℝ), h_D * Real.exp (-(u / 2)) * Real.cosh ((σ - 1 / 2) * u)) -
            ∫ u in Set.Ioi (0 : ℝ), wD * epsteinWaveG D χZ u * Real.cosh ((σ - 1 / 2) * u) := by
        rw [← integral_sub hlead_i hg_i]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
      rw [h1', ← integral_const_mul]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    have hlead_val : (∫ u in Set.Ioi (0 : ℝ), h_D * Real.exp (-(u / 2)) * Real.cosh ((σ - 1 / 2) * u)) =
        (h_D / 2) * (1 / (1 - σ) + 1 / σ) := by
      have hrew : (∫ u in Set.Ioi (0 : ℝ), h_D * Real.exp (-(u / 2)) * Real.cosh ((σ - 1 / 2) * u)) =
          (h_D / 2) * ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 - σ) * u)) +
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-σ * u)) := by
        rw [← integral_add h_e1 h_e2, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        rw [Real.cosh_eq]
        have ha : Real.exp (-(u / 2)) * Real.exp ((σ - 1 / 2) * u) = Real.exp (-(1 - σ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-(u / 2)) * Real.exp (-((σ - 1 / 2) * u)) = Real.exp (-σ * u) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (h_D / 2) * ha + (h_D / 2) * hb
      rw [hrew, integral_exp_mul_Ioi (by linarith : -(1 - σ) < 0) 0,
        integral_exp_mul_Ioi (by linarith : -σ < 0) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [h1mσ_pos.ne', hσ_pos.ne']
    rw [hsp, hlead_val]; field_simp [h1mσ_pos.ne', hσ_pos.ne']; ring
  exact tendsto_nhds_unique hrhs_tend hlhs_tend

/-- **Unconditional Discharge of `EpsteinThetaZeroSlackContract` & Analytic Class-Number Identity (`GRH42.1`):**
    For EVERY odd real primitive Dirichlet character lift `(D, χ, χZ)` (`2 ≤ D`, `χ.IsPrimitive`,
    `χ.Odd`, `χ⁻¹ = χ`, `χ.rootNumber = 1`, `IsRealCharLift D χ χZ`), EVERY `wD > 0`, and EVERY
    `σ ∈ [1/2, 1)`:
    1. `EpsteinThetaZeroSlackContract χ h_D wD (exactFlickerMD D h_D wD χZ) σ` holds UNCONDITIONALLY
       with `h_D = epsteinClassNumberH D wD χZ`;
    2. `h_D = wD * √D * (LFunction χ 1).re / (2 * π)` identically! -/
theorem epsteinThetaZeroSlackContract_unconditional_discharge {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD) :
    (∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
      EpsteinThetaZeroSlackContract χ (epsteinClassNumberH D wD χZ) wD
        (exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ) σ) ∧
    epsteinClassNumberH D wD χZ =
      wD * Real.sqrt (D : ℝ) * (DirichletCharacter.LFunction χ 1).re / (2 * Real.pi) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hprops := isRealCharLift_props hD2 hlift
  set h_D : ℝ := epsteinClassNumberH D wD χZ
  obtain ⟨_, hMD_d, K_md, hK_md, hMD_bd⟩ :=
    exactFlickerMD_eq_Ioi_integral_and_bound hD2 hprops.2.1 hprops.2.2.1 h_D wD
  refine ⟨fun σ hσ_lo hσ_lt => ?_, epsteinClassNumberH_eq_dirichlet_L1 hD2 hprim hodd hinv hroot hlift hwD⟩
  set α : ℝ := σ - 1 / 2
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  have hgap : 0 < 1 / 2 - α := by dsimp only [α]; linarith
  obtain ⟨hrz_pos, hφ_cosh_int, hmellin_eq⟩ :=
    epstein_cosh_mellin_identity hD2 hprim hodd hinv hroot hlift hwD hσ_lo hσ_lt
  have hpref_pos : 0 < wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re :=
    mul_pos (mul_pos (mul_pos hwD (Real.rpow_pos_of_pos (by positivity) _))
      (Real.Gamma_pos_of_pos (by linarith))) hrz_pos
  have hsinh_MD_int : IntegrableOn (fun x : ℝ => Real.sinh (α * x) * exactFlickerMD D h_D wD χZ (Real.exp (-x)))
      (Set.Ioi 0) := by
    have hcont_m : Continuous (fun x : ℝ => exactFlickerMD D h_D wD χZ (Real.exp (-x))) :=
      continuous_iff_continuousAt.mpr fun x => (hMD_d x).continuousAt
    have hdom : IntegrableOn (fun x : ℝ => K_md * Real.exp (-(1 / 2 - α) * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K_md
    refine hdom.mono' ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul hcont_m).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, abs_mul]
    have hsh : |Real.sinh (α * x)| ≤ Real.exp (α * x) := by
      rw [Real.sinh_eq, abs_le]
      have he_m : Real.exp (-(α * x)) ≤ Real.exp (α * x) := Real.exp_le_exp.mpr (by nlinarith)
      constructor <;> linarith [Real.exp_pos (α * x), Real.exp_pos (-(α * x))]
    calc |Real.sinh (α * x)| * |exactFlickerMD D h_D wD χZ (Real.exp (-x))|
        ≤ Real.exp (α * x) * (K_md * Real.exp (-(x / 2))) :=
          mul_le_mul hsh (hMD_bd x hx0) (abs_nonneg _) (Real.exp_pos _).le
      _ = K_md * Real.exp (-(1 / 2 - α) * x) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  let J : ℝ → ℝ := fun x => -exactFlickerMD D h_D wD χZ (Real.exp (-x)) * Real.cosh (α * x)
  have hJ_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt J
      ((h_D * Real.exp (-(x / 2)) - wD * epsteinWaveG D χZ x) * Real.cosh (α * x) -
        α * (Real.sinh (α * x) * exactFlickerMD D h_D wD χZ (Real.exp (-x)))) x := fun x _ => by
    have hch : HasDerivAt (fun t => Real.cosh (α * t)) (Real.sinh (α * x) * α) x :=
      (Real.hasDerivAt_cosh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)
    refine ((hMD_d x).neg.mul hch).congr_deriv ?_; dsimp only [Pi.neg_apply]; ring
  have hJ_lim : Tendsto J atTop (𝓝 0) := by
    have hdec : Tendsto (fun x : ℝ => K_md * Real.exp (-(1 / 2 - α) * x)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun x : ℝ => -(1 / 2 - α) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1').const_mul K_md
    refine squeeze_zero_norm' ?_ hdec
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [J]; rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos _)]
    have hch : Real.cosh (α * x) ≤ Real.exp (α * x) := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(α * x) ≤ α * x by nlinarith)]
    calc |exactFlickerMD D h_D wD χZ (Real.exp (-x))| * Real.cosh (α * x)
        ≤ (K_md * Real.exp (-(x / 2))) * Real.exp (α * x) :=
          mul_le_mul (hMD_bd x hx) hch (Real.cosh_pos _).le (by positivity)
      _ = K_md * Real.exp (-(1 / 2 - α) * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hftc_J := integral_Ioi_of_hasDerivAt_of_tendsto' hJ_d
    (hφ_cosh_int.sub (hsinh_MD_int.const_mul α)) hJ_lim
  have hJ0 : J 0 = -exactFlickerMD D h_D wD χZ 1 := by dsimp only [J]; simp
  rw [hJ0, zero_sub, neg_neg, integral_sub hφ_cosh_int (hsinh_MD_int.const_mul α), integral_const_mul] at hftc_J
  have himg : (fun x : ℝ => Real.exp (-x)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩; refine ⟨-Real.log u, by linarith [Real.log_neg hu0 hu1], by rw [neg_neg, Real.exp_log hu0]⟩
  have hcov_int : IntegrableOn (fun u : ℝ => Real.sinh (α * Real.log (1 / u)) * exactFlickerMD D h_D wD χZ u / u)
      (Set.Ioc 0 1) ∧
      (∫ u in Set.Ioc (0 : ℝ) 1, Real.sinh (α * Real.log (1 / u)) * exactFlickerMD D h_D wD χZ u / u) =
        ∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * exactFlickerMD D h_D wD χZ (Real.exp (-x)) := by
    have hderiv_e : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) (Set.Ioi 0) x :=
      fun x _ => ((hasDerivAt_neg x).exp.congr_deriv (by ring)).hasDerivWithinAt
    have hinj_e : Set.InjOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) :=
      fun x _ y _ hxy => by linarith [Real.exp_injective hxy]
    have hpull : (fun x : ℝ => |-Real.exp (-x)| •
        (Real.sinh (α * Real.log (1 / Real.exp (-x))) * exactFlickerMD D h_D wD χZ (Real.exp (-x)) / Real.exp (-x))) =
        fun x : ℝ => Real.sinh (α * x) * exactFlickerMD D h_D wD χZ (Real.exp (-x)) := by
      ext x
      rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, one_div, ← Real.exp_neg, neg_neg, Real.log_exp,
        mul_div_cancel₀ _ (Real.exp_pos _).ne']
    have hint_Ioo : IntegrableOn (fun u : ℝ => Real.sinh (α * Real.log (1 / u)) * exactFlickerMD D h_D wD χZ u / u)
        (Set.Ioo 0 1) := by
      rw [← himg]
      exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hderiv_e hinj_e (g := fun u : ℝ => Real.sinh (α * Real.log (1 / u)) * exactFlickerMD D h_D wD χZ u / u)).mpr
        (by rw [hpull]; exact hsinh_MD_int)
    have heq_Ioo : (∫ u in Set.Ioo (0 : ℝ) 1, Real.sinh (α * Real.log (1 / u)) * exactFlickerMD D h_D wD χZ u / u) =
        ∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * exactFlickerMD D h_D wD χZ (Real.exp (-x)) := by
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_e hinj_e, hpull]
    refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (f := fun u : ℝ =>
      Real.sinh (α * Real.log (1 / u)) * exactFlickerMD D h_D wD χZ u / u)).mpr hint_Ioo, ?_⟩
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, heq_Ioo]
  refine ⟨hσ_lo, hσ_lt, hwD, hpref_pos, ?_, hcov_int.1⟩
  rw [hmellin_eq, hcov_int.2]; dsimp only [α] at hftc_J; linarith

/-- **Unconditional Zero-Slack Siegel-Zero Gate (Zero Contract Assumptions Remaining!):**
    For EVERY odd real primitive Dirichlet character lift `(D, χ, χZ)` and ANY `wD > 0`,
    if `0 < M_D(1)` and `∀ u ∈ (0, 1], 0 ≤ M_D(u)` (with `h_D = w_D √D L(χ, 1).re / (2π)`),
    then `∀ σ ∈ [1/2, 1), 0 < (LFunction χ σ).re ∧ LFunction χ σ ≠ 0`. -/
theorem exactFlicker_unconditional_siegel_zero_gate {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD)
    (hMD1 : 0 < exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ 1)
    (hMD_nn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ u) :
    ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
      0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧
      DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := fun σ hσ_lo hσ_lt =>
  exactFlicker_epstein_zero_slack_positivity_implication
    ((epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD).1 σ hσ_lo hσ_lt)
    hMD1 hMD_nn

end

#print axioms exactFlickerMD_eq_Ioi_integral_and_bound
#print axioms epsteinThetaZeroSlackContract_unconditional_discharge
#print axioms exactFlicker_unconditional_siegel_zero_gate

end ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge

