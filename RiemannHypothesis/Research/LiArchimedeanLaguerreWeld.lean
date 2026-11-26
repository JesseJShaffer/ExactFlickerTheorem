module

public import RiemannHypothesis.Research.LiArchimedeanPointwiseSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanLaguerreWeld

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators NNReal ENNReal
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH2b.4`): JOINT ABSOLUTE SUMMABILITY, FUBINI SWAP &
--            6! = 720 BISECTION ON EVERY `n`-TH LAGUERRE COEFFICIENT
-- ============================================================================

private theorem assocLaguerre1_neg_real_hasSum {x ρ : ℝ} (hx : 0 ≤ x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ n : ℕ, ‖assocLaguerre1 n (x : ℂ)‖ ≤ (assocLaguerre1 n (-(x : ℂ))).re) ∧
    HasSum (fun n : ℕ => (assocLaguerre1 n (-(x : ℂ))).re * ρ ^ n)
      ((1 - ρ)⁻¹ ^ 2 * Real.exp (x * ρ / (1 - ρ))) := by
  have hle : ∀ n : ℕ, ‖assocLaguerre1 n (x : ℂ)‖ ≤ (assocLaguerre1 n (-(x : ℂ))).re := by
    intro n
    unfold assocLaguerre1
    have hre_sum : (∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ j * ((Nat.choose (n + 1) (j + 1) : ℕ) : ℂ) * (-(x : ℂ)) ^ j /
            ((Nat.factorial j : ℕ) : ℂ)).re =
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.choose (n + 1) (j + 1) : ℕ) : ℝ) * x ^ j / ((Nat.factorial j : ℕ) : ℝ) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (-1 : ℂ) ^ j * ((Nat.choose (n + 1) (j + 1) : ℕ) : ℂ) * (-(x : ℂ)) ^ j /
          ((Nat.factorial j : ℕ) : ℂ) =
          ((((Nat.choose (n + 1) (j + 1) : ℕ) : ℝ) * x ^ j / ((Nat.factorial j : ℕ) : ℝ) : ℝ) : ℂ) by
        rw [neg_eq_neg_one_mul (x : ℂ), mul_pow, ← mul_assoc, mul_right_comm ((-1 : ℂ) ^ j),
          ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_mul]
        push_cast; ring, Complex.ofReal_re]
    rw [hre_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hx]
  have hgen := assocLaguerre1_generating_and_regulated_primePow_channel.2.1 (-(x : ℂ)) (ρ : ℂ)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1)
  have hre := Complex.reCLM.hasSum hgen
  have hval : Complex.reCLM ((1 - (ρ : ℂ))⁻¹ ^ 2 * Complex.exp (-(-(x : ℂ) * (ρ : ℂ) / (1 - (ρ : ℂ))))) =
      (1 - ρ)⁻¹ ^ 2 * Real.exp (x * ρ / (1 - ρ)) := by
    change ((1 - (ρ : ℂ))⁻¹ ^ 2 * Complex.exp (-(-(x : ℂ) * (ρ : ℂ) / (1 - (ρ : ℂ))))).re = _
    rw [show -(-(x : ℂ) * (ρ : ℂ) / (1 - (ρ : ℂ))) = (((x * ρ / (1 - ρ) : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_exp, show (1 - (ρ : ℂ))⁻¹ ^ 2 = ((((1 - ρ)⁻¹ ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hval] at hre
  refine ⟨hle, hre.congr_fun fun n => ?_⟩
  symm
  change (assocLaguerre1 n (-(x : ℂ)) * (ρ : ℂ) ^ n).re = _
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem regulatedFTDMLaguerre_joint_summable
    {δ : ℝ} (hδ : 0 < δ) {u : ℂ} (hu : ‖u‖ < δ / (1 + δ))
    (w : ℕ → ℂ) (hw : ∀ m : ℕ, ‖w m‖ ≤ 1) :
    Summable (fun p : ℕ × ℕ => ‖regulatedFTDMLaguerreCoeff w δ p.2 p.1 * u ^ p.2‖) := by
  have hu1 : ‖u‖ < 1 := (shiftedMobiusS_re_gt_one_of_ball hδ hu).2
  have h1u_pos : 0 < 1 - ‖u‖ := by linarith
  have hratio_lt : ‖u‖ / (1 - ‖u‖) < δ := by
    rw [div_lt_iff₀ h1u_pos]
    have hmul := (lt_div_iff₀ (by linarith : 0 < 1 + δ)).mp hu
    linarith
  set σ : ℝ := 1 + δ - ‖u‖ / (1 - ‖u‖)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith
  have hΛ_sum : Summable (fun m : ℕ => ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ_gt1])).norm
  have hrow_sum : ∀ m : ℕ,
      Summable (fun n : ℕ => ‖regulatedFTDMLaguerreCoeff w δ n m * u ^ n‖) ∧
      (∑' n : ℕ, ‖regulatedFTDMLaguerreCoeff w δ n m * u ^ n‖) ≤
        (1 - ‖u‖)⁻¹ ^ 2 * ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m‖ := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [regulatedFTDMLaguerreCoeff, ↓reduceIte, zero_mul, norm_zero, tsum_zero, LSeries.term,
        mul_zero]
      exact ⟨summable_zero, le_rfl⟩
    · have hm0 : m ≠ 0 := hm_pos.ne'
      have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
      obtain ⟨hle_n, hhas_n⟩ := assocLaguerre1_neg_real_hasSum hlog_nn (norm_nonneg u) hu1
      set C_m : ℝ := ‖-w m * (singleSourceVonMangoldtR m : ℂ) / ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ))‖
      have hC_nn : 0 ≤ C_m := norm_nonneg _
      have hterm_le : ∀ n : ℕ,
          ‖regulatedFTDMLaguerreCoeff w δ n m * u ^ n‖ ≤
            C_m * ((assocLaguerre1 n (-(Real.log (m : ℝ) : ℂ))).re * ‖u‖ ^ n) := fun n => by
        simp only [regulatedFTDMLaguerreCoeff, hm0, ↓reduceIte]
        rw [norm_mul, norm_mul, norm_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hle_n n) (pow_nonneg (norm_nonneg u) n)) hC_nn
      have hmaj := hhas_n.mul_left C_m
      have hsum_row : Summable (fun n : ℕ => ‖regulatedFTDMLaguerreCoeff w δ n m * u ^ n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj.summable
      refine ⟨hsum_row, ?_⟩
      have hts_le : (∑' n : ℕ, ‖regulatedFTDMLaguerreCoeff w δ n m * u ^ n‖) ≤
          C_m * ((1 - ‖u‖)⁻¹ ^ 2 * Real.exp (Real.log (m : ℝ) * ‖u‖ / (1 - ‖u‖))) := by
        rw [← hmaj.tsum_eq]
        exact hsum_row.tsum_le_tsum hterm_le hmaj.summable
      refine hts_le.trans ?_
      have hexp_eq : Real.exp (Real.log (m : ℝ) * ‖u‖ / (1 - ‖u‖)) = (m : ℝ) ^ (‖u‖ / (1 - ‖u‖)) := by
        rw [Real.rpow_def_of_pos hmR_pos, mul_div_assoc]
      have hC_le : C_m ≤ ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (1 + δ) := by
        dsimp only [C_m]
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1, norm_div, norm_mul, norm_neg,
          show ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ)) = ((((m : ℝ) ^ (1 + δ) : ℝ) : ℂ)) by
            rw [show (m : ℂ) = ((m : ℝ) : ℂ) from rfl, ← Complex.ofReal_cpow hmR_pos.le],
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (Real.rpow_nonneg hmR_pos.le _)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw m))
          (Real.rpow_nonneg hmR_pos.le _)
      have hL_term : ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m‖ =
          ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ σ := by
        simp only [LSeries.term, hm0, ↓reduceIte, norm_div,
          show ((m : ℂ) ^ (σ : ℂ)) = ((((m : ℝ) ^ σ : ℝ) : ℂ)) by
            rw [show (m : ℂ) = ((m : ℝ) : ℂ) from rfl, ← Complex.ofReal_cpow hmR_pos.le],
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (Real.rpow_nonneg hmR_pos.le _)]
      rw [hexp_eq, hL_term]
      have hrpow_div : (m : ℝ) ^ (‖u‖ / (1 - ‖u‖)) / (m : ℝ) ^ (1 + δ) = ((m : ℝ) ^ σ)⁻¹ := by
        rw [← Real.rpow_sub hmR_pos, ← Real.rpow_neg hmR_pos.le]
        congr 1; dsimp only [σ]; ring
      calc C_m * ((1 - ‖u‖)⁻¹ ^ 2 * (m : ℝ) ^ (‖u‖ / (1 - ‖u‖)))
          ≤ (ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ (1 + δ)) *
              ((1 - ‖u‖)⁻¹ ^ 2 * (m : ℝ) ^ (‖u‖ / (1 - ‖u‖))) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = (1 - ‖u‖)⁻¹ ^ 2 * (ArithmeticFunction.vonMangoldt m *
              ((m : ℝ) ^ (‖u‖ / (1 - ‖u‖)) / (m : ℝ) ^ (1 + δ))) := by ring
        _ = (1 - ‖u‖)⁻¹ ^ 2 * (ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ σ) := by
            rw [hrpow_div, div_eq_mul_inv]
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun m => (hrow_sum m).1, ?_⟩
  exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
    (fun m => (hrow_sum m).2) (hΛ_sum.mul_left ((1 - ‖u‖)⁻¹ ^ 2))

/-- **`GRH2b.4` (Absolute Summability, Full Fubini Swap & `6! = 720` Bisection on Every `n`-th Coefficient):**
    For every `δ > 0`, bounded twist `w` (`∀ m, ‖w m‖ ≤ 1`), `u` with `‖u‖ < δ / (1 + δ)`, and `n : ℕ`:
    1. **Absolute `m`-Summability:** `Summable (fun m => ‖regulatedFTDMLaguerreCoeff w δ n m‖)`;
    2. **Exact `6! = 720` Bisection & $L^1$ Contraction on `primeLaguerreTotalCoeff w δ n`:**
       `primeLaguerreTotalCoeff w δ n = primeLaguerrePrefix6Fact w δ n + primeLaguerreWave6Fact w δ n`
       AND `‖primeLaguerrePrefix6Fact w δ n‖ + ‖primeLaguerreWave6Fact w δ n‖ ≤ ∑' m, ‖regulatedFTDMLaguerreCoeff w δ n m‖`;
    3. **Exact Fubini Power-Series Identity on `‖u‖ < δ / (1 + δ)`:**
       `HasSum (fun n => primeLaguerreTotalCoeff w δ n * u ^ n) (∑' m, regulatedFTDMChannelTerm w δ u m)`. -/
theorem primeLaguerre_joint_summable_fubini_and_6fact_bisection
    {δ : ℝ} (hδ : 0 < δ) (w : ℕ → ℂ) (hw : ∀ m : ℕ, ‖w m‖ ≤ 1) :
    (∀ n : ℕ, Summable (fun m : ℕ => ‖regulatedFTDMLaguerreCoeff w δ n m‖)) ∧
    (∀ n : ℕ,
      primeLaguerreTotalCoeff w δ n =
        primeLaguerrePrefix6Fact w δ n + primeLaguerreWave6Fact w δ n ∧
      ‖primeLaguerrePrefix6Fact w δ n‖ + ‖primeLaguerreWave6Fact w δ n‖ ≤
        ∑' m : ℕ, ‖regulatedFTDMLaguerreCoeff w δ n m‖) ∧
    (∀ {u : ℂ}, ‖u‖ < δ / (1 + δ) →
      HasSum (fun n : ℕ => primeLaguerreTotalCoeff w δ n * u ^ n)
        (∑' m : ℕ, regulatedFTDMChannelTerm w δ u m)) := by
  have hsum_n : ∀ n : ℕ, Summable (fun m : ℕ => ‖regulatedFTDMLaguerreCoeff w δ n m‖) := by
    intro n
    set ρ : ℝ := δ / (2 * (1 + δ))
    have hρ_pos : 0 < ρ := div_pos hδ (by linarith)
    have hρ_lt : ‖(ρ : ℂ)‖ < δ / (1 + δ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      dsimp only [ρ]
      have h1 : 0 < δ / (1 + δ) := div_pos hδ (by linarith)
      have h1δ : 1 + δ ≠ 0 := by linarith
      have heq : δ / (2 * (1 + δ)) = (δ / (1 + δ)) / 2 := by field_simp [h1δ]
      rw [heq]; linarith
    have hjoint := regulatedFTDMLaguerre_joint_summable hδ hρ_lt w hw
    have hjoint_swap : Summable (fun p : ℕ × ℕ => ‖regulatedFTDMLaguerreCoeff w δ p.1 p.2 * (ρ : ℂ) ^ p.1‖) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hjoint
    have hcol : Summable (fun m : ℕ => ‖regulatedFTDMLaguerreCoeff w δ n m * (ρ : ℂ) ^ n‖) :=
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hjoint_swap).1 n
    have hρn_ne : ρ ^ n ≠ 0 := pow_ne_zero n hρ_pos.ne'
    refine (hcol.mul_right (ρ ^ n)⁻¹).congr fun m => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      mul_assoc, mul_inv_cancel₀ hρn_ne, mul_one]
  refine ⟨hsum_n, fun n => ?_, ?_⟩
  · have hbis := lighthouse_bisection_conservation_and_contraction lighthouseFactorial6Anchor (hsum_n n)
    exact ⟨hbis.1, hbis.2.2⟩
  · intro u hu
    have hu1 : ‖u‖ < 1 := (shiftedMobiusS_re_gt_one_of_ball hδ hu).2
    have hjoint_norm := regulatedFTDMLaguerre_joint_summable hδ hu w hw
    have hjoint : Summable (fun p : ℕ × ℕ => regulatedFTDMLaguerreCoeff w δ p.2 p.1 * u ^ p.2) :=
      Summable.of_norm hjoint_norm
    have hrow : ∀ m : ℕ, HasSum (fun n : ℕ => regulatedFTDMLaguerreCoeff w δ n m * u ^ n)
        (regulatedFTDMChannelTerm w δ u m) := fun m =>
      regulatedFTDMChannelTerm_hasSum_laguerre w δ hu1 m
    have hts_swap : (∑' p : ℕ × ℕ, regulatedFTDMLaguerreCoeff w δ p.2 p.1 * u ^ p.2) =
        ∑' m : ℕ, regulatedFTDMChannelTerm w δ u m := by
      rw [hjoint.tsum_prod' (fun m => (hrow m).summable)]
      exact tsum_congr fun m => (hrow m).tsum_eq
    have hcol_sum : ∀ n : ℕ,
        HasSum (fun m : ℕ => regulatedFTDMLaguerreCoeff w δ n m * u ^ n)
          (primeLaguerreTotalCoeff w δ n * u ^ n) := fun n =>
      (Summable.of_norm (hsum_n n)).hasSum.mul_right (u ^ n)
    have hswap2 : Summable (fun p : ℕ × ℕ => regulatedFTDMLaguerreCoeff w δ p.1 p.2 * u ^ p.1) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hjoint
    have hhas_col := hswap2.hasSum.prod_fiberwise hcol_sum
    have htot_eq : (∑' p : ℕ × ℕ, regulatedFTDMLaguerreCoeff w δ p.1 p.2 * u ^ p.1) =
        ∑' m : ℕ, regulatedFTDMChannelTerm w δ u m := by
      rw [← hts_swap]
      exact Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (fun p => regulatedFTDMLaguerreCoeff w δ p.2 p.1 * u ^ p.2)
    rw [htot_eq] at hhas_col
    exact hhas_col

-- ============================================================================
-- SECTION 2 (`GRH2b.5`): TERM-BY-TERM WELD & ARCHIMEDEAN-FREE PURE 6!-BISECTED
--            PRIME-POWER RH & FULL MULTI-CHARACTER GRH EQUIVALENCE CAPSTONE!
-- ============================================================================

private theorem originTaylorCoeff_eq_of_hasSum_on_ball {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hc : ∀ u ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ => c n * u ^ n) (f u)) :
    ∀ n : ℕ, originTaylorCoeff f n = c n := by
  have hp1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (originTaylorCoeff f)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with u hu
    rw [zero_add]
    have ht := Complex.hasSum_taylorSeries_on_ball hf hu
    refine ht.congr_fun fun n => ?_
    change u ^ n • (FormalMultilinearSeries.ofScalars ℂ (originTaylorCoeff f) n fun _ => 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, sub_zero, mul_one]
    unfold originTaylorCoeff; ring
  have hp2 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with u hu
    rw [zero_add]
    refine (hc u hu).congr_fun fun n => ?_
    change u ^ n • (FormalMultilinearSeries.ofScalars ℂ c n fun _ => 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have heq : originTaylorCoeff f = c :=
    FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ (hp1.eq_formalMultilinearSeries hp2)
  intro n
  exact congrFun heq n

private theorem limsup_le_one_iff_radius_ge_one (c : ℕ → ℂ) :
    limsup (fun n : ℕ => ((‖c n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 ↔
      1 ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  have hch := (FormalMultilinearSeries.ofScalars ℂ c).radius_inv_eq_limsup
  have hnorm : ∀ n : ℕ, ‖FormalMultilinearSeries.ofScalars ℂ c n‖₊ = ‖c n‖₊ := fun n => by
    ext; exact FormalMultilinearSeries.ofScalars_norm ℂ c n
  simp_rw [hnorm] at hch
  rw [← hch]
  simp

private theorem radius_ge_one_of_analyticOn_unitDisk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (originTaylorCoeff f)).radius := by
  set p := FormalMultilinearSeries.ofScalars ℂ (originTaylorCoeff f)
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr_lt1 : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
  have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    exact hr_lt1
  have hsum := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hmem
  have htend : Tendsto (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
    have ht0 := hsum.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht0
    refine ht0.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm ℂ (originTaylorCoeff f) n]
    dsimp only [originTaylorCoeff]
    simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg]
    ring
  exact p.le_radius_of_tendsto htend

private theorem limsup_add_le_one_iff_of_analytic {a b : ℕ → ℂ}
    (ha : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    limsup (fun n : ℕ => ((‖a n + b n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 ↔
      limsup (fun n : ℕ => ((‖b n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 := by
  change limsup (fun n : ℕ => ((‖(a + b) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 ↔ _
  rw [limsup_le_one_iff_radius_ge_one (a + b), limsup_le_one_iff_radius_ge_one b,
    FormalMultilinearSeries.ofScalars_add]
  set pa := FormalMultilinearSeries.ofScalars ℂ a
  set pb := FormalMultilinearSeries.ofScalars ℂ b
  constructor
  · intro hab
    have hneg : 1 ≤ (-pa).radius := by rw [FormalMultilinearSeries.radius_neg]; exact ha
    have hmin : 1 ≤ min (pa + pb).radius (-pa).radius := le_min hab hneg
    have hrew : pb = (pa + pb) + (-pa) := by abel
    rw [hrew]
    exact hmin.trans (FormalMultilinearSeries.min_radius_le_radius_add (pa + pb) (-pa))
  · intro hb
    exact (le_min ha hb).trans (FormalMultilinearSeries.min_radius_le_radius_add pa pb)

/-- **`GRH2b.5` (Exact Term-by-Term Li ↔ Archimedean + `6! = 720`-Bisected Prime Laguerre Weld
    & Archimedean-Free Pure Prime-Power RH / Full Multi-Character GRH Equivalences):**
    1. **Exact Primitive Character Term-by-Term Identity:** For every `2 ≤ N`, primitive `χ`, `δ > 0`, and `n : ℕ`:
       `liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n
          = originTaylorCoeff (archimedeanCharLogDeriv N a δ) n
            + (primeLaguerrePrefix6Fact (fun m => χ m) δ n + primeLaguerreWave6Fact (fun m => χ m) δ n)`;
    2. **Exact Principal `ξ` Term-by-Term Identity:** For every `δ > 0` and `n : ℕ`:
       `liLogDerivCoeff (shiftedXiUnitDiskH δ) n
          = originTaylorCoeff (archimedeanXiLogDerivNoPole δ) n
            + (xiPoleClearCoeff δ n + primeLaguerrePrefix6Fact (fun _ => 1) δ n + primeLaguerreWave6Fact (fun _ => 1) δ n)`;
    3. **Archimedean-Free Pure `6! = 720`-Bisected Prime-Power RH Equivalence:**
       `RiemannHypothesisTarget ↔ ∀ δ > 0, limsup ‖xiPoleClearCoeff δ n + prefix_720 + wave_720‖^{1/n} ≤ 1`;
    4. **Archimedean-Free Pure `6! = 720`-Bisected Prime-Power Multi-Character GRH Equivalence:**
       `GeneralizedRiemannHypothesisTarget` holds if and only if BOTH the pole-cleared `6! = 720`-bisected
       principal `ζ` limsup AND every primitive character's pure `6! = 720`-bisected prime-power Laguerre
       limsup are `≤ 1` for every `δ > 0` (ZERO Gamma/digamma terms remaining!). -/
theorem grh_and_rh_iff_6fact_bisected_prime_laguerre_limsup :
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ,
        let a : ℂ := if χ.Even then 0 else 1
        liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n =
          originTaylorCoeff (archimedeanCharLogDeriv N a δ) n +
            (primeLaguerrePrefix6Fact (fun m => χ m) δ n +
              primeLaguerreWave6Fact (fun m => χ m) δ n)) ∧
    (∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ,
      liLogDerivCoeff (shiftedXiUnitDiskH δ) n =
        originTaylorCoeff (archimedeanXiLogDerivNoPole δ) n +
          (xiPoleClearCoeff δ n +
            primeLaguerrePrefix6Fact (fun _ => 1) δ n +
            primeLaguerreWave6Fact (fun _ => 1) δ n)) ∧
    (RiemannHypothesisTarget ↔
      ∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefix6Fact (fun _ => 1) δ n +
              primeLaguerreWave6Fact (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      (∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefix6Fact (fun _ => 1) δ n +
              primeLaguerreWave6Fact (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖primeLaguerrePrefix6Fact (fun m => χ m) δ n +
                primeLaguerreWave6Fact (fun m => χ m) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1)) := by
  have hchar_coeff : ∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ,
        let a : ℂ := if χ.Even then 0 else 1
        liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n =
          originTaylorCoeff (archimedeanCharLogDeriv N a δ) n +
            (primeLaguerrePrefix6Fact (fun m => χ m) δ n +
              primeLaguerreWave6Fact (fun m => χ m) δ n) := by
    intro N _ hN2 χ h_prim δ hδ n
    dsimp only
    set aR : ℝ := if χ.Even then 0 else 1
    have haR_nn : 0 ≤ aR := by dsimp only [aR]; split_ifs <;> norm_num
    have haC : (if χ.Even then (0 : ℂ) else 1) = (aR : ℂ) := by
      dsimp only [aR]; split_ifs <;> simp
    rw [haC]
    set r : ℝ := δ / (1 + δ)
    have hr_pos : 0 < r := div_pos hδ (by linarith)
    have hr_le1 : r ≤ 1 := ((div_lt_one (by linarith : 0 < 1 + δ)).mpr (by linarith)).le
    have harch_an := (archimedean_digamma_analyticOn_unitDisk hδ).1 N haR_nn
    have hchar_an := shifted_absorbers_analytic_and_grh_iff_all_delta_limsup.2.1 hN2 h_prim hδ
    have hH_nz_ball : ∀ u ∈ Metric.ball (0 : ℂ) r, shiftedCharUnitDiskH N χ δ u ≠ 0 := by
      intro u hu
      have hu_lt : ‖u‖ < δ / (1 + δ) := by simpa [Metric.mem_ball] using hu
      have hs_re := (shiftedMobiusS_re_gt_one_of_ball hδ hu_lt).1
      have hs0 : shiftedMobiusS δ u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; linarith
      have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
      have hχ_ne1 : χ ≠ 1 := fun h => by
        rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
      unfold shiftedCharUnitDiskH
      rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim _).1]
      have hL_ne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hs_re.le
      have hc_ne : DirichletCharacter.completedLFunction χ (shiftedMobiusS δ u) ≠ 0 := fun h0 => hL_ne (by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inl hs0), h0, zero_div])
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0) hc_ne
    have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_le1
    have hlog_diff : DifferentiableOn ℂ
        (fun u => deriv (shiftedCharUnitDiskH N χ δ) u / shiftedCharUnitDiskH N χ δ u) (Metric.ball 0 r) :=
      fun u hu => ((hchar_an.1.differentiableOn.deriv Metric.isOpen_ball).mono hsub u hu).div
        (hchar_an.1.differentiableOn.mono hsub u hu) (hH_nz_ball u hu)
    have hfub := primeLaguerre_joint_summable_fubini_and_6fact_bisection hδ (fun m => χ m) (fun m => χ.norm_le_one _)
    have hsum_on_ball : ∀ u ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun k : ℕ =>
            (originTaylorCoeff (archimedeanCharLogDeriv N (aR : ℂ) δ) k +
              primeLaguerreTotalCoeff (fun m => χ m) δ k) * u ^ k)
          (deriv (shiftedCharUnitDiskH N χ δ) u / shiftedCharUnitDiskH N χ δ u) := by
      intro u hu
      have hu_lt : ‖u‖ < δ / (1 + δ) := by simpa [Metric.mem_ball] using hu
      have hpt := (shifted_logDeriv_exact_pointwise_decomposition hδ hu_lt).1 hN2 h_prim
      dsimp only at hpt
      rw [haC] at hpt
      rw [hpt]
      have hs_arch : HasSum (fun k => originTaylorCoeff (archimedeanCharLogDeriv N (aR : ℂ) δ) k * u ^ k)
          (archimedeanCharLogDeriv N (aR : ℂ) δ u) := by
        have ht := Complex.hasSum_taylorSeries_on_ball harch_an.differentiableOn (hsub hu)
        refine ht.congr_fun fun k => ?_
        unfold originTaylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
      exact (hs_arch.add (hfub.2.2 hu_lt)).congr_fun fun k => by ring
    have heq := originTaylorCoeff_eq_of_hasSum_on_ball hr_pos hlog_diff hsum_on_ball n
    rw [show liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n =
        originTaylorCoeff (fun u => deriv (shiftedCharUnitDiskH N χ δ) u / shiftedCharUnitDiskH N χ δ u) n from rfl,
      heq, (hfub.2.1 n).1]
  have hxi_coeff : ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ,
      liLogDerivCoeff (shiftedXiUnitDiskH δ) n =
        originTaylorCoeff (archimedeanXiLogDerivNoPole δ) n +
          (xiPoleClearCoeff δ n +
            primeLaguerrePrefix6Fact (fun _ => 1) δ n +
            primeLaguerreWave6Fact (fun _ => 1) δ n) := by
    intro δ hδ n
    set r : ℝ := δ / (1 + δ)
    have hr_pos : 0 < r := div_pos hδ (by linarith)
    have hr_le1 : r ≤ 1 := ((div_lt_one (by linarith : 0 < 1 + δ)).mpr (by linarith)).le
    have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_le1
    have harch_an := (archimedean_digamma_analyticOn_unitDisk hδ).2
    have hxi_an := shifted_absorbers_analytic_and_grh_iff_all_delta_limsup.1 hδ
    have hH_nz_ball : ∀ u ∈ Metric.ball (0 : ℂ) r, shiftedXiUnitDiskH δ u ≠ 0 := by
      intro u hu
      have hu_lt : ‖u‖ < δ / (1 + δ) := by simpa [Metric.mem_ball] using hu
      have hs_re := (shiftedMobiusS_re_gt_one_of_ball hδ hu_lt).1
      have hs0 : shiftedMobiusS δ u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; linarith
      have hs1 : shiftedMobiusS δ u ≠ 1 := fun h => by rw [h, Complex.one_re] at hs_re; linarith
      unfold shiftedXiUnitDiskH
      rw [completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]
      have hz_ne := riemannZeta_ne_zero_of_one_le_re hs_re.le
      have hc_ne : completedRiemannZeta (shiftedMobiusS δ u) ≠ 0 := fun h0 => hz_ne (by
        rw [riemannZeta_def_of_ne_zero hs0, h0, zero_div])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) hc_ne
    have hlog_diff : DifferentiableOn ℂ
        (fun u => deriv (shiftedXiUnitDiskH δ) u / shiftedXiUnitDiskH δ u) (Metric.ball 0 r) :=
      fun u hu => ((hxi_an.1.differentiableOn.deriv Metric.isOpen_ball).mono hsub u hu).div
        (hxi_an.1.differentiableOn.mono hsub u hu) (hH_nz_ball u hu)
    have hfub := primeLaguerre_joint_summable_fubini_and_6fact_bisection hδ (fun _ => 1) (fun _ => by simp)
    have hsum_on_ball : ∀ u ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun k : ℕ =>
            (originTaylorCoeff (archimedeanXiLogDerivNoPole δ) k +
              (xiPoleClearCoeff δ k + primeLaguerreTotalCoeff (fun _ => 1) δ k)) * u ^ k)
          (deriv (shiftedXiUnitDiskH δ) u / shiftedXiUnitDiskH δ u) := by
      intro u hu
      have hu_lt : ‖u‖ < δ / (1 + δ) := by simpa [Metric.mem_ball] using hu
      have hpt := shifted_logDeriv_exact_pointwise_decomposition hδ hu_lt
      rw [hpt.2.1, add_assoc]
      have hs_arch : HasSum (fun k => originTaylorCoeff (archimedeanXiLogDerivNoPole δ) k * u ^ k)
          (archimedeanXiLogDerivNoPole δ u) := by
        have ht := Complex.hasSum_taylorSeries_on_ball harch_an.differentiableOn (hsub hu)
        refine ht.congr_fun fun k => ?_
        unfold originTaylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
      exact (hs_arch.add (hpt.2.2.add (hfub.2.2 hu_lt))).congr_fun fun k => by ring
    have heq := originTaylorCoeff_eq_of_hasSum_on_ball hr_pos hlog_diff hsum_on_ball n
    rw [show liLogDerivCoeff (shiftedXiUnitDiskH δ) n =
        originTaylorCoeff (fun u => deriv (shiftedXiUnitDiskH δ) u / shiftedXiUnitDiskH δ u) n from rfl,
      heq, (hfub.2.1 n).1, add_assoc]
  have hrh_iff : RiemannHypothesisTarget ↔
      ∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefix6Fact (fun _ => 1) δ n +
              primeLaguerreWave6Fact (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 := by
    rw [shifted_absorbers_analytic_and_grh_iff_all_delta_limsup.2.2.1]
    refine forall_congr' fun δ => forall_congr' fun hδ => ?_
    simp_rw [hxi_coeff hδ]
    exact limsup_add_le_one_iff_of_analytic
      (radius_ge_one_of_analyticOn_unitDisk (archimedean_digamma_analyticOn_unitDisk hδ).2)
  have hchar_iff : ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ↔
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖primeLaguerrePrefix6Fact (fun m => χ m) δ n +
                primeLaguerreWave6Fact (fun m => χ m) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) := by
    intro N _ hN2 χ h_prim
    rw [shifted_absorbers_analytic_and_grh_iff_all_delta_limsup.2.2.2 hN2 h_prim]
    refine forall_congr' fun δ => forall_congr' fun hδ => ?_
    set aR : ℝ := if χ.Even then 0 else 1
    have haR_nn : 0 ≤ aR := by dsimp only [aR]; split_ifs <;> norm_num
    have haC : (if χ.Even then (0 : ℂ) else 1) = (aR : ℂ) := by
      dsimp only [aR]; split_ifs <;> simp
    have hcoeff_δ : ∀ n : ℕ, liLogDerivCoeff (shiftedCharUnitDiskH N χ δ) n =
        originTaylorCoeff (archimedeanCharLogDeriv N (aR : ℂ) δ) n +
          (primeLaguerrePrefix6Fact (fun m => χ m) δ n +
            primeLaguerreWave6Fact (fun m => χ m) δ n) := fun n => by
      have hc := hchar_coeff hN2 h_prim hδ n
      dsimp only at hc; rw [haC] at hc; exact hc
    simp_rw [hcoeff_δ]
    exact limsup_add_le_one_iff_of_analytic
      (radius_ge_one_of_analyticOn_unitDisk ((archimedean_digamma_analyticOn_unitDisk hδ).1 N haR_nn))
  refine ⟨hchar_coeff, hxi_coeff, hrh_iff, ?_⟩
  rw [generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.2,
    ← riemannHypothesisTarget_iff_unitDisk_nonzero, hrh_iff]
  refine and_congr Iff.rfl ?_
  refine forall_congr' fun N => forall_congr' fun _ => forall_congr' fun hN2 =>
    forall_congr' fun χ => forall_congr' fun h_prim => ?_
  rw [← generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.1 N hN2 χ h_prim]
  exact hchar_iff N hN2 χ h_prim

end

#print axioms primeLaguerre_joint_summable_fubini_and_6fact_bisection
#print axioms grh_and_rh_iff_6fact_bisected_prime_laguerre_limsup

end ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanLaguerreWeld
