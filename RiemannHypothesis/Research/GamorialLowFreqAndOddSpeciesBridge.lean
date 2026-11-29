module

public import RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge
public import RiemannHypothesis.Research.RealCharConstructiveTailSignAndFeketeBridge
public import RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GamorialLowFreqAndOddSpeciesBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge

/-! # Lane D (`#11`): Gamorial Low-Frequency Contour Bisection, Odd-Species & `C4-GUARD-1..3`
Formalizes the `C4-Gamorial-LowFreq-v1` bridge:
1. **Finite-Stage `W^2` Odd-Species & Logarithmic-Derivative Slope Law (`P2`):**
   `oddSpeciesWeight`, `oddSpeciesTrace`, `2 O_W = S_W^{(1)} - S_W^{(-1)}`,
   local squarefree odd-factor indicator, `gamorialLogG` radial derivative,
   `(3 / (2 π)) R` asymptotic slope gap, and `S_P^{(-1)} - S - R^2 D_P` cancellation.
2. **Dynamic `P = m^{7/3}` / `m^3` Eq. (7) Tail Envelope (`P2`):**
   along `#05`/`#08`'s `gammaSamplingRadius m`, bounding the Eq. (7) remainder by
   `(π^4 / 270) / m` for `P ≥ m^3` and `(π^4 / 270) m` (`O(√R_m)`) for `P ≥ m^{7/3}`,
   honestly recording that the signed corrected prefix remains the open RH gate.
3. **Low-Frequency Contour Bisection `[0, T_*] ⊔ [T_*, ∞)` & `C4-GUARD-1..3` (`P1`/`P3`/`P4`):**
   `lowFreqCutoff R` exponential tail decay, `s = -2` double-pole masking below `R_*` (`C4-GUARD-1`),
   twisted `χ_{-4}` cutoff sign oscillations at `P ∈ {3, 5, 11}` (`C4-GUARD-2`), and
   `sinh(π |γ| / 2) ≤ ‖sin(π ρ / 2)‖` cosecant damping plus `O(1 / log R)` collar
   sign-change frequency scaling (`C4-GUARD-3`). -/

-- ============================================================================
-- SECTION 1: FINITE-STAGE W^2 ODD-SPECIES & LOGARITHMIC-DERIVATIVE SLOPE LAW
-- ============================================================================

/-- Odd-species finite-stage weight `(a_1(d) - a_{-1}(d)) / 2`. -/
noncomputable def oddSpeciesWeight (d : ℕ) : ℝ :=
  ((primeStepWeight 1 d : ℝ) - (primeStepWeight (-1) d : ℝ)) / 2

/-- Finite-stage odd-species trace `O_W(R) = ∑_{d ∣ W^2} oddSpeciesWeight(d) S_1(R/d)`. -/
noncomputable def oddSpeciesTrace (W : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ (W ^ 2).divisors, oddSpeciesWeight d * baseTraceS1 (R / (d : ℝ))

/-- Exact odd-species identity `2 O_W(R) = S_W^{(1)}(R) - S_W^{(-1)}(R)`. -/
theorem oddSpeciesTrace_eq_half_diff (W : ℕ) (R : ℝ) :
    2 * oddSpeciesTrace W R = stageTraceS_param 1 W R - stageTraceS_param (-1) W R := by
  unfold oddSpeciesTrace stageTraceS_param oddSpeciesWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- Local order sum of `oddSpeciesWeight` selects squarefree `ps`-smooth parts with
    an odd number of distinct prime factors. -/
theorem oddSpecies_local_order (ps : List ℕ) (hnodup : ps.Nodup)
    (hprimes : ∀ p ∈ ps, Nat.Prime p) (n : ℕ) :
    ∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), oddSpeciesWeight d =
      if Squarefree (smoothPart ps n) ∧ Odd (smoothPart ps n).primeFactors.card then 1 else 0 := by
  have h1 : (∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), (primeStepWeight 1 d : ℝ)) =
      if Squarefree (smoothPart ps n) then (1 : ℝ) ^ (smoothPart ps n).primeFactors.card else 0 := by
    have h := congrArg (Int.cast (R := ℝ)) (primeStep_local_order_eq_parametric 1 ps hnodup hprimes n)
    push_cast at h; exact h
  have hm1 : (∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), (primeStepWeight (-1) d : ℝ)) =
      if Squarefree (smoothPart ps n) then (-1 : ℝ) ^ (smoothPart ps n).primeFactors.card else 0 := by
    have h := congrArg (Int.cast (R := ℝ)) (primeStep_local_order_eq_parametric (-1) ps hnodup hprimes n)
    push_cast at h; exact h
  have hsum : ∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), oddSpeciesWeight d =
      ((∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), (primeStepWeight 1 d : ℝ)) -
        (∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), (primeStepWeight (-1) d : ℝ))) / 2 := by
    unfold oddSpeciesWeight; rw [← Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hsum, h1, hm1]
  by_cases hsq : Squarefree (smoothPart ps n)
  · simp only [hsq, true_and, ↓reduceIte, one_pow]
    by_cases hodd : Odd (smoothPart ps n).primeFactors.card
    · simp only [hodd, ↓reduceIte]; rcases hodd with ⟨a, ha⟩
      rw [ha, pow_add, pow_mul]; norm_num
    · have heven : Even (smoothPart ps n).primeFactors.card := (Nat.even_or_odd _).resolve_right hodd
      simp only [hodd, ↓reduceIte]; rcases heven with ⟨a, ha⟩
      rw [ha, ← two_mul, pow_mul]; norm_num
  · simp [hsq]

/-- Finite-stage Gamorial log product `log G_W(R) = ∑_{d ∣ W^2} a_{-1}(d) log(sinh(π R/d)/(π R/d))`. -/
noncomputable def gamorialLogG (W : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ (W ^ 2).divisors, (primeStepWeight (-1) d : ℝ) *
    Real.log (Real.sinh (Real.pi * (R / (d : ℝ))) / (Real.pi * (R / (d : ℝ))))

/-- Exact logarithmic derivative of `gamorialLogG` (`R > 0`, `1 ≤ W`), both in `R`
    (`(R / 2) * d/dR log G_W(R) = S_W^{(-1)}(R)`) and in `u = R^2`
    (`R^2 * d/d(R^2) log G_W(√u) = S_W^{(-1)}(R)`). -/
theorem gamorialLogG_hasDerivAt_and_slope {W : ℕ} (_hW : 1 ≤ W) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (gamorialLogG W) (2 * stageTraceS_param (-1) W R / R) R ∧
    (R / 2) * deriv (gamorialLogG W) R = stageTraceS_param (-1) W R ∧
    HasDerivAt (fun u : ℝ => gamorialLogG W (Real.sqrt u))
      (stageTraceS_param (-1) W R / R ^ 2) (R ^ 2) ∧
    R ^ 2 * deriv (fun u : ℝ => gamorialLogG W (Real.sqrt u)) (R ^ 2) =
      stageTraceS_param (-1) W R := by
  have hterm : ∀ d ∈ (W ^ 2).divisors,
      HasDerivAt (fun r : ℝ => (primeStepWeight (-1) d : ℝ) *
          Real.log (Real.sinh (Real.pi * (r / (d : ℝ))) / (Real.pi * (r / (d : ℝ)))))
        ((primeStepWeight (-1) d : ℝ) * (2 * baseTraceS1 (R / (d : ℝ)) / R)) R := fun d hd => by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    have hd_lin : HasDerivAt (fun r : ℝ => r / (d : ℝ)) (1 / (d : ℝ)) R := by
      simpa using (hasDerivAt_id R).div_const (d : ℝ)
    have hbase := (baseTraceS1_hasDeriv_reflection (R / (d : ℝ)) (div_pos hR hd_pos)).comp R hd_lin
    refine (hbase.const_mul _).congr_deriv ?_
    field_simp [hR.ne', hd_pos.ne']
  have hG : HasDerivAt (gamorialLogG W) (2 * stageTraceS_param (-1) W R / R) R := by
    unfold gamorialLogG
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    unfold stageTraceS_param; rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hsq_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  have hrpow : HasDerivAt (fun u : ℝ => u ^ (1 / 2 : ℝ)) (1 / (2 * R)) (R ^ 2) := by
    refine (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hsq_pos.ne')).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hsq_pos.le,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hR.le]; ring
  have hsqrt_eq : (R ^ 2) ^ (1 / 2 : ℝ) = R := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hR.le]
  have hG' : HasDerivAt (gamorialLogG W) (2 * stageTraceS_param (-1) W R / R) ((R ^ 2) ^ (1 / 2 : ℝ)) := by
    rwa [hsqrt_eq]
  have hG_sq : HasDerivAt (fun u : ℝ => gamorialLogG W (Real.sqrt u))
      (stageTraceS_param (-1) W R / R ^ 2) (R ^ 2) := by
    have hfun : (fun u : ℝ => gamorialLogG W (Real.sqrt u)) =
        fun u : ℝ => gamorialLogG W (u ^ (1 / 2 : ℝ)) := by ext u; rw [Real.sqrt_eq_rpow]
    rw [hfun]; refine (hG'.comp (R ^ 2) hrpow).congr_deriv ?_; field_simp [hR.ne']
  exact ⟨hG, by rw [hG.deriv]; field_simp [hR.ne'], hG_sq, by rw [hG_sq.deriv]; field_simp [hR.ne']⟩

/-- Finite-stage odd-species asymptotic slope `(π / 4)(∏(1 - p^{-2}) - ∏(1 - p^{-1})^2)`. -/
noncomputable def oddSpeciesSlope (W : ℕ) : ℝ :=
  (Real.pi / 4) * ((∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) -
    (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) ^ 2))

/-- Asymptotic odd-species slope and exact gap against `(3 / (2π)) R` on squarefree `W > 1`. -/
theorem oddSpeciesTrace_asymptotic_slope_and_diff {W : ℕ} (hW : 1 < W) (hsq : Squarefree W) :
    Tendsto (fun R : ℝ => oddSpeciesTrace W R / R) atTop (𝓝 (oddSpeciesSlope W)) ∧
    oddSpeciesSlope W - 3 / (2 * Real.pi) =
      (Real.pi / 4) * (((∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2) -
        (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) ^ 2)) ∧
    Tendsto (fun R : ℝ => (oddSpeciesTrace W R - (3 / (2 * Real.pi)) * R) / R) atTop
      (𝓝 (oddSpeciesSlope W - 3 / (2 * Real.pi))) := by
  have h1 := gam_guard_1_zero_weight_sum_and_asymptotic_slope.2.2 1 W hW hsq
  have hm1 := gam_guard_1_zero_weight_sum_and_asymptotic_slope.2.2 (-1) W hW hsq
  have hp1 : (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + ((1 : ℤ) : ℝ) / (p : ℝ))) =
      ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
    Finset.prod_congr rfl fun p _ => by push_cast; ring
  have hpm1 : (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + ((-1 : ℤ) : ℝ) / (p : ℝ))) =
      ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 :=
    Finset.prod_congr rfl fun p _ => by push_cast; ring
  rw [hp1] at h1; rw [hpm1] at hm1
  have hlim : Tendsto (fun R : ℝ => oddSpeciesTrace W R / R) atTop (𝓝 (oddSpeciesSlope W)) := by
    have hdiff := (h1.sub hm1).div_const 2
    rw [show ((Real.pi / 2) * (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) -
        (Real.pi / 2) * (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) ^ 2)) / 2 =
        oddSpeciesSlope W by unfold oddSpeciesSlope; ring] at hdiff
    refine hdiff.congr fun R => ?_
    have ho := oddSpeciesTrace_eq_half_diff W R
    linarith [show (stageTraceS_param 1 W R / R - stageTraceS_param (-1) W R / R) / 2 =
        (stageTraceS_param 1 W R - stageTraceS_param (-1) W R) / (2 * R) by ring,
      show oddSpeciesTrace W R / R = (2 * oddSpeciesTrace W R) / (2 * R) by ring,
      show (2 * oddSpeciesTrace W R) / (2 * R) =
        (stageTraceS_param 1 W R - stageTraceS_param (-1) W R) / (2 * R) by rw [ho]]
  have hgap : oddSpeciesSlope W - 3 / (2 * Real.pi) =
      (Real.pi / 4) * (((∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2) -
        (∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) ^ 2)) := by
    unfold oddSpeciesSlope; field_simp [Real.pi_ne_zero]; ring
  have hsub_lim : Tendsto (fun R : ℝ => (oddSpeciesTrace W R - (3 / (2 * Real.pi)) * R) / R) atTop
      (𝓝 (oddSpeciesSlope W - 3 / (2 * Real.pi))) := by
    refine (hlim.sub_const (3 / (2 * Real.pi))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  exact ⟨hlim, hgap, hsub_lim⟩

/-- Bias-corrected Gamorial log, stage trace, and odd-species trace (`± R^2 D_P`). -/
noncomputable def correctedGamorialLogG (ps : List ℕ) (W : ℕ) (R : ℝ) : ℝ :=
  gamorialLogG W R - R ^ 2 * tailBiasD ps

noncomputable def correctedStageTrace (ps : List ℕ) (W : ℕ) (R : ℝ) : ℝ :=
  stageTraceS_param (-1) W R - R ^ 2 * tailBiasD ps

noncomputable def correctedOddSpeciesTrace (ps : List ℕ) (W : ℕ) (R : ℝ) : ℝ :=
  oddSpeciesTrace W R + R ^ 2 * tailBiasD ps / 2

/-- Exact `S_P^{(-1)} - S - R^2 D_P` cancellation across the radial derivative and odd-species lane. -/
theorem gamorial_bias_derivative_and_odd_species_cancellation
    (ps : List ℕ) {W : ℕ} (hW : 1 ≤ W) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (correctedGamorialLogG ps W) (2 * correctedStageTrace ps W R / R) R ∧
    (R / 2) * deriv (correctedGamorialLogG ps W) R = correctedStageTrace ps W R ∧
    stageTraceS_param (-1) W R - moebiusRadialTrace R - R ^ 2 * tailBiasD ps =
      correctedStageTrace ps W R - moebiusRadialTrace R ∧
    2 * correctedOddSpeciesTrace ps W R =
      stageTraceS_param 1 W R - correctedStageTrace ps W R ∧
    correctedOddSpeciesTrace ps W R - (stageTraceS_param 1 W R - moebiusRadialTrace R) / 2 =
      -(correctedStageTrace ps W R - moebiusRadialTrace R) / 2 := by
  have hG := (gamorialLogG_hasDerivAt_and_slope hW hR).1
  have hbias : HasDerivAt (fun r : ℝ => r ^ 2 * tailBiasD ps) (2 * R * tailBiasD ps) R := by
    simpa using ((hasDerivAt_pow 2 R).mul_const (tailBiasD ps))
  have hcG : HasDerivAt (correctedGamorialLogG ps W) (2 * correctedStageTrace ps W R / R) R := by
    refine (hG.sub hbias).congr_deriv ?_
    unfold correctedStageTrace; field_simp [hR.ne']
  refine ⟨hcG, by rw [hcG.deriv]; field_simp [hR.ne'], ?_, ?_, ?_⟩
  · unfold correctedStageTrace; ring
  · unfold correctedOddSpeciesTrace correctedStageTrace; linarith [oddSpeciesTrace_eq_half_diff W R]
  · unfold correctedOddSpeciesTrace correctedStageTrace; linarith [oddSpeciesTrace_eq_half_diff W R]

-- ============================================================================
-- SECTION 2: DYNAMIC P = m^{7/3} / m^3 EQ. (7) TAIL ENVELOPE (P2)
-- ============================================================================

/-- **Dynamic Eq. (7) Tail Envelope along `#05`/`#08` `gammaSamplingRadius m`:**
    - `P ≥ m^3` gives Eq. (7) tail `≤ (π^4 / 270) / m`.
    - `P^3 ≥ m^7` (`P ≥ m^{7/3}`) gives Eq. (7) tail `≤ (π^4 / 270) m ≤ (π^4 / 180) √R_m`.
    *Honest RH boundary:* bounding the signed corrected prefix itself remains open. -/
theorem eq7_dynamic_gamorial_tail_envelope {m P : ℕ} (hm : 1 ≤ m) (hP : 1 ≤ P) :
    let R := gammaSamplingRadius m
    |(R ^ 4 / 2) * ∑' p : ℕ, (if P < p ∧ Nat.Prime p then
        ∑' n : ℕ, (if 1 ≤ n then (((p : ℝ) * (n : ℝ)) ^ 4)⁻¹ else 0) else 0)| ≤
      (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3) ∧
    (m ^ 3 ≤ P →
      (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3) ≤ (Real.pi ^ 4 / 270) / (m : ℝ)) ∧
    (m ^ 7 ≤ P ^ 3 →
      (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3) ≤ (Real.pi ^ 4 / 270) * (m : ℝ) ∧
      (Real.pi ^ 4 / 270) * (m : ℝ) ≤ (Real.pi ^ 4 / 180) * Real.sqrt R) ∧
    ((m : ℝ) ^ (7 / 3 : ℝ) ≤ (P : ℝ) → m ^ 7 ≤ P ^ 3) := by
  intro R
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hR_bds := gammaSamplingRadius_bounds hm
  have hR_lb : (4 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ R := by
    have h49 : (4 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 / ((m : ℝ) + 1 / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hquad : 0 ≤ 5 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 1 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) hquad]
    exact h49.trans hR_bds.1
  have hR_nn : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (4 / 9 : ℝ) * (m : ℝ) ^ 2).trans hR_lb
  have hR4 : R ^ 4 ≤ (m : ℝ) ^ 8 := by
    calc R ^ 4 ≤ ((m : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ hR_nn hR_bds.2 4
      _ = (m : ℝ) ^ 8 := by ring
  have hpi4_nn : 0 ≤ Real.pi ^ 4 / 90 := by positivity
  refine ⟨eq7_log_tail_remainder_and_honest_rh_boundary.2.2.2 P R hP hR_nn, fun hm3P => ?_,
    fun hm7P => ⟨?_, ?_⟩, fun hrpow => ?_⟩
  · have hP3_ge : (m : ℝ) ^ 9 ≤ (P : ℝ) ^ 3 := by
      have h3 : ((m : ℝ) ^ 3) ^ 3 ≤ (P : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm3P) 3
      linarith [show ((m : ℝ) ^ 3) ^ 3 = (m : ℝ) ^ 9 by ring]
    calc (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3)
        ≤ (Real.pi ^ 4 / 90) * (m : ℝ) ^ 8 / (3 * (m : ℝ) ^ 9) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR4 hpi4_nn)
            (by positivity) (by linarith)
      _ = (Real.pi ^ 4 / 270) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  · have hP3_ge : (m : ℝ) ^ 7 ≤ (P : ℝ) ^ 3 := by
      simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hm7P
    calc (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3)
        ≤ (Real.pi ^ 4 / 90) * (m : ℝ) ^ 8 / (3 * (m : ℝ) ^ 7) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR4 hpi4_nn)
            (by positivity) (by linarith)
      _ = (Real.pi ^ 4 / 270) * (m : ℝ) := by field_simp [hm_pos.ne']; ring
  · have hm_sqrt : (m : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt R := by
      have h23 : (2 / 3 : ℝ) * (m : ℝ) ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 / 3 : ℝ) * (m : ℝ))]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    calc (Real.pi ^ 4 / 270) * (m : ℝ)
        ≤ (Real.pi ^ 4 / 270) * ((3 / 2 : ℝ) * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hm_sqrt (by positivity)
      _ = (Real.pi ^ 4 / 180) * Real.sqrt R := by ring
  · have h3 : ((m : ℝ) ^ (7 / 3 : ℝ)) ^ (3 : ℕ) ≤ (P : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le _) hrpow 3
    rw [← Real.rpow_natCast ((m : ℝ) ^ (7 / 3 : ℝ)) 3, ← Real.rpow_mul hm_pos.le,
      show (7 / 3 : ℝ) * (3 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast] at h3
    exact_mod_cast h3

-- ============================================================================
-- SECTION 3: LOW-FREQUENCY CONTOUR BISECTION & C4-GUARD-1..3
-- ============================================================================

/-- Low-frequency Mellin contour cutoff `T_*(R) = (log R + 2 log log R) / π + 1`. -/
noncomputable def lowFreqCutoff (R : ℝ) : ℝ :=
  (Real.log R + 2 * Real.log (Real.log R)) / Real.pi + 1

/-- **Exponential High-Frequency Contour Tail Decay (`P1`/`P4`):**
    For `e < R`, `exp(-π T_*(R)) ≤ exp(-π) / (R (log R)^2)`, `(R log R) exp(-π T_*/2) = exp(-π/2) √R`,
    and any integrand bounded by `C (R log R) exp(-π t / 2)` on `(T_*, ∞)` integrates to
    at most `C (2/π) exp(-π/2) √R`. -/
theorem lowFreqCutoff_exp_tail_bound {R : ℝ} (hR : Real.exp 1 < R) :
    Real.exp (-Real.pi * lowFreqCutoff R) ≤ Real.exp (-Real.pi) / (R * (Real.log R) ^ 2) ∧
    R * Real.log R * Real.exp (-Real.pi * lowFreqCutoff R / 2) = Real.exp (-Real.pi / 2) * Real.sqrt R ∧
    (R * Real.log R) * ∫ t in Set.Ioi (lowFreqCutoff R), Real.exp (-(Real.pi / 2) * t) =
      (2 / Real.pi) * Real.exp (-Real.pi / 2) * Real.sqrt R ∧
    (∀ (C : ℝ) (g : ℝ → ℝ), 0 ≤ C →
      AEStronglyMeasurable g (volume.restrict (Set.Ioi (lowFreqCutoff R))) →
      (∀ t ∈ Set.Ioi (lowFreqCutoff R), |g t| ≤ C * (R * Real.log R) * Real.exp (-(Real.pi / 2) * t)) →
      |∫ t in Set.Ioi (lowFreqCutoff R), g t| ≤
        C * ((2 / Real.pi) * Real.exp (-Real.pi / 2) * Real.sqrt R)) := by
  have hR_pos : 0 < R := (Real.exp_pos 1).trans hR
  have hlogR_pos : 0 < Real.log R := zero_lt_one.trans (by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hR)
  have hexp_eq : Real.exp (-Real.pi * lowFreqCutoff R) =
      Real.exp (-Real.pi) / (R * (Real.log R) ^ 2) := by
    unfold lowFreqCutoff
    have harg : -Real.pi * ((Real.log R + 2 * Real.log (Real.log R)) / Real.pi + 1) =
        (-Real.pi) + (-(Real.log R)) + (-(2 * Real.log (Real.log R))) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_log hR_pos,
      show (2 : ℝ) * Real.log (Real.log R) = ((2 : ℕ) : ℝ) * Real.log (Real.log R) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hlogR_pos]; ring
  have hhalf_eq : Real.exp (-Real.pi * lowFreqCutoff R / 2) =
      Real.exp (-Real.pi / 2) / (Real.sqrt R * Real.log R) := by
    have hlhs : Real.exp (-Real.pi * lowFreqCutoff R / 2) =
        Real.sqrt (Real.exp (-Real.pi * lowFreqCutoff R)) := by
      rw [show Real.exp (-Real.pi * lowFreqCutoff R) =
          (Real.exp (-Real.pi * lowFreqCutoff R / 2)) ^ 2 by
        rw [← Real.exp_natCast_mul]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
    have hpi_sq : Real.sqrt (Real.exp (-Real.pi)) = Real.exp (-Real.pi / 2) := by
      rw [show Real.exp (-Real.pi) = (Real.exp (-Real.pi / 2)) ^ 2 by
        rw [← Real.exp_natCast_mul]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hlhs, hexp_eq, Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_mul hR_pos.le,
      Real.sqrt_sq hlogR_pos.le, hpi_sq]
  have hcancel : R * Real.log R * Real.exp (-Real.pi * lowFreqCutoff R / 2) =
      Real.exp (-Real.pi / 2) * Real.sqrt R := by
    rw [hhalf_eq]
    have hsq_R : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt hR_pos.le).symm
    have hsq_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
    calc R * Real.log R * (Real.exp (-Real.pi / 2) / (Real.sqrt R * Real.log R))
        = (Real.sqrt R * Real.sqrt R) * Real.log R *
            (Real.exp (-Real.pi / 2) / (Real.sqrt R * Real.log R)) := by rw [← hsq_R]
      _ = Real.exp (-Real.pi / 2) * Real.sqrt R := by field_simp [hsq_ne, hlogR_pos.ne']
  have hint_exp : (R * Real.log R) * ∫ t in Set.Ioi (lowFreqCutoff R), Real.exp (-(Real.pi / 2) * t) =
      (2 / Real.pi) * Real.exp (-Real.pi / 2) * Real.sqrt R := by
    rw [integral_exp_mul_Ioi (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) (lowFreqCutoff R)]
    rw [show -Real.exp (-(Real.pi / 2) * lowFreqCutoff R) / -(Real.pi / 2) =
        (2 / Real.pi) * Real.exp (-Real.pi * lowFreqCutoff R / 2) by
      rw [show -(Real.pi / 2) * lowFreqCutoff R = -Real.pi * lowFreqCutoff R / 2 by ring]
      field_simp [Real.pi_ne_zero]]
    calc (R * Real.log R) * ((2 / Real.pi) * Real.exp (-Real.pi * lowFreqCutoff R / 2))
        = (2 / Real.pi) * (R * Real.log R * Real.exp (-Real.pi * lowFreqCutoff R / 2)) := by ring
      _ = (2 / Real.pi) * Real.exp (-Real.pi / 2) * Real.sqrt R := by rw [hcancel]; ring
  refine ⟨hexp_eq.le, hcancel, hint_exp, fun C g hC hmeas hbd => ?_⟩
  have hdom : IntegrableOn (fun t : ℝ => C * (R * Real.log R) * Real.exp (-(Real.pi / 2) * t))
      (Set.Ioi (lowFreqCutoff R)) :=
    (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) (lowFreqCutoff R)).const_mul _
  have hg_int : IntegrableOn g (Set.Ioi (lowFreqCutoff R)) := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hbd t ht
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in Set.Ioi (lowFreqCutoff R), g t‖
      ≤ ∫ t in Set.Ioi (lowFreqCutoff R), ‖g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (lowFreqCutoff R), C * (R * Real.log R) * Real.exp (-(Real.pi / 2) * t) :=
        setIntegral_mono_on hg_int.norm hdom measurableSet_Ioi fun t ht => by
          rw [Real.norm_eq_abs]; exact hbd t ht
    _ = C * ((R * Real.log R) * ∫ t in Set.Ioi (lowFreqCutoff R), Real.exp (-(Real.pi / 2) * t)) := by
          rw [integral_const_mul]; ring
    _ = C * ((2 / Real.pi) * Real.exp (-Real.pi / 2) * Real.sqrt R) := by rw [hint_exp]

private lemma masking_band_bound {A R R_hi s_hi log_lo : ℝ}
    (hR_pos : 0 < R) (hR_le : R ≤ R_hi) (hA : A ≤ (185 : ℝ) / 10 ^ 11)
    (hlog : log_lo ≤ Real.log R) (hsq_hi : R_hi ≤ s_hi ^ 2) (hs_nn : 0 ≤ s_hi)
    (hnum : ((185 : ℝ) / 10 ^ 11) * (R_hi ^ 2 * s_hi) < 65 * log_lo) :
    A * (R ^ 2 * Real.sqrt R) < 65 * Real.log R := by
  have hsq_le : Real.sqrt R ≤ s_hi := by
    rw [← Real.sqrt_sq hs_nn]; exact Real.sqrt_le_sqrt (hR_le.trans hsq_hi)
  have hprod : R ^ 2 * Real.sqrt R ≤ R_hi ^ 2 * s_hi :=
    mul_le_mul (pow_le_pow_left₀ hR_pos.le hR_le 2) hsq_le (Real.sqrt_nonneg R) (by positivity)
  have hA_mul : A * (R ^ 2 * Real.sqrt R) ≤ ((185 : ℝ) / 10 ^ 11) * (R_hi ^ 2 * s_hi) :=
    mul_le_mul hA hprod (mul_nonneg (sq_nonneg R) (Real.sqrt_nonneg R)) (by norm_num)
  linarith

/-- **`C4-GUARD-1` (`s = -2` Double-Pole Masking on `ζ`):**
    1. For all `R > 0`, `A √R < c_dp (log R) / R^2 ↔ A < c_dp (log R) / R^{5/2}`.
    2. For `c_dp ≥ 65`, `A ≤ 1.85 × 10^{-9}`, and `e ≤ R ≤ 40000` (below `R_* ≈ 43232.65`),
       the `s = -2` double-pole residual strictly dominates `A √R`. -/
theorem c4_guard_1_double_pole_masking :
    (∀ {c_dp A R : ℝ}, 0 < R →
      (A * Real.sqrt R < c_dp * Real.log R / R ^ 2 ↔
        A < c_dp * Real.log R / R ^ (5 / 2 : ℝ))) ∧
    (∀ {c_dp A R : ℝ}, 65 ≤ c_dp → A ≤ (185 : ℝ) / 10 ^ 11 →
      Real.exp 1 ≤ R → R ≤ 40000 →
      A * Real.sqrt R < c_dp * Real.log R / R ^ 2) := by
  have hexp_n : ∀ n : ℕ, Real.exp (n : ℝ) = (Real.exp 1) ^ n := fun n => by
    rw [← Real.exp_natCast_mul, mul_one]
  have h8 : Real.exp 8 < 2981 := by
    simpa [hexp_n 8] using (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)).trans (by norm_num)
  have h10 : Real.exp 10 < 22028 := by
    simpa [hexp_n 10] using (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 10 ≠ 0)).trans (by norm_num)
  refine ⟨fun {c_dp A R} hR => ?_, fun {c_dp A R} hcdp hA hRe hR40 => ?_⟩
  · have hpow52 : R ^ (5 / 2 : ℝ) = R ^ 2 * Real.sqrt R := by
      rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hR, Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [hpow52, lt_div_iff₀ (mul_pos (sq_pos_of_pos hR) (Real.sqrt_pos.mpr hR)), lt_div_iff₀ (sq_pos_of_pos hR)]
    constructor <;> intro h <;> linarith [show A * (R ^ 2 * Real.sqrt R) = (A * Real.sqrt R) * R ^ 2 by ring]
  · have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hRe
    rw [lt_div_iff₀ (sq_pos_of_pos hR_pos)]
    have hlog1 : 1 ≤ Real.log R := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hRe
    have hcomb : A * (R ^ 2 * Real.sqrt R) < 65 * Real.log R := by
      rcases le_or_gt R 2981 with h2981 | h2981
      · exact @masking_band_bound A R 2981 55 1 hR_pos h2981 hA hlog1 (by norm_num) (by norm_num) (by norm_num)
      · rcases le_or_gt R 22028 with h22028 | h22028
        · have hlog8 : 8 ≤ Real.log R := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 8) (h8.le.trans h2981.le)
          exact @masking_band_bound A R 22028 149 8 hR_pos h22028 hA hlog8 (by norm_num) (by norm_num) (by norm_num)
        · have hlog10 : 10 ≤ Real.log R := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) (h10.le.trans h22028.le)
          exact @masking_band_bound A R 40000 200 10 hR_pos hR40 hA hlog10 (by norm_num) (by norm_num) (by norm_num)
    calc (A * Real.sqrt R) * R ^ 2 = A * (R ^ 2 * Real.sqrt R) := by ring
      _ < 65 * Real.log R := hcomb
      _ ≤ c_dp * Real.log R := mul_le_mul_of_nonneg_right hcdp (by linarith)

/-- Non-principal mod-4 real character value `χ_{-4}(n) ∈ {-1, 0, 1}`. -/
def chi4Val (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Twisted `χ_{-4}` prime-cutoff bias `D_P^{(χ_{-4})} = G ∏ (1 - χ_{-4}(p)/p^2)^2 - 1/G`. -/
noncomputable def twistedChi4BiasD (G_cat : ℝ) (ps : List ℕ) : ℝ :=
  G_cat * (ps.map (fun p : ℕ => (1 - chi4Val p / (p : ℝ) ^ 2) ^ 2)).prod - 1 / G_cat

/-- **`C4-GUARD-2` (Twisted `χ_{-4}` Prime-Cutoff Bias Sign Oscillation):**
    For `G_cat ∈ (0.91, 0.92)`, `D_P^{(χ_{-4})}` flips sign repeatedly (`+` at `P = 3`,
    `-` at `P = 5`, `+` at `P = 11`), blocking naive one-sided unsigned transfer. -/
theorem c4_guard_2_chi4_bias_sign_oscillation {G_cat : ℝ}
    (hG_lo : (915 / 1000 : ℝ) < G_cat) (hG_hi : G_cat < (92 / 100 : ℝ)) :
    0 < twistedChi4BiasD G_cat [3] ∧
    twistedChi4BiasD G_cat [3, 5] < 0 ∧
    0 < twistedChi4BiasD G_cat [3, 5, 7, 11] := by
  have hG_pos : 0 < G_cat := lt_trans (by norm_num) hG_lo
  have hinv_lo : 1 / (92 / 100 : ℝ) < 1 / G_cat := one_div_lt_one_div_of_lt hG_pos hG_hi
  have hinv_hi : 1 / G_cat < 1 / (915 / 1000 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hG_lo
  have h3 : (1 - chi4Val 3 / ((3 : ℕ) : ℝ) ^ 2) ^ 2 = (100 / 81 : ℝ) := by norm_num [chi4Val]
  have h5 : (1 - chi4Val 5 / ((5 : ℕ) : ℝ) ^ 2) ^ 2 = (576 / 625 : ℝ) := by norm_num [chi4Val]
  have h7 : (1 - chi4Val 7 / ((7 : ℕ) : ℝ) ^ 2) ^ 2 = (2500 / 2401 : ℝ) := by norm_num [chi4Val]
  have h11 : (1 - chi4Val 11 / ((11 : ℕ) : ℝ) ^ 2) ^ 2 = (14884 / 14641 : ℝ) := by norm_num [chi4Val]
  refine ⟨?_, ?_, ?_⟩ <;> (unfold twistedChi4BiasD; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7, h11]; norm_num at *; nlinarith)

private lemma norm_complex_sin_ge_sinh_im (z : ℂ) : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have htri := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  have hre1 : (-z * Complex.I).re = z.im := by
    simp [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im]
  have hre2 : (z * Complex.I).re = -z.im := by simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at htri
  have habs_sinh : |Real.exp z.im - Real.exp (-z.im)| = 2 * Real.sinh |z.im| := by
    rw [Real.sinh_eq]
    rcases le_total 0 z.im with hz | hz
    · rw [abs_of_nonneg hz, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]; ring
    · rw [abs_of_nonpos hz, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]; ring
  rw [habs_sinh] at htri; linarith

/-- **`C4-GUARD-3` (Exponential High-`γ` Cosecant Damping & `O(1 / log R)` Collar Scaling):**
    1. `sinh(π |γ| / 2) ≤ ‖sin(π (β + i γ) / 2)‖`, giving `‖π / (2 sin(π ρ / 2))‖ ≤ (π/2) / sinh(π |γ| / 2)`
       and `(4π/3) exp(-π |γ| / 2)` for `|γ| ≥ 1`.
    2. Along the Mellin contour, `R^{it} = exp(i t log R)` hits its first `Re = 0` and `Re = -1`
       nodes at `π / (2 log R)` and `π / log R → 0` (`O(1 / log R)` collar sign-change spacing). -/
theorem c4_guard_3_cosecant_high_gamma_damping :
    (∀ β γ : ℝ,
      Real.sinh (Real.pi * |γ| / 2) ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2)‖) ∧
    (∀ β γ : ℝ, γ ≠ 0 →
      0 < Real.sinh (Real.pi * |γ| / 2) ∧
      Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2) ≠ 0 ∧
      ‖(Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2))‖ ≤
        (Real.pi / 2) / Real.sinh (Real.pi * |γ| / 2)) ∧
    (∀ β γ : ℝ, 1 ≤ |γ| →
      ‖(Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2))‖ ≤
        (4 * Real.pi / 3) * Real.exp (-(Real.pi * |γ| / 2))) ∧
    (∀ R : ℝ, 1 < R →
      ((R : ℂ) ^ (((Real.pi / (2 * Real.log R) : ℝ) : ℂ) * Complex.I)).re = 0 ∧
      ((R : ℂ) ^ (((Real.pi / Real.log R : ℝ) : ℂ) * Complex.I)).re = -1) ∧
    Tendsto (fun R : ℝ => Real.pi / Real.log R) atTop (𝓝 0) := by
  have him_val : ∀ β γ : ℝ,
      |((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2).im| = Real.pi * |γ| / 2 := fun β γ => by
    have hdiv2 : (Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2 =
        ((Real.pi * β / 2 : ℝ) : ℂ) + ((Real.pi * γ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiv2]; simp [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have h1 : ∀ β γ : ℝ,
      Real.sinh (Real.pi * |γ| / 2) ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2)‖ := fun β γ => by
    rw [← him_val β γ]; exact norm_complex_sin_ge_sinh_im ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2)
  have h2 : ∀ β γ : ℝ, γ ≠ 0 →
      0 < Real.sinh (Real.pi * |γ| / 2) ∧
      Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2) ≠ 0 ∧
      ‖(Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2))‖ ≤
        (Real.pi / 2) / Real.sinh (Real.pi * |γ| / 2) := fun β γ hγ => by
    have harg_pos : 0 < Real.pi * |γ| / 2 := div_pos (mul_pos Real.pi_pos (abs_pos.mpr hγ)) (by norm_num)
    have hsh_pos : 0 < Real.sinh (Real.pi * |γ| / 2) := Real.sinh_pos_iff.mpr harg_pos
    have hsin_ge := h1 β γ
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2) ≠ 0 := fun hz => by
      rw [hz, norm_zero] at hsin_ge; linarith
    refine ⟨hsh_pos, hsin_ne, ?_⟩
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat,
      show Real.pi / (2 * ‖Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2)‖) =
        (Real.pi / 2) / ‖Complex.sin ((Real.pi : ℂ) * ((β : ℂ) + (γ : ℂ) * Complex.I) / 2)‖ by ring]
    exact div_le_div_of_nonneg_left (by positivity) hsh_pos hsin_ge
  refine ⟨h1, h2, fun β γ hγ1 => ?_, fun R hR => ?_, tendsto_const_nhds.div_atTop Real.tendsto_log_atTop⟩
  · have hγ0 : γ ≠ 0 := by intro h0; subst h0; norm_num at hγ1
    have hpi := Real.pi_pos
    have hexp_pi : 4 < Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]
    have hexp_neg : Real.exp (-2 * (Real.pi * |γ| / 2)) ≤ 1 / 4 := by
      rw [show -2 * (Real.pi * |γ| / 2) = -(Real.pi * |γ|) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      rw [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num]
      exact hexp_pi.le.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right hpi.le hγ1))
    have hsh_lb : (3 / 8 : ℝ) * Real.exp (Real.pi * |γ| / 2) ≤ Real.sinh (Real.pi * |γ| / 2) := by
      rw [Real.sinh_eq, show Real.exp (-(Real.pi * |γ| / 2)) =
          Real.exp (-2 * (Real.pi * |γ| / 2)) * Real.exp (Real.pi * |γ| / 2) by
        rw [← Real.exp_add]; congr 1; ring]
      nlinarith [Real.exp_pos (Real.pi * |γ| / 2)]
    refine (h2 β γ hγ0).2.2.trans ?_
    rw [div_le_iff₀ (Real.sinh_pos_iff.mpr (by positivity))]
    have hprod : ((4 * Real.pi / 3) * Real.exp (-(Real.pi * |γ| / 2))) *
        ((3 / 8 : ℝ) * Real.exp (Real.pi * |γ| / 2)) = Real.pi / 2 := by
      rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    exact hprod.symm.le.trans (mul_le_mul_of_nonneg_left hsh_lb (by positivity))
  · have hR_pos : 0 < R := zero_lt_one.trans hR
    have hlog_pos : 0 < Real.log R := Real.log_pos hR
    have hpow_it : ∀ t : ℝ, (R : ℂ) ^ ((t : ℂ) * Complex.I) =
        Complex.exp (((t * Real.log R : ℝ) : ℂ) * Complex.I) := fun t => by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne'),
        ← Complex.ofReal_log hR_pos.le]
      congr 1; push_cast; ring
    have hcos0 : Real.cos (Real.pi / 2) = 0 := by
      nlinarith [Real.cos_sq_add_sin_sq (Real.pi / 2), Real.sin_pi_div_two]
    refine ⟨?_, ?_⟩
    · rw [hpow_it, show (Real.pi / (2 * Real.log R)) * Real.log R = Real.pi / 2 by field_simp [hlog_pos.ne'],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [hcos0]
    · rw [hpow_it, show (Real.pi / Real.log R) * Real.log R = Real.pi by field_simp [hlog_pos.ne'],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi]
      simp

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GamorialLowFreqAndOddSpeciesBridge
