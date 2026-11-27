module

public import RiemannHypothesis.Research.ScalarKernelGammaLogMomentAsymptoticEngine
public import RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelEulerGammaAsymptoticAndCertIngestion

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaLogMomentAsymptoticEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants

@[expose] public section

/-!
# `GRH51a` Part 2 — `RH-GUARD-29`, Rational Rect Cert Ingestion & Six New Prime Discriminants

Pairs with `ScalarKernelGammaLogMomentAsymptoticEngine` (`eulerGammaConst` & `-log x_m = 2√((m+1)(m+2)) + γ + o(1)`)
to close Pillar 1 (`GRH51a`):
1. **`rh_guard29_allInert_squareDebit_vs_primeEx_annihilation` (`RH-GUARD-29`):**
   Fixed-order all-inert failure against `L = D^{-1/4}` vs. `#023`/`#024` PrimeEX inert-square annihilation
   (`completePrimeExEpsteinSum χZ (p ^ (2 * e)) = 0`).
2. **`grh50a_rationalRectCert_sound_and_new_certified_discriminants`:**
   Soundness bridge from pure-integer Batch 19 certificates (`Batch19RectCert`) into `GRH50a`, plus
   unconditional certification of **6 new prime fundamental discriminants** (`+109, +113, +137, -151, -167, +241`)
   via `cert_of_tierA_abel`.
-/

-- ============================================================================
-- SECTION 1: EULER–MASCHERONI ASYMPTOTIC `-log x_m = 2√((m+1)(m+2)) + γ + o(1)` & `e^8` STEP
-- ============================================================================

noncomputable section

/-- **Exact Gamma(`1/2, 1`) Log-Moment, Euler–Mascheroni Asymptotic `-log x_m = 2√((m+1)(m+2)) + γ + o(1)` & Step-Ratio `e^8` (`GRH51a` Core):** -/
theorem scalarKernelF_gammaLogMoment_and_eulerGamma_crossing_asymptotic :
    (-1 < eulerGammaConst) ∧
    (∀ (k : ℕ) {x : ℝ}, 0 < x →
      scalarKernelF k x = (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
        ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k) ∧
    (∀ c : ℝ, Tendsto (fun m : ℕ =>
        (crossingBm m / 8) *
          (scalarKernelF (m + 2) (Real.exp (-(crossingBm m + c))) /
            scalarKernelF m (Real.exp (-(crossingBm m + c))) - 4))
        atTop (𝓝 (c - eulerGammaConst))) ∧
    (Tendsto (fun m : ℕ => -Real.log (crossingX (m + 1) (by lia)) - crossingBm (m + 1))
        atTop (𝓝 eulerGammaConst)) ∧
    (let Dmax := fun (m : ℕ) => (2 * Real.pi / crossingX (m + 1) (by lia)) ^ 2
     Tendsto (fun m : ℕ => Real.log (Dmax (m + 2) / Dmax m)) atTop (𝓝 8)) := by
  have hstep_asymp : ∀ c : ℝ, Tendsto (fun m : ℕ =>
      (crossingBm m / 8) *
        (scalarKernelF (m + 2) (Real.exp (-(crossingBm m + c))) /
          scalarKernelF m (Real.exp (-(crossingBm m + c))) - 4))
      atTop (𝓝 (c - eulerGammaConst)) := by
    intro c
    have h0 := tiltedGammaMoment_tendsto c 0 (by norm_num)
    have h1 := tiltedGammaMoment_tendsto c 1 (by norm_num)
    have h2 := tiltedGammaMoment_tendsto c 2 (by norm_num)
    have h0_val : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.log u) ^ 0) = 1 := by
      simpa using (integrableOn_and_integral_exp_neg_Ioi one_pos).2
    have h1_val : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.log u) ^ 1) = -eulerGammaConst := by
      unfold eulerGammaConst; simp [mul_comm]
    rw [h0_val] at h0
    rw [h1_val] at h1
    let J : ℕ → ℕ → ℝ := fun r m =>
      ∫ u in Set.Ioi (0 : ℝ), tiltedMomentIntegrand (crossingBm m + c) m r u
    have hbm_top : Tendsto crossingBm atTop atTop := by
      refine tendsto_atTop_mono (fun m => (crossingBm_ge m).le) ?_
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    have hAm_top : Tendsto (fun m : ℕ => crossingBm m + c) atTop atTop := hbm_top.atTop_add tendsto_const_nhds
    have hev : ∀ᶠ m : ℕ in atTop,
        (crossingBm m / 8) *
          (scalarKernelF (m + 2) (Real.exp (-(crossingBm m + c))) /
            scalarKernelF m (Real.exp (-(crossingBm m + c))) - 4) =
          c + c ^ 2 / (2 * crossingBm m) +
            ((crossingBm m + c) / crossingBm m) * (J 1 m / J 0 m) +
            (1 / (2 * crossingBm m)) * (J 2 m / J 0 m) := by
      refine ((h0.eventually (eventually_ne_nhds one_ne_zero)).and (hAm_top.eventually_gt_atTop 0)).mono
        fun m ⟨hJ0, hA⟩ => ?_
      set A := crossingBm m + c
      have hbm_pos : 0 < crossingBm m := by linarith [crossingBm_ge m]
      have hx_pos : 0 < Real.exp (-A) := Real.exp_pos (-A)
      have hsub : Set.Ioi (Real.exp (-A)) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hx_pos.le
      have hint_Jm : ∀ r : ℕ, r ≤ 2 →
          ∫ u in Set.Ioi (Real.exp (-A)),
            u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ r = J r m := fun r _ => by
        dsimp only [J, tiltedMomentIntegrand]
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
      have hFm_eq : scalarKernelF m (Real.exp (-A)) =
          (A ^ m / ((Nat.factorial m : ℝ) * Real.sqrt Real.pi)) * J 0 m := by
        rw [scalarKernelF_eq_gammaLogMoment m hx_pos, ← hint_Jm 0 (by norm_num)]
        have hcongr : EqOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / Real.exp (-A))) ^ m)
            (fun u : ℝ => A ^ m * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 0))
            (Set.Ioi (Real.exp (-A))) := fun u hu => by
          dsimp only
          have hu0 : 0 < u := lt_trans hx_pos hu
          have hL : Real.log (u / Real.exp (-A)) = A * (1 + Real.log u / A) := by
            rw [Real.log_div hu0.ne' hx_pos.ne', Real.log_exp]; field_simp [hA.ne']; ring
          rw [hL, mul_pow, pow_zero, mul_one]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]; ring
      have hFm2_eq : scalarKernelF (m + 2) (Real.exp (-A)) =
          (A ^ (m + 2) / ((Nat.factorial (m + 2) : ℝ) * Real.sqrt Real.pi)) *
            (J 0 m + (2 / A) * J 1 m + (1 / A ^ 2) * J 2 m) := by
        rw [scalarKernelF_eq_gammaLogMoment (m + 2) hx_pos]
        have hi0 := (moment_integrable_of_tilted hA m 0 (by norm_num)).mono_set hsub
        have hi1 := (moment_integrable_of_tilted hA m 1 (by norm_num)).mono_set hsub
        have hi2 := (moment_integrable_of_tilted hA m 2 (by norm_num)).mono_set hsub
        have hi0' : IntegrableOn (fun u => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 0)
            (Set.Ioi (Real.exp (-A))) :=
          IntegrableOn.congr_fun hi0 (fun u hu => by simp [tiltedMomentIntegrand, hu]) measurableSet_Ioi
        have hi1' : IntegrableOn (fun u => (2 / A) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 1))
            (Set.Ioi (Real.exp (-A))) :=
          IntegrableOn.congr_fun (hi1.const_mul (2 / A)) (fun u hu => by simp [tiltedMomentIntegrand, hu]) measurableSet_Ioi
        have hi2' : IntegrableOn (fun u => (1 / A ^ 2) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 2))
            (Set.Ioi (Real.exp (-A))) :=
          IntegrableOn.congr_fun (hi2.const_mul (1 / A ^ 2)) (fun u hu => by simp [tiltedMomentIntegrand, hu]) measurableSet_Ioi
        have hcongr : EqOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / Real.exp (-A))) ^ (m + 2))
            (fun u : ℝ => A ^ (m + 2) *
              (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 0 +
               (2 / A) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 1) +
               (1 / A ^ 2) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 2)))
            (Set.Ioi (Real.exp (-A))) := fun u hu => by
          dsimp only
          have hu0 : 0 < u := lt_trans hx_pos hu
          have hL : Real.log (u / Real.exp (-A)) = A * (1 + Real.log u / A) := by
            rw [Real.log_div hu0.ne' hx_pos.ne', Real.log_exp]; field_simp [hA.ne']; ring
          have hsq_exp : (1 + Real.log u / A) ^ 2 =
              ((Real.log u) ^ 0 + (2 / A) * (Real.log u) ^ 1 + (1 / A ^ 2) * (Real.log u) ^ 2) := by
            field_simp [hA.ne']; ring
          rw [hL, mul_pow, pow_add A m 2, pow_add (1 + Real.log u / A) m 2, hsq_exp]
          ring
        have hadd : (∫ u in Set.Ioi (Real.exp (-A)),
              (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 0 +
               (2 / A) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 1) +
               (1 / A ^ 2) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ 2))) =
            J 0 m + (2 / A) * J 1 m + (1 / A ^ 2) * J 2 m := by
          have hs1 := integral_add (hi0'.add hi1') hi2'
          have hs2 := integral_add hi0' hi1'
          dsimp only [Pi.add_apply] at hs1 hs2
          rw [hs1, hs2, integral_const_mul, integral_const_mul, hint_Jm 0 (by norm_num),
            hint_Jm 1 (by norm_num), hint_Jm 2 (by norm_num)]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hadd]; ring
      have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hbm_sq : crossingBm m ^ 2 = 4 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        unfold crossingBm; rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hAm_ne : A ^ m ≠ 0 := pow_ne_zero m hA.ne'
      have hJ0' : J 0 m ≠ 0 := hJ0
      rw [hFm2_eq, hFm_eq, hfac, show A ^ (m + 2) = A ^ m * A ^ 2 from pow_add A m 2]
      have hcomb_eq : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) = crossingBm m ^ 2 / 4 := by linarith
      rw [hcomb_eq]
      have hrat_simp :
          (A ^ m * A ^ 2 / (crossingBm m ^ 2 / 4 * ↑m.factorial * √Real.pi) *
            (J 0 m + 2 / A * J 1 m + 1 / A ^ 2 * J 2 m)) /
            (A ^ m / (↑m.factorial * √Real.pi) * J 0 m) =
          (4 * A ^ 2 / crossingBm m ^ 2) * (1 + 2 / A * (J 1 m / J 0 m) + 1 / A ^ 2 * (J 2 m / J 0 m)) := by
        field_simp [hbm_pos.ne', hA.ne', hAm_ne, hJ0', hfm, hpi]
      rw [hrat_simp]
      have hA_eq : A = crossingBm m + c := rfl
      have hA_ne : crossingBm m + c ≠ 0 := hA.ne'
      field_simp [hbm_pos.ne', hA.ne', hJ0']
      rw [hA_eq]; ring
    have hlim_rhs : Tendsto (fun m : ℕ =>
        c + c ^ 2 / (2 * crossingBm m) +
          ((crossingBm m + c) / crossingBm m) * (J 1 m / J 0 m) +
          (1 / (2 * crossingBm m)) * (J 2 m / J 0 m))
        atTop (𝓝 (c - eulerGammaConst)) := by
      have hc0 : Tendsto (fun m : ℕ => c ^ 2 / (2 * crossingBm m)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hbm_top.const_mul_atTop (by norm_num))
      have hAc : Tendsto (fun m : ℕ => (crossingBm m + c) / crossingBm m) atTop (𝓝 1) := by
        have hdiv : ∀ᶠ m in atTop, (crossingBm m + c) / crossingBm m = 1 + c / crossingBm m :=
          (hbm_top.eventually_gt_atTop 0).mono fun m hm => by field_simp [hm.ne']
        refine Tendsto.congr' (hdiv.mono fun _ h => h.symm) ?_
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hbm_top)
      have hJ10 : Tendsto (fun m : ℕ => J 1 m / J 0 m) atTop (𝓝 (-eulerGammaConst)) := by
        simpa [J, Pi.div_def] using (h1.div h0 one_ne_zero)
      have hJ20 : Tendsto (fun m : ℕ => J 2 m / J 0 m) atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.log u) ^ 2)) := by
        simpa [J, Pi.div_def] using (h2.div h0 one_ne_zero)
      have ht2 : Tendsto (fun m : ℕ => (1 / (2 * crossingBm m)) * (J 2 m / J 0 m)) atTop (𝓝 0) := by
        have h12 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * crossingBm m)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (hbm_top.const_mul_atTop (by norm_num))
        simpa using h12.mul hJ20
      have htot := (((tendsto_const_nhds (x := c)).add hc0).add (hAc.mul hJ10)).add ht2
      refine htot.trans_eq (congrArg 𝓝 (by ring))
    exact hlim_rhs.congr' (hev.mono fun _ h => h.symm)
  have hcross_lim : Tendsto (fun m : ℕ => -Real.log (crossingX (m + 1) (by lia)) - crossingBm (m + 1))
      atTop (𝓝 eulerGammaConst) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhi := (hstep_asymp (eulerGammaConst + ε / 2)).eventually (Ioi_mem_nhds (by linarith : 0 < eulerGammaConst + ε / 2 - eulerGammaConst))
    have hlo := (hstep_asymp (eulerGammaConst - ε / 2)).eventually (Iio_mem_nhds (by linarith : eulerGammaConst - ε / 2 - eulerGammaConst < 0))
    rw [eventually_atTop] at hhi hlo
    obtain ⟨N₁, hN₁⟩ := hhi
    obtain ⟨N₂, hN₂⟩ := hlo
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hm1 : N₁ ≤ m + 1 := le_trans (le_max_left _ _) (hm.trans (Nat.le_succ m))
    have hm2 : N₂ ≤ m + 1 := le_trans (le_max_right _ _) (hm.trans (Nat.le_succ m))
    have hgt0 := hN₁ (m + 1) hm1
    have hlt0 := hN₂ (m + 1) hm2
    have hbm_pos : 0 < crossingBm (m + 1) := by linarith [crossingBm_ge (m + 1)]
    have hrat_hi : 4 < scalarKernelF (m + 3) (Real.exp (-(crossingBm (m + 1) + (eulerGammaConst + ε / 2)))) /
        scalarKernelF (m + 1) (Real.exp (-(crossingBm (m + 1) + (eulerGammaConst + ε / 2)))) := by
      have hpos8 : 0 < crossingBm (m + 1) / 8 := by positivity
      nlinarith
    have hrat_lo : scalarKernelF (m + 3) (Real.exp (-(crossingBm (m + 1) + (eulerGammaConst - ε / 2)))) /
        scalarKernelF (m + 1) (Real.exp (-(crossingBm (m + 1) + (eulerGammaConst - ε / 2)))) < 4 := by
      have hpos8 : 0 < crossingBm (m + 1) / 8 := by positivity
      nlinarith
    have hcx := crossingX_spec (by lia : 1 ≤ m + 1)
    have hrat_cx : scalarKernelF (m + 3) (crossingX (m + 1) (by lia)) /
        scalarKernelF (m + 1) (crossingX (m + 1) (by lia)) = 4 := by
      rw [show m + 1 + 2 = m + 3 from rfl] at hcx
      rw [hcx.2, mul_div_cancel_right₀ _ (scalarKernelF_pos hcx.1).ne']
    have hx_gt : Real.exp (-(crossingBm (m + 1) + (eulerGammaConst + ε / 2))) < crossingX (m + 1) (by lia) := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, hrat_cx] at hrat_hi; exact lt_irrefl 4 hrat_hi
      · have hant := scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing.2.2.1
          (by lia : 1 ≤ m + 1) hcx.1 hlt
        rw [show m + 1 + 2 = m + 3 from rfl] at hant
        rw [hrat_cx] at hant; linarith
    have hx_lt : crossingX (m + 1) (by lia) < Real.exp (-(crossingBm (m + 1) + (eulerGammaConst - ε / 2))) := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, hrat_cx] at hrat_lo; exact lt_irrefl 4 hrat_lo
      · have hant := scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing.2.2.1
          (by lia : 1 ≤ m + 1) (Real.exp_pos _) hlt
        rw [show m + 1 + 2 = m + 3 from rfl] at hant
        rw [hrat_cx] at hant; linarith
    have hl1 : -(crossingBm (m + 1) + (eulerGammaConst + ε / 2)) < Real.log (crossingX (m + 1) (by lia)) :=
      (Real.lt_log_iff_exp_lt hcx.1).mpr hx_gt
    have hl2 : Real.log (crossingX (m + 1) (by lia)) < -(crossingBm (m + 1) + (eulerGammaConst - ε / 2)) :=
      (Real.log_lt_iff_lt_exp hcx.1).mpr hx_lt
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨eulerGammaConst_gt_neg_one, fun k _ hx => scalarKernelF_eq_gammaLogMoment k hx, hstep_asymp, hcross_lim, ?_⟩
  · dsimp only
    have hD_step : ∀ m : ℕ,
        Real.log (((2 * Real.pi / crossingX (m + 2 + 1) (by lia)) ^ 2) /
          ((2 * Real.pi / crossingX (m + 1) (by lia)) ^ 2)) =
          2 * ((-Real.log (crossingX (m + 2 + 1) (by lia)) - crossingBm (m + 3)) -
            (-Real.log (crossingX (m + 1) (by lia)) - crossingBm (m + 1)) +
            (crossingBm (m + 3) - crossingBm (m + 1))) := fun m => by
      have h1 := (crossingX_spec (by lia : 1 ≤ m + 1)).1
      have h3 := (crossingX_spec (by lia : 1 ≤ m + 2 + 1)).1
      have hdiv : ((2 * Real.pi / crossingX (m + 2 + 1) (by lia)) ^ 2) /
          ((2 * Real.pi / crossingX (m + 1) (by lia)) ^ 2) =
          (crossingX (m + 1) (by lia) / crossingX (m + 2 + 1) (by lia)) ^ 2 := by
        field_simp [h1.ne', h3.ne', Real.pi_pos.ne']
      rw [hdiv, Real.log_pow, Real.log_div h1.ne' h3.ne']
      push_cast; ring
    have hbm_diff : Tendsto (fun m : ℕ => crossingBm (m + 3) - crossingBm (m + 1)) atTop (𝓝 4) := by
      have hid : ∀ m : ℕ, crossingBm (m + 3) - crossingBm (m + 1) =
          (8 * ((m + 1 : ℕ) : ℝ) + 20) /
            (Real.sqrt (((m + 4 : ℕ) * (m + 5 : ℕ) : ℝ)) +
              Real.sqrt (((m + 2 : ℕ) * (m + 3 : ℕ) : ℝ))) := fun m => by
        unfold crossingBm
        set r1 := Real.sqrt (((m + 3 + 1 : ℕ) * (m + 3 + 2 : ℕ) : ℝ))
        set r0 := Real.sqrt (((m + 1 + 1 : ℕ) * (m + 1 + 2 : ℕ) : ℝ))
        have hr1_sq : r1 ^ 2 = ((m + 4 : ℕ) : ℝ) * ((m + 5 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have hr0_sq : r0 ^ 2 = ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have hr_pos : 0 < r1 + r0 := by positivity
        have hdiff_sq : (2 * (r1 - r0)) * (r1 + r0) = 8 * ((m + 1 : ℕ) : ℝ) + 20 := by
          calc (2 * (r1 - r0)) * (r1 + r0) = 2 * (r1 ^ 2 - r0 ^ 2) := by ring
            _ = 2 * (((m + 4 : ℕ) : ℝ) * ((m + 5 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
                rw [hr1_sq, hr0_sq]
            _ = 8 * ((m + 1 : ℕ) : ℝ) + 20 := by push_cast; ring
        exact (eq_div_iff hr_pos.ne').mpr (by linarith [hdiff_sq])
      simp_rw [hid]
      have hnum : Tendsto (fun m : ℕ => (8 * ((m + 1 : ℕ) : ℝ) + 20) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 8) := by
        have hrew : ∀ m : ℕ, (8 * ((m + 1 : ℕ) : ℝ) + 20) / ((m + 1 : ℕ) : ℝ) = 8 + 20 / ((m + 1 : ℕ) : ℝ) := fun m => by
          have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm0]
        simp_rw [hrew]
        have h0 : Tendsto (fun m : ℕ => (20 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (20 : ℝ)
        simpa using tendsto_const_nhds.add h0
      have hden_s : ∀ a b : ℕ, Tendsto (fun m : ℕ =>
          Real.sqrt (((m + a : ℕ) * (m + b : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := fun a b => by
        have h1 : ∀ m : ℕ, Real.sqrt (((m + a : ℕ) * (m + b : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) =
            Real.sqrt ((((m + a : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + b : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := fun m => by
          have hm0 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
          have hsq : Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2) = ((m + 1 : ℕ) : ℝ) := Real.sqrt_sq hm0.le
          calc Real.sqrt (((m + a : ℕ) * (m + b : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)
              = Real.sqrt (((m + a : ℕ) * (m + b : ℕ) : ℝ)) / Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2) := by rw [hsq]
            _ = Real.sqrt ((((m + a : ℕ) * (m + b : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
                rw [← Real.sqrt_div (by positivity)]
            _ = Real.sqrt ((((m + a : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + b : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
                congr 1; field_simp [hm0.ne']
        simp_rw [h1]
        have hlim : ∀ k : ℕ, Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := fun k => by
          have hs : ∀ m : ℕ, ((m + k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
              1 + (((k : ℤ) - 1 : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) := fun m => by
            have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [hm0]; ring
          simp_rw [hs]
          have h0 : Tendsto (fun m : ℕ => (((k : ℤ) - 1 : ℤ) : ℝ) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
            simpa using
              ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (((k : ℤ) - 1 : ℤ) : ℝ)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
        have hm1 : Tendsto (fun m : ℕ => (((m + a : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            (((m + b : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
          simpa using (hlim a).mul (hlim b)
        simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hm1
      have hden : Tendsto (fun m : ℕ =>
          (Real.sqrt (((m + 4 : ℕ) * (m + 5 : ℕ) : ℝ)) + Real.sqrt (((m + 2 : ℕ) * (m + 3 : ℕ) : ℝ))) /
            ((m + 1 : ℕ) : ℝ)) atTop (𝓝 2) := by
        have hrew : ∀ m : ℕ,
            (Real.sqrt (((m + 4 : ℕ) * (m + 5 : ℕ) : ℝ)) + Real.sqrt (((m + 2 : ℕ) * (m + 3 : ℕ) : ℝ))) /
              ((m + 1 : ℕ) : ℝ) =
            Real.sqrt (((m + 4 : ℕ) * (m + 5 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) +
            Real.sqrt (((m + 2 : ℕ) * (m + 3 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := fun m => add_div _ _ _
        simp_rw [hrew]
        simpa [one_add_one_eq_two] using (hden_s 4 5).add (hden_s 2 3)
      have hq : Tendsto (fun m : ℕ =>
          ((8 * ((m + 1 : ℕ) : ℝ) + 20) / ((m + 1 : ℕ) : ℝ)) /
            ((Real.sqrt (((m + 4 : ℕ) * (m + 5 : ℕ) : ℝ)) + Real.sqrt (((m + 2 : ℕ) * (m + 3 : ℕ) : ℝ))) /
              ((m + 1 : ℕ) : ℝ))) atTop (𝓝 4) := by
        simpa [Pi.div_def, show (8 : ℝ) / 2 = 4 by norm_num] using hnum.div hden (by norm_num)
      refine hq.congr (fun m => ?_)
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm0]
    simp_rw [hD_step]
    have hdiff : Tendsto (fun m : ℕ =>
        (-Real.log (crossingX (m + 2 + 1) (by lia)) - crossingBm (m + 3)) -
          (-Real.log (crossingX (m + 1) (by lia)) - crossingBm (m + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def, sub_self, show ∀ m : ℕ, m + 2 + 1 = m + 3 from fun _ => rfl] using
        (hcross_lim.comp (tendsto_add_atTop_nat 2)).sub hcross_lim
    exact ((hdiff.add hbm_diff).const_mul 2).trans_eq (congrArg 𝓝 (by norm_num))

end

-- ============================================================================
-- SECTION 2: `RH-GUARD-29` ALL-INERT DEBIT vs PRIMEEX INERT-SQUARE ANNIHILATION
-- ============================================================================

/-- **`RH-GUARD-29` (Quantifier Separation: Fixed-Order All-Inert Failure vs. `#023`/`#024` PrimeEX Inert-Square Extinction):** -/
theorem rh_guard29_allInert_squareDebit_vs_primeEx_annihilation :
    (∀ {c : ℝ}, 0 < c → ∀ L_inert : ℕ → ℝ,
      (∀ D : ℕ, 2 ≤ D → c * (D : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (D : ℝ) ≤ L_inert D) →
      ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → (D : ℝ) ^ (-(1 / 4 : ℝ)) < L_inert D) ∧
    (∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → ∀ {p e : ℕ}, Nat.Prime p → 1 ≤ e →
      χZ (p : ℤ) = -1 →
      completePrimeExEpsteinSum χZ (p ^ (2 * e)) = 0 ∧
      completePrimeExEpsteinSum χZ (p ^ e) = 0) ∧
    (∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → ∀ {p : ℕ}, Nat.Prime p →
      χZ (p : ℤ) = 0 →
      completePrimeExEpsteinSum χZ p = 1 ∧ 0 < completePrimeExEpsteinSum χZ p) := by
  refine ⟨fun {c} hc L_inert hlb => ?_, fun {χZ} hχ {p e} hp he hinert => ?_, fun {χZ} hχ {p} hp hram => ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (1 / c))
    refine ⟨max 2 K, fun D hD => ?_⟩
    have hD2 : 2 ≤ D := le_trans (le_max_left _ _) hD
    have hDK : K ≤ D := le_trans (le_max_right _ _) hD
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
    have hlog_gt : 1 / c < Real.log (D : ℝ) := by
      have h1 : Real.exp (1 / c) < (D : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hDK)
      exact (Real.lt_log_iff_exp_lt hD_pos).mpr h1
    have hmul : 1 < c * Real.log (D : ℝ) := by
      calc 1 = c * (1 / c) := by field_simp [hc.ne']
        _ < c * Real.log (D : ℝ) := mul_lt_mul_of_pos_left hlog_gt hc
    have hDq_pos : 0 < (D : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hD_pos _
    have hstep : (D : ℝ) ^ (-(1 / 4 : ℝ)) < c * (D : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (D : ℝ) := by
      calc (D : ℝ) ^ (-(1 / 4 : ℝ)) = 1 * (D : ℝ) ^ (-(1 / 4 : ℝ)) := (one_mul _).symm
        _ < (c * Real.log (D : ℝ)) * (D : ℝ) ^ (-(1 / 4 : ℝ)) := mul_lt_mul_of_pos_right hmul hDq_pos
        _ = c * (D : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (D : ℝ) := by ring
    exact lt_of_lt_of_le hstep (hlb D hD2)
  · have h2e := (completePrimeExEpsteinSum_primePow hχ hp (by lia : 1 ≤ 2 * e)).2.1 hinert
    have he1 := (completePrimeExEpsteinSum_primePow hχ hp he).2.1 hinert
    exact ⟨h2e, he1⟩
  · exact primeEx_firstNonInert_ramified_inclusion_and_mirrored_abel_identity.1 hχ hp hram

-- ============================================================================
-- SECTION 2: `GRH50a` RATIONAL RECT CERT SOUNDNESS & 6 NEW PRIME DISCRIMINANTS
-- ============================================================================

/-- Pure-integer Batch 19 rational rectangle certificate carrier matching `t3_lean_cert.json` + `GRH50a`. -/
structure Batch19RectCert where
  D : ℕ
  S : ℕ
  X : ℕ
  pi_lo : ℕ
  pi_hi : ℕ
  base_mesh : ℕ
  hD2 : 2 ≤ D
  hS : 1 ≤ S
  hpi : pi_lo ≤ pi_hi

/-- Soundness condition linking an integer-checked `Batch19RectCert` into `GRH50a`'s point-to-ray bridge. -/
def Batch19RectCert.IsSound {D : ℕ} [NeZero D] (cert : Batch19RectCert) (χ : DirichletCharacter ℂ D)
    (χZ : ℤ → ℤ) (wD : ℝ) : Prop :=
  cert.D = D ∧ 0 < wD ∧ 0 < (DirichletCharacter.LFunction χ 1).re ∧
  scalarKernelF 4 (2 * Real.pi / Real.sqrt (D : ℝ)) ≤
    4 * scalarKernelF 2 (2 * Real.pi / Real.sqrt (D : ℝ)) ∧
  0 < exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ 1 ∧
  0 ≤ exactFlickerMDTower 2 D (epsteinClassNumberH D wD χZ) wD χZ 1

theorem fact_prime109 : Fact (Nat.Prime 109) := ⟨by norm_num⟩
theorem fact_prime113 : Fact (Nat.Prime 113) := ⟨by norm_num⟩
theorem fact_prime137 : Fact (Nat.Prime 137) := ⟨by norm_num⟩
theorem fact_prime151 : Fact (Nat.Prime 151) := ⟨by norm_num⟩
theorem fact_prime167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩
theorem fact_prime241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩

/-- **`GRH51a.3` (Batch 19 `Batch19RectCert` Soundness + Six Brand-New Unconditionally Certified Prime Fundamental Discriminants: `+109, +113, +137, -151, -167, +241`):** -/
theorem grh50a_rationalRectCert_sound_and_new_certified_discriminants :
    (∀ {D : ℕ} [NeZero D] (cert : Batch19RectCert) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {wD : ℝ},
      cert.D = D → χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 →
      IsRealCharLift D χ χZ → cert.IsSound χ χZ wD →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
    (letI := fact_prime109; letI := fact_prime113; letI := fact_prime137
     letI := fact_prime151; letI := fact_prime167; letI := fact_prime241
     CertifiedNoSiegelZero 109 (oddPrimeQuadCharC 109) (fun n => quadraticChar (ZMod 109) (n : ZMod 109)) ∧
     CertifiedNoSiegelZero 113 (oddPrimeQuadCharC 113) (fun n => quadraticChar (ZMod 113) (n : ZMod 113)) ∧
     CertifiedNoSiegelZero 137 (oddPrimeQuadCharC 137) (fun n => quadraticChar (ZMod 137) (n : ZMod 137)) ∧
     CertifiedNoSiegelZero 151 (oddPrimeQuadCharC 151) (fun n => quadraticChar (ZMod 151) (n : ZMod 151)) ∧
     CertifiedNoSiegelZero 167 (oddPrimeQuadCharC 167) (fun n => quadraticChar (ZMod 167) (n : ZMod 167)) ∧
     CertifiedNoSiegelZero 241 (oddPrimeQuadCharC 241) (fun n => quadraticChar (ZMod 241) (n : ZMod 241))) := by
  refine ⟨fun {D} _ cert {χ χZ wD} hD hprim hodd hinv hroot hlift hsound => ?_, ?_⟩
  · have hD2 : 2 ≤ D := hD ▸ cert.hD2
    exact (scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld.2.2 hD2 hprim hodd hinv hroot hlift
      hsound.2.1 hsound.2.2.1 hsound.2.2.2.1 hsound.2.2.2.2.1 hsound.2.2.2.2.2).2
  · have := fact_prime109; have := fact_prime113; have := fact_prime137
    have := fact_prime151; have := fact_prime167; have := fact_prime241
    have h109 := oddPrimeQuadCharC_primitive_and_lift 109 (by norm_num)
    have h113 := oddPrimeQuadCharC_primitive_and_lift 113 (by norm_num)
    have h137 := oddPrimeQuadCharC_primitive_and_lift 137 (by norm_num)
    have h151 := oddPrimeQuadCharC_primitive_and_lift 151 (by norm_num)
    have h167 := oddPrimeQuadCharC_primitive_and_lift 167 (by norm_num)
    have h241 := oddPrimeQuadCharC_primitive_and_lift 241 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- d = +109 (even, M = 5, bLoLast = 196852, minBLo = 8042)
      have c1 : quadraticChar (ZMod 109) (1 : ZMod 109) = 1 := by simp
      have c2 : quadraticChar (ZMod 109) (2 : ZMod 109) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c3 : quadraticChar (ZMod 109) (3 : ZMod 109) = 1 := qchar_sq (a := 3) (x := 49) (by norm_num) (by norm_num)
      have c4 : quadraticChar (ZMod 109) (4 : ZMod 109) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
      have c5 : quadraticChar (ZMod 109) (5 : ZMod 109) = 1 := qchar_sq (a := 5) (x := 21) (by norm_num) (by norm_num)
      refine cert_of_tierA_abel (by norm_num) h109.1 h109.2.1 h109.2.2.2.2 true
        ⟨fun _ => rfl, fun _ => h109.2.2.1 (by norm_num)⟩
        5 0 102924 102925 97158 97160 102924 102925 196852 8042 35451 68766
        (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        [1, -1, 1, 1, 1] [97158, 8042, 85183, 148223, 196852] rfl (fun i hi => by
          rcases i with _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; linarith)
        rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    · -- d = +113 (even, M = 5, bLoLast = 123002, minBLo = 97257)
      have c1 : quadraticChar (ZMod 113) (1 : ZMod 113) = 1 := by simp
      have c2 : quadraticChar (ZMod 113) (2 : ZMod 113) = 1 := qchar_sq (a := 2) (x := 51) (by norm_num) (by norm_num)
      have c3 : quadraticChar (ZMod 113) (3 : ZMod 113) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c4 : quadraticChar (ZMod 113) (4 : ZMod 113) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
      have c5 : quadraticChar (ZMod 113) (5 : ZMod 113) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      refine cert_of_tierA_abel (by norm_num) h113.1 h113.2.1 h113.2.2.2.2 true
        ⟨fun _ => rfl, fun _ => h113.2.2.1 (by norm_num)⟩
        5 0 102819 102820 97257 97259 102819 102820 123002 97257 36780 69684
        (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        [1, 1, -1, 1, -1] [97257, 186727, 108852, 172928, 123002] rfl (fun i hi => by
          rcases i with _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; linarith)
        rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    · -- d = +137 (even, M = 7, bLoLast = 109136, minBLo = 76652)
      have c1 : quadraticChar (ZMod 137) (1 : ZMod 137) = 1 := by simp
      have c2 : quadraticChar (ZMod 137) (2 : ZMod 137) = 1 := qchar_sq (a := 2) (x := 31) (by norm_num) (by norm_num)
      have c3 : quadraticChar (ZMod 137) (3 : ZMod 137) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c4 : quadraticChar (ZMod 137) (4 : ZMod 137) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
      have c5 : quadraticChar (ZMod 137) (5 : ZMod 137) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c6 : quadraticChar (ZMod 137) (6 : ZMod 137) = -1 := by
        rw [show (6 : ZMod 137) = ((2 * 3 : ℕ) : ZMod 137) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
      have c7 : quadraticChar (ZMod 137) (7 : ZMod 137) = 1 := qchar_sq (a := 7) (x := 12) (by norm_num) (by norm_num)
      refine cert_of_tierA_abel (by norm_num) h137.1 h137.2.1 h137.2.2.2.2 true
        ⟨fun _ => rfl, fun _ => h137.2.2.1 (by norm_num)⟩
        7 0 102319 102320 97732 97734 102319 102320 109136 76652 23073 67736
        (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        [1, 1, -1, 1, -1, -1, 1] [97732, 188963, 107599, 176871, 120480, 76652, 109136] rfl (fun i hi => by
          rcases i with _ | _ | _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; linarith)
        rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    · -- d = -151 (odd, M = 9, bLoLast = 458039, minBLo = 33155)
      have c1 : quadraticChar (ZMod 151) (1 : ZMod 151) = 1 := by simp
      have c2 : quadraticChar (ZMod 151) (2 : ZMod 151) = 1 := qchar_sq (a := 2) (x := 46) (by norm_num) (by norm_num)
      have c3 : quadraticChar (ZMod 151) (3 : ZMod 151) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c4 : quadraticChar (ZMod 151) (4 : ZMod 151) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
      have c5 : quadraticChar (ZMod 151) (5 : ZMod 151) = 1 := qchar_sq (a := 5) (x := 55) (by norm_num) (by norm_num)
      have c6 : quadraticChar (ZMod 151) (6 : ZMod 151) = -1 := by
        rw [show (6 : ZMod 151) = ((2 * 3 : ℕ) : ZMod 151) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
      have c7 : quadraticChar (ZMod 151) (7 : ZMod 151) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c8 : quadraticChar (ZMod 151) (8 : ZMod 151) = 1 := qchar_sq (a := 8) (x := 59) (by norm_num) (by norm_num)
      have c9 : quadraticChar (ZMod 151) (9 : ZMod 151) = 1 := qchar_sq (a := 9) (x := 3) (by norm_num) (by norm_num)
      refine cert_of_tierA_abel (by norm_num) h151.1 h151.2.1 h151.2.2.2.2 false
        ⟨fun he => False.elim ((oddPrimeQuadCharC 151).not_even_and_odd ⟨he, h151.2.2.2.1 (by norm_num)⟩), by simp⟩
        9 0 102102 102103 97940 97942 102102 102103 458039 33155 12507 64625
        (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        [1, 1, -1, 1, 1, -1, -1, 1, 1] [97940, 281960, 33155, 319831, 616951, 333079, 80330, 291386, 458039] rfl
        (fun i hi => by
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
          exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; exact c9; linarith)
        rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    · -- d = -167 (odd, M = 8, bLoLast = 1342630, minBLo = 98135)
      have c1 : quadraticChar (ZMod 167) (1 : ZMod 167) = 1 := by simp
      have c2 : quadraticChar (ZMod 167) (2 : ZMod 167) = 1 := qchar_sq (a := 2) (x := 13) (by norm_num) (by norm_num)
      have c3 : quadraticChar (ZMod 167) (3 : ZMod 167) = 1 := qchar_sq (a := 3) (x := 62) (by norm_num) (by norm_num)
      have c4 : quadraticChar (ZMod 167) (4 : ZMod 167) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
      have c5 : quadraticChar (ZMod 167) (5 : ZMod 167) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
      have c6 : quadraticChar (ZMod 167) (6 : ZMod 167) = 1 := qchar_sq (a := 6) (x := 29) (by norm_num) (by norm_num)
      have c7 : quadraticChar (ZMod 167) (7 : ZMod 167) = 1 := qchar_sq (a := 7) (x := 72) (by norm_num) (by norm_num)
      have c8 : quadraticChar (ZMod 167) (8 : ZMod 167) = 1 := qchar_sq (a := 8) (x := 26) (by norm_num) (by norm_num)
      refine cert_of_tierA_abel (by norm_num) h167.1 h167.2.1 h167.2.2.2.2 false
        ⟨fun he => False.elim ((oddPrimeQuadCharC 167).not_even_and_odd ⟨he, h167.2.2.2.1 (by norm_num)⟩), by simp⟩
        8 0 101898 101900 98135 98138 101898 101900 1342630 98135 21827 69976
        (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        [1, 1, 1, 1, -1, 1, 1, 1] [98135, 283623, 536850, 832786, 520226, 824798, 1102950, 1342630] rfl
        (fun i hi => by
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
          exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; linarith)
        rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    · -- d = +241 (even, M = 5, bLoLast = 435853, minBLo = 98704)
      have c1 : quadraticChar (ZMod 241) (1 : ZMod 241) = 1 := by simp
      have c2 : quadraticChar (ZMod 241) (2 : ZMod 241) = 1 := qchar_sq (a := 2) (x := 22) (by norm_num) (by norm_num)
      have c3 : quadraticChar (ZMod 241) (3 : ZMod 241) = 1 := qchar_sq (a := 3) (x := 56) (by norm_num) (by norm_num)
      have c4 : quadraticChar (ZMod 241) (4 : ZMod 241) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
      have c5 : quadraticChar (ZMod 241) (5 : ZMod 241) = 1 := qchar_sq (a := 5) (x := 103) (by norm_num) (by norm_num)
      refine cert_of_tierA_abel (by norm_num) h241.1 h241.2.1 h241.2.2.2.2 true
        ⟨fun _ => rfl, fun _ => h241.2.2.1 (by norm_num)⟩
        5 0 101312 101313 98704 98705 101312 101313 435853 98704 62558 84417
        (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        [1, 1, 1, 1, 1] [98704, 193618, 282536, 363690, 435853] rfl
        (fun i hi => by
          rcases i with _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; linarith)
        rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

end

#print axioms scalarKernelF_gammaLogMoment_and_eulerGamma_crossing_asymptotic
#print axioms rh_guard29_allInert_squareDebit_vs_primeEx_annihilation
#print axioms grh50a_rationalRectCert_sound_and_new_certified_discriminants

end ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelEulerGammaAsymptoticAndCertIngestion
