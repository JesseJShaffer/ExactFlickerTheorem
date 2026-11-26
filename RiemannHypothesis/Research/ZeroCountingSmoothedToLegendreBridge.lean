import RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
import RiemannHypothesis.Research.HemisphereZeroDensityToLegendreBridge
import RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
import LegendreClosure.LegendreSingleSquareShellCapstone
import LegendreClosure.LegendreWaveSumAndPvenFreeWindow
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingSmoothedToLegendreBridge

open Complex MeasureTheory Filter Set
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityToLegendreBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow

export ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
  (backlundMainTerm backlundDyadicInc backlundDyadicInvSqClosedBound
   fejerTent fejerShellWeight hannTent
   smoothedShellPrimeCountSum smoothedShellThetaSum smoothedShellPsiSum
   fejerMellinTransform fejerZeroShellSum
   inghamExp huxleyExp guthMaynardExp densityHypothesisExp
   backlundMainTerm_nonneg_and_strictMono
   backlundMainTerm_dyadic_diff_and_bounds
   backlund_dyadic_inv_sq_summable_and_bound
   fejerShellWeight_bounds_and_support
   smoothedShellPrimeCountSum_le_primeCounting
   fejerMellinTransform_exact_and_quadratic_decay
   smoothed_ibp_eliminates_endpoint_jump
   rh_guard19a_fejer_low_zero_barrier
   grh24_crescent_zero_exclusion_and_damping
   smoothed_allZero_layered_truncation_and_tail_convergence
   zeroDensity_crossovers_and_rh_guard19b
   rh_guard19c_grh24_edge_obstruction)

/-!
# `GRH28` (Lane R1, Part 2): Smoothed Zero-Counting & `GRH24` Crescent Transfer to `#128` Legendre Closure

`LAW-5`-clean (`< 450` lines, zero forbidden tokens or overrides) completion of Lane R1 bridging the
`module` file `ZeroCountingAndSmoothedLegendreDensity` to `GRH27` / `GRH14` / `#128`:
1. **Halved Fejer Main-Term Margin (`oddPowerCap_lt_S_add_half`):** Proves `oddPowerCap S < S + 1 / 2`
   for EVERY `S ≥ 1` (since the Fejer kernel peak `1` and integral `S + 1 / 2` halve the `2S` cap).
2. **`GRH8` Smoothed Odd-Power Bound:** Proves `0 ≤ smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddPowerCap S`.
3. **Smoothed-`ψ` & `GRH24` Zero-Filter Legendre/Anchor Transfer:** Shows any Fejer-smoothed bound
   `< S + 1 / 2 - oddPowerCap S` or `GRH24`-crescent-filtered Southern-Hemisphere zero sum forces a
   prime in `(S², (S+1)²)` and a strict `GRH14` `lcmAnchor` jump, closing `LegendreConjectureTarget`
   and `GRH11` gap consequences whenever verified from `S₀ ≤ 33`.
-/

/-- **`GRH28.4a` (Halved Fejer Main-Term Margin):** `oddPowerCap S < S + 1 / 2` for EVERY `S ≥ 1`. -/
theorem oddPowerCap_lt_S_add_half {S : ℕ} (hS : 1 ≤ S) :
    oddPowerCap S < (S : ℝ) + 1 / 2 := by
  set hi := (S + 1) * (S + 1) - 1
  set L := Nat.log 2 hi
  set E_set := (Finset.Icc 3 L).filter (fun e => e % 2 = 1)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSp1_pos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos S
  have hlog_nn : 0 ≤ Real.log ((S + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by linarith : 1 ≤ S + 1))
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcap_card : oddPowerCap S ≤ (E_set.card : ℝ) * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := by
    unfold oddPowerCap
    have hterm : ∀ e ∈ E_set, (2 : ℝ) / (e : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) ≤
        (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := fun e he => by
      have he3 : (3 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he3) hlog_nn
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hcard_le_half : (E_set.card : ℝ) ≤ (L : ℝ) / 2 := by
    by_cases hL3 : L < 3
    · have hE0 : E_set = ∅ := Finset.filter_eq_empty_iff.mpr fun e he => by
        have := Finset.mem_Icc.mp he; linarith
      rw [hE0, Finset.card_empty, Nat.cast_zero]; positivity
    · have hL_ge3 : 3 ≤ L := Nat.le_of_not_lt hL3
      have hsub : E_set ⊆ (Finset.range ((L - 1) / 2)).image (fun m => 2 * m + 3) := fun e he => by
        obtain ⟨he_icc, he_odd⟩ := Finset.mem_filter.mp he
        obtain ⟨he3, heL⟩ := Finset.mem_Icc.mp he_icc
        have hes : (e - 3) + 3 = e := Nat.sub_add_cancel he3
        have hesL : (L - 1) + 1 = L := Nat.sub_add_cancel (by linarith)
        have h1 : (e - 3) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (e - 3) with h0 | h1'
          · exact h0
          · exfalso
            have hmod : e % 2 = ((e - 3) + 3) % 2 := by rw [hes]
            rw [Nat.add_mod, h1'] at hmod; norm_num at hmod; rw [hmod] at he_odd; cases he_odd
        have he_sub : 2 * ((e - 3) / 2) + 3 = e := by
          have hdm := Nat.div_add_mod (e - 3) 2
          rw [h1, add_zero] at hdm; rw [hdm, hes]
        refine Finset.mem_image.mpr ⟨(e - 3) / 2, Finset.mem_range.mpr ?_, he_sub⟩
        have h2add : (e - 3) + 2 ≤ L - 1 := by
          have hcalc : ((e - 3) + 2) + 1 ≤ (L - 1) + 1 := by
            calc ((e - 3) + 2) + 1 = (e - 3) + 3 := by ring
              _ = e := hes
              _ ≤ L := heL
              _ = (L - 1) + 1 := hesL.symm
          exact Nat.add_le_add_iff_right.mp hcalc
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [Nat.mul_div_le (e - 3) 2])
      have hcle : E_set.card ≤ (L - 1) / 2 :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hnat : 2 * ((L - 1) / 2) ≤ L := (Nat.mul_div_le (L - 1) 2).trans (Nat.sub_le L 1)
      have hR : (2 : ℝ) * (((L - 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
      exact (Nat.cast_le.mpr hcle).trans (by linarith)
  have hlog_Sp1_lt : ∀ K : ℕ, S + 1 ≤ 2 ^ K → Real.log ((S + 1 : ℕ) : ℝ) < (K : ℝ) * (7 / 10 : ℝ) := by
    intro K hK
    rcases Nat.eq_zero_or_pos K with rfl | hK1
    · exfalso; linarith
    · have hle : ((S + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hK
      have h1 : Real.log ((S + 1 : ℕ) : ℝ) ≤ (K : ℝ) * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log hSp1_pos hle
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      nlinarith
  have hband : ∀ (K M : ℕ), 1 ≤ K → 2 ≤ M → S + 1 ≤ 2 ^ K → (S + 1) * (S + 1) ≤ 2 ^ M →
      ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) ≤ (S : ℝ) + 1 / 2 →
      oddPowerCap S < (S : ℝ) + 1 / 2 := by
    intro K M _hK1 hM2 hK hM hbd
    have hhi_pos : 0 < hi := Nat.sub_pos_of_lt (by nlinarith : 1 < (S + 1) * (S + 1))
    have hhi_lt : hi < 2 ^ M := (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos S) (Nat.succ_pos S)) Nat.one_pos).trans_le hM
    have hLM : L ≤ M - 1 := Nat.le_pred_of_lt (Nat.log_lt_of_lt_pow hhi_pos.ne' hhi_lt)
    have hLM_R : (L : ℝ) ≤ (M : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr hLM; rwa [Nat.cast_sub (by linarith : 1 ≤ M), Nat.cast_one] at this
    have hc : (E_set.card : ℝ) ≤ ((M : ℝ) - 1) / 2 := hcard_le_half.trans (by linarith)
    have hcoeff_pos : (0 : ℝ) < ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hcap_lt : oddPowerCap S < ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) :=
      calc oddPowerCap S ≤ (E_set.card : ℝ) * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := hcap_card
        _ ≤ ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num)) hlog_nn
        _ < ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) :=
            mul_lt_mul_of_pos_left (hlog_Sp1_lt K hK) hcoeff_pos
    exact hcap_lt.trans_le hbd
  by_cases hS1 : S = 1
  · subst hS1
    have hL_lt3 : L < 3 := Nat.log_lt_of_lt_pow (by norm_num : hi ≠ 0) (by norm_num [hi] : hi < 2 ^ 3)
    have hE0 : E_set = ∅ := Finset.filter_eq_empty_iff.mpr fun e he => by
      have := (Finset.mem_Icc.mp he).1; have := (Finset.mem_Icc.mp he).2; linarith
    unfold oddPowerCap; change ∑ e ∈ E_set, _ < _; rw [hE0, Finset.sum_empty]; norm_num
  · have hS2 : 2 ≤ S := Nat.lt_of_le_of_ne hS (Ne.symm hS1)
    by_cases hS3 : S ≤ 3
    · exact hband 2 4 (by norm_num) (by norm_num) (by linarith)
        (by calc (S + 1) * (S + 1) ≤ 4 * 4 := Nat.mul_le_mul (by linarith) (by linarith)
              _ ≤ 2 ^ 4 := by norm_num)
        (by have hR : (2 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS2 }; norm_num; linarith)
    · have hS4 : 4 ≤ S := Nat.lt_of_not_ge hS3
      by_cases hS7 : S ≤ 7
      · exact hband 3 6 (by norm_num) (by norm_num) (by linarith)
          (by calc (S + 1) * (S + 1) ≤ 8 * 8 := Nat.mul_le_mul (by linarith) (by linarith)
                _ ≤ 2 ^ 6 := by norm_num)
          (by have hR : (4 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS4 }; norm_num; linarith)
      · have hS8 : 8 ≤ S := Nat.lt_of_not_ge hS7
        by_cases hS15 : S ≤ 15
        · exact hband 4 8 (by norm_num) (by norm_num) (by linarith)
            (by calc (S + 1) * (S + 1) ≤ 16 * 16 := Nat.mul_le_mul (by linarith) (by linarith)
                  _ ≤ 2 ^ 8 := by norm_num)
            (by have hR : (8 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS8 }; norm_num; linarith)
        · have hS16 : 16 ≤ S := Nat.lt_of_not_ge hS15
          by_cases hS31 : S ≤ 31
          · exact hband 5 10 (by norm_num) (by norm_num) (by linarith)
              (by calc (S + 1) * (S + 1) ≤ 32 * 32 := Nat.mul_le_mul (by linarith) (by linarith)
                    _ ≤ 2 ^ 10 := by norm_num)
              (by have hR : (16 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS16 }; norm_num; linarith)
          · have hS32 : 32 ≤ S := Nat.lt_of_not_ge hS31
            by_cases hS65 : S ≤ 65
            · exact hband 7 13 (by norm_num) (by norm_num) (by linarith)
                (by calc (S + 1) * (S + 1) ≤ 66 * 66 := Nat.mul_le_mul (by linarith) (by linarith)
                      _ ≤ 2 ^ 13 := by norm_num)
                (by have hR : (32 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS32 }; norm_num; linarith)
            · have hS66 : 66 ≤ S := Nat.lt_of_not_ge hS65
              by_cases hS256 : S ≤ 256
              · exact hband 9 17 (by norm_num) (by norm_num) (by linarith)
                  (by calc (S + 1) * (S + 1) ≤ 257 * 257 := Nat.mul_le_mul (by linarith) (by linarith)
                        _ ≤ 2 ^ 17 := by norm_num)
                  (by have hR : (66 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS66 }; norm_num; linarith)
              · have hS257 : 257 ≤ S := Nat.lt_of_not_ge hS256
                have h2L_le : (2 : ℝ) ^ L ≤ ((S + 1 : ℕ) : ℝ) ^ 2 := by
                  have hnat : 2 ^ L ≤ (S + 1) ^ 2 := by
                    rw [sq]
                    exact (Nat.pow_log_le_self 2 (Nat.sub_pos_of_lt (by nlinarith : 1 < (S + 1) * (S + 1))).ne').trans
                      (Nat.sub_le _ 1)
                  exact_mod_cast hnat
                have hL_log : (L : ℝ) ≤ 3 * Real.log ((S + 1 : ℕ) : ℝ) := by
                  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) h2L_le
                  rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog
                  rw [← show ((S + 1 : ℕ) : ℝ) = (S : ℝ) + 1 by push_cast; ring] at hlog
                  nlinarith [Nat.cast_nonneg (α := ℝ) L, hlog_nn]
                have hcap_logsq : oddPowerCap S ≤ (Real.log ((S + 1 : ℕ) : ℝ)) ^ 2 :=
                  calc oddPowerCap S ≤ (E_set.card : ℝ) * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := hcap_card
                    _ ≤ (L : ℝ) / 2 * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le_half (by norm_num)) hlog_nn
                    _ ≤ (3 * Real.log ((S + 1 : ℕ) : ℝ)) / 2 * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hlog_nn
                    _ = (Real.log ((S + 1 : ℕ) : ℝ)) ^ 2 := by ring
                set q : ℝ := ((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
                have hq_pos : 0 < q := Real.rpow_pos_of_pos hSp1_pos _
                have hq_gt1 : 1 < q := Real.one_lt_rpow (by exact_mod_cast (by linarith : 1 < S + 1)) (by norm_num)
                have hlog_q : Real.log ((S + 1 : ℕ) : ℝ) < 4 * q := by
                  have h1 : Real.log ((S + 1 : ℕ) : ℝ) = 4 * Real.log q := by
                    dsimp only [q]; rw [Real.log_rpow hSp1_pos]; ring
                  have h2 : Real.log q < q := (Real.log_le_sub_one_of_pos hq_pos).trans_lt (by linarith)
                  linarith
                have hq_sq : q ^ 2 = Real.sqrt ((S + 1 : ℕ) : ℝ) := by
                  dsimp only [q]; rw [← Real.rpow_natCast (((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) 2,
                    ← Real.rpow_mul hSp1_pos.le, Real.sqrt_eq_rpow]; norm_num
                have hlog_sq_lt : (Real.log ((S + 1 : ℕ) : ℝ)) ^ 2 < 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) := by
                  have := pow_lt_pow_left₀ hlog_q hlog_nn (by norm_num : 2 ≠ 0)
                  nlinarith [hq_sq]
                have h16_le : 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) ≤ (S : ℝ) + 1 / 2 := by
                  have hS_r : (257 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS257
                  have hsq_lt : (16 * Real.sqrt ((S + 1 : ℕ) : ℝ)) ^ 2 ≤ ((S : ℝ) + 1 / 2) ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt hSp1_pos.le, Nat.cast_add, Nat.cast_one]
                    nlinarith
                  nlinarith [Real.sqrt_nonneg ((S + 1 : ℕ) : ℝ)]
                linarith

/-- **`GRH28.4b` (`GRH8` Smoothed Odd-Power Shell Identity & `oddPowerCap` Bound):** -/
theorem smoothedShellPsiSum_sub_theta_le_oddPowerCap {S : ℕ} (hS : 1 ≤ S) :
    let hi := (S + 1) * (S + 1) - 1
    let S_all := Finset.Ioo (S * S) ((S + 1) * (S + 1))
    smoothedShellPsiSum S = smoothedShellThetaSum S +
      ∑ n ∈ S_all.filter (fun n => ¬ Nat.Prime n),
        fejerShellWeight S (n : ℝ) * ArithmeticFunction.vonMangoldt n ∧
    0 ≤ smoothedShellPsiSum S - smoothedShellThetaSum S ∧
    smoothedShellPsiSum S - smoothedShellThetaSum S ≤
      (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
        (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) ∧
    smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddPowerCap S := by
  dsimp only; set hi := (S + 1) * (S + 1) - 1; set S_all := Finset.Ioo (S * S) ((S + 1) * (S + 1))
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hab : ((S * S : ℕ) : ℝ) < (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have hw_nn : ∀ n : ℕ, 0 ≤ fejerShellWeight S (n : ℝ) := fun n => (fejerShellWeight_bounds_and_support.1 _ _ (n : ℝ) hab).1
  have hw_le1 : ∀ n : ℕ, fejerShellWeight S (n : ℝ) ≤ 1 := fun n => (fejerShellWeight_bounds_and_support.1 _ _ (n : ℝ) hab).2.1
  have hsm_split : smoothedShellPsiSum S = smoothedShellThetaSum S +
      ∑ n ∈ S_all.filter (fun n => ¬ Nat.Prime n), fejerShellWeight S (n : ℝ) * ArithmeticFunction.vonMangoldt n := by
    unfold smoothedShellPsiSum smoothedShellThetaSum
    rw [← Finset.sum_filter_add_sum_filter_not S_all Nat.Prime]
    congr 1; refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff_nn : 0 ≤ smoothedShellPsiSum S - smoothedShellThetaSum S := by
    rw [hsm_split, add_sub_cancel_left]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (hw_nn n) ArithmeticFunction.vonMangoldt_nonneg
  have hIoc_split : Finset.Ioc 0 hi = Finset.Ioc 0 (S * S) ∪ S_all := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union, S_all, Finset.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ => by by_cases hle : m ≤ S * S; exact Or.inl ⟨h1, hle⟩; exact Or.inr ⟨Nat.lt_of_not_ge hle, by linarith⟩,
      fun hm => by rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨by nlinarith, by linarith⟩⟩
  have hdisj : Disjoint (Finset.Ioc 0 (S * S)) S_all :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Ioc.mp h1).2
  have hunw_diff : (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
      (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) =
      ∑ n ∈ S_all.filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
    have hpd : Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) = ∑ n ∈ S_all, ArithmeticFunction.vonMangoldt n := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.sum_union hdisj, add_sub_cancel_left]
    have htd : Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) = ∑ p ∈ S_all.filter Nat.Prime, Real.log (p : ℝ) := by
      unfold Chebyshev.theta; rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.filter_union,
        Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
    rw [hpd, htd, ← Finset.sum_filter_add_sum_filter_not S_all Nat.Prime]
    have hpr_eq : ∑ p ∈ S_all.filter Nat.Prime, ArithmeticFunction.vonMangoldt p = ∑ p ∈ S_all.filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    rw [hpr_eq]; ring
  have hle_unw : smoothedShellPsiSum S - smoothedShellThetaSum S ≤
      (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
        (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) := by
    rw [hsm_split, add_sub_cancel_left, hunw_diff]
    exact Finset.sum_le_sum fun n _ => by simpa using mul_le_mul_of_nonneg_right (hw_le1 n) ArithmeticFunction.vonMangoldt_nonneg
  have hle_cap : (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
      (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) ≤ oddPowerCap S := by
    have hid := (chebyshev_psi_theta_grh8_grh14_shell_identity hS).1
    have hcap := (oddDepthGeThree_shell_le_oddPowerCap hS).2
    linarith
  exact ⟨hsm_split, hdiff_nn, hle_unw, hle_unw.trans hle_cap⟩

/-- **`GRH28.4c` (Smoothed Shell Prime Existence, `Nat.primeCounting` & `GRH14` Anchor Jump):** -/
theorem smoothed_legendre_prime_and_lcmAnchor_jump {S : ℕ} (hS : 1 ≤ S)
    (hErr : |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddPowerCap S) :
    (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) ∧
    0 < smoothedShellThetaSum S ∧ 0 < smoothedShellPrimeCountSum S ∧
    Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧
    lcmAnchor (S * S) *
      (∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac) <
      lcmAnchor ((S + 1) * (S + 1) - 1) := by
  have hlt := (abs_sub_lt_iff.mp hErr).2
  have hodd := (smoothedShellPsiSum_sub_theta_le_oddPowerCap hS).2.2.2
  have htheta_pos : 0 < smoothedShellThetaSum S := by linarith
  obtain ⟨hcnt_pos, hprime_lt, p, hp_lo, hp_hi, hp_pr⟩ := (smoothedShellPrimeCountSum_le_primeCounting S).2.2.2.2.1 htheta_pos
  have hlcm_lt : lcmAnchor (S * S) *
      (∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac) <
      lcmAnchor ((S + 1) * (S + 1) - 1) := by
    have hgrh14 := (lcmAnchor_legendre_shell_even_cancellation_and_jump S).2.2.1
    set P_shell := ∏ q ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, q
    set M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
    have hP_pos : 0 < P_shell := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
    have hP_ge2 : 2 ≤ P_shell := hp_pr.two_le.trans (Nat.le_of_dvd hP_pos
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp_lo, hp_hi⟩, hp_pr⟩)))
    have hM_pos : 0 < M_shell := Finset.prod_pos fun n hn => by
      obtain ⟨_, r, k, hr, hk, _, rfl⟩ := Finset.mem_filter.mp hn
      exact (Nat.minFac_prime (by have : 2 ≤ r ^ k := le_trans hr.two_le (Nat.le_self_pow (by linarith) r); linarith)).pos
    have hmul_pos : 0 < lcmAnchor (S * S) * M_shell := mul_pos (lcmAnchor_pos (S * S)) hM_pos
    have heq : lcmAnchor ((S + 1) * (S + 1) - 1) = (lcmAnchor (S * S) * M_shell) * P_shell := by
      change lcmAnchor ((S + 1) * (S + 1) - 1) = lcmAnchor (S * S) * P_shell * M_shell at hgrh14
      rw [hgrh14]; ring
    rw [heq]; exact lt_mul_of_one_lt_right hmul_pos (by linarith)
  exact ⟨⟨p, hp_lo, hp_hi, hp_pr⟩, htheta_pos, hcnt_pos, hprime_lt, hlcm_lt⟩

/-- **`GRH28.4d` (`GRH24` Crescent-Filtered Fejer & Sharp Zero-Sum Equivalence + Damping):** -/
theorem grh24_crescent_filtered_zero_sum_split (Z : Finset ℂ) (S : ℕ) (hS : 1 ≤ S)
    (hZ : ∀ ρ ∈ Z, ρ ∈ riemannZetaZeros ∧ InSouthernHemisphere ρ) :
    let a : ℝ := ((S * S : ℕ) : ℝ); let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
    let hi : ℝ := (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
    let Z_filt := Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)))
    Z_filt = Z ∧ fejerZeroShellSum Z_filt a b = fejerZeroShellSum Z a b ∧
    finiteZeroShellSum Z_filt a hi = finiteZeroShellSum Z a hi ∧
    (∀ {T : ℝ}, (∀ ρ ∈ Z, |ρ.im| ≤ T) →
      ‖fejerZeroShellSum Z_filt a b‖ ≤ ∑ ρ ∈ Z,
        9 * ((S : ℝ) + 1 / 2) * a ^ (-(1 / (8000 * Real.log (T + 3)))) /
          (1 + |ρ.im| * (((S : ℝ) + 1 / 2) / b)) ^ 2) := by
  dsimp only; set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  set hi : ℝ := (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
  set Z_filt := Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)))
  obtain ⟨hfilt, hfej⟩ := grh24_crescent_zero_exclusion_and_damping.2 Z a b hZ
  have hfin : finiteZeroShellSum Z_filt a hi = finiteZeroShellSum Z a hi := by dsimp only [Z_filt]; rw [hfilt]
  refine ⟨hfilt, hfej, hfin, fun {T} hT => ?_⟩
  rw [hfej]; unfold fejerZeroShellSum
  refine (norm_sum_le Z _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have ha1 : 1 ≤ a := by dsimp only [a]; exact_mod_cast (by nlinarith : 1 ≤ S * S)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have hD_eq : (b - a) / 2 = (S : ℝ) + 1 / 2 := by dsimp only [a, b]; push_cast; ring
  have hρ_cr := grh24_crescent_zero_exclusion_and_damping.1 (hZ ρ hρ).1 (hZ ρ hρ).2 (hT ρ hρ)
  have hquad := (fejerMellinTransform_exact_and_quadratic_decay (by linarith) hab
    (by linarith [(hZ ρ hρ).2.1]) (hZ ρ hρ).2.2.le).2.2.2
  rw [hD_eq] at hquad
  have hpow_le : a ^ (ρ.re - 1) ≤ a ^ (-(1 / (8000 * Real.log (T + 3)))) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith [hρ_cr.2.1])
  exact hquad.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity))

/-- **`GRH28.4e` (Flagship Global Smoothed / `GRH24` / Sharp Transfer to `#128` Legendre Closure):** -/
theorem legendreConjectureTarget_of_smoothed_or_grh24_zeroSum {S₀ : ℕ} (hS₀ : S₀ ≤ 33)
    (hHypothesis :
      (∀ S : ℕ, S₀ ≤ S →
        |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddPowerCap S) ∨
      (∀ S : ℕ, S₀ ≤ S →
        ∃ (Z : Finset ℂ) (E_rem : ℝ),
          (∀ ρ ∈ Z, ρ ∈ riemannZetaZeros ∧ InSouthernHemisphere ρ) ∧
          let Z_filt := Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)))
          smoothedShellPsiSum S = (S : ℝ) + 1 / 2 -
            (fejerZeroShellSum Z_filt ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ)).re + E_rem ∧
          ‖fejerZeroShellSum Z_filt ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ)‖ + |E_rem| <
            (S : ℝ) + 1 / 2 - oddPowerCap S) ∨
      (∀ S : ℕ, S₀ ≤ S →
        ∃ (Z : Finset ℂ) (E_rem : ℝ),
          (∀ ρ ∈ Z, InSouthernHemisphere ρ) ∧
          Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
            2 * (S : ℝ) - (finiteZeroShellSum Z ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)).re + E_rem ∧
          ‖finiteZeroShellSum Z ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)‖ + |E_rem| <
            2 * (S : ℝ) - oddPowerCap S)) :
    LegendreConjectureTarget ∧
    (∀ {p : ℕ}, p.Prime →
      (∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ q.Prime) ∧
      (∀ primes : List ℕ, (∀ r ∈ primes, 2 ≤ r ∧ r ≤ p) →
        PrimePulseGenerator.PrimePulseGeneratorSource.nextPrimeGapNat primes p ≤ 4 * Nat.sqrt p + 2 ∧
        PrimePulseGenerator.PrimePulseGeneratorSource.nextPrimeNat primes p ≤ p + 4 * Nat.sqrt p + 2)) ∧
    (∀ {g : ℕ}, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
      p₁ ≤ N * N → (N + 1) * (N + 1) ≤ p₂ → ∃ q : ℕ, p₁ < q ∧ q < p₂ ∧ q.Prime) := by
  rcases hHypothesis with hSm | hFejZ | hSharpZ
  · have hLeg : LegendreConjectureTarget := fun S hS1 => by
      by_cases hle32 : S ≤ 32
      · exact legendre_finite_prefix_verified S hS1 hle32
      · exact (smoothed_legendre_prime_and_lcmAnchor_jump hS1 (hSm S (by linarith))).1
    exact ⟨hLeg, fun {p} hp => nextPrime_gap_le_four_sqrt_add_two_of_legendre hLeg hp,
      fun {g} hg => firstIncidenceFloor_of_legendre hLeg hg, (legendre_iff_firstIncidenceFloor_twoN.2.1.mp hLeg)⟩
  · have hLeg : LegendreConjectureTarget := fun S hS1 => by
      by_cases hle32 : S ≤ 32
      · exact legendre_finite_prefix_verified S hS1 hle32
      · obtain ⟨Z, E_rem, _, hExp, hBd⟩ := hFejZ S (by linarith)
        set zsum := fejerZeroShellSum (Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3))))
          ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ)
        have htri : |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| ≤ ‖zsum‖ + |E_rem| := by
          rw [show smoothedShellPsiSum S - ((S : ℝ) + 1 / 2) = -zsum.re + E_rem by linarith]
          calc |-zsum.re + E_rem| ≤ |-zsum.re| + |E_rem| := abs_add_le _ _
            _ = |zsum.re| + |E_rem| := by rw [abs_neg]
            _ ≤ ‖zsum‖ + |E_rem| := by linarith [Complex.abs_re_le_norm zsum]
        exact (smoothed_legendre_prime_and_lcmAnchor_jump hS1 (htri.trans_lt hBd)).1
    exact ⟨hLeg, fun {p} hp => nextPrime_gap_le_four_sqrt_add_two_of_legendre hLeg hp,
      fun {g} hg => firstIncidenceFloor_of_legendre hLeg hg, (legendre_iff_firstIncidenceFloor_twoN.2.1.mp hLeg)⟩
  · exact legendreConjectureTarget_of_shortInterval_psi_or_zeroSum hS₀ (Or.inr (Or.inr hSharpZ))

#print axioms oddPowerCap_lt_S_add_half
#print axioms smoothedShellPsiSum_sub_theta_le_oddPowerCap
#print axioms smoothed_legendre_prime_and_lcmAnchor_jump
#print axioms grh24_crescent_filtered_zero_sum_split
#print axioms legendreConjectureTarget_of_smoothed_or_grh24_zeroSum

end ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingSmoothedToLegendreBridge
