import AnalyticLiftedTensor
import AnalyticRayScreen
import AnalyticBankBudget
import AnalyticTowerGain
import AnalyticSignedHead
import AnalyticShortWindow
import AnalyticInternalCost
import AnalyticPivotRates
import AnalyticTerminalPower
import ReciprocalBankScale
import RankRulerSchedule
import CrossingRulerThreshold
import LayeredBank
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
noncomputable section

variable {N : ℕ}

theorem phase_bank_size (hl : 4000000000 ≤ Nat.log 2 N) :
    32 ≤ phaseFactor N ∧ 2000 ≤ Real.log (phaseFactor N) := by
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hr,hh,_⟩ := rank_bank_cost hl
  have hs := (Nat.le_self_pow (by norm_num : (100:ℕ) ≠ 0) _).trans (rank_power_fits hu)
  exact ⟨hr.trans hs,hh.trans (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hr))
    (by exact_mod_cast hs))⟩

theorem phase_ray_accuracy (hl : 568000 ≤ Nat.log 2 N) :
    let F := phaseFactor N
    let A := shortStart N
    let L := innerShiftLength N
    let T := (L:ℝ) * ↑(2*N-L:ℕ) * internalPrice N A
    let C := (L:ℝ) * N * Real.log N / 200
    ∀ m : ℕ, 1 ≤ m → m ≤ F → |rayRead N A L (gridBit m) - T/m| ≤ C/F := by
  intro F A L T C m hm hm'
  have h1 : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) hl)
  have hp : 0 < (F:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hf)
  obtain ⟨_,h2,_,h3⟩ := shifted_strip_room hl
  have hc : 2*N-L+L ≤ 2*N := (Nat.sub_add_cancel (by
    linarith only [h2,Nat.zero_le N] : innerShiftLength N ≤ 2*N)).le
  have hn := Real.log_natCast_nonneg N
  have hbill : F * |m * internalRead N A L (fun j =>
      Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge.b_pulse_z j m) - T| ≤ C := by
    unfold T
    rw [internal_pulse_sum N A L hm]
    apply le_of_mul_le_mul_left _ hp
    rw [←mul_assoc,←sq]
    refine (internal_source_error hf he hs hm hm' hc).trans ?_
    have hw : 15200*((Nat.log 2 N:ℝ)+2)*N ≤ (F:ℝ)*L := by exact_mod_cast h3
    unfold C sourceRate
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg (Nat.cast_nonneg N) hn)]
  rw [ray_grid_bit _ _ _ hm]
  apply le_trans _ ((le_div_iff₀' hp).mpr hbill)
  have hv : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans_eq ?_
  rw [←abs_of_pos h1,←abs_mul,abs_of_pos h1,mul_sub,mul_div_cancel₀ _ h1.ne']

theorem phase_cube_gain (hl : 4000000000 ≤ Nat.log 2 N) :
    headGain (phaseFactor N ^ 3) ≤ 51/8 * Real.log (phaseFactor N) := by
  obtain ⟨hf,hh⟩ := phase_bank_size hl
  have hm := Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) (phaseFactor N)
  have hg := tower_gain (hf.trans hm) (hh.trans (Real.log_le_log
    (by exact_mod_cast (Nat.zero_lt_of_lt hf)) (by exact_mod_cast hm)))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hg
  linarith only [hg]

theorem phase_ray_gate (hl : 4000000000 ≤ Nat.log 2 N) :
    let F := phaseFactor N
    let L := innerShiftLength N
    headGain (F^3) * internalRead N (shortStart N) L (waveGate (F^3) 1) ≤
      11 * ((L:ℝ) * N * Real.log N / 200) := by
  let F := phaseFactor N
  let L := innerShiftLength N
  let T := (L:ℝ) * ↑(2*N-L:ℕ) * internalPrice N (shortStart N)
  let C := (L:ℝ) * N * Real.log N / 200
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hf,hlf⟩ := phase_bank_size hl
  obtain ⟨ha,hb⟩ := internal_price_bound hu
  have hp : 0 < (F:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hf)
  have hn := Real.log_natCast_nonneg N
  have ht : 0 ≤ T := mul_nonneg (by positivity) ha
  have hc : 0 ≤ C := by unfold C; positivity
  have hw : T ≤ 4/5*C := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left
      (show (↑(2*N-L:ℕ):ℝ) ≤ 2*N by exact_mod_cast Nat.sub_le (2*N) L)
        (Nat.cast_nonneg L)) hb ha (by positivity)
    unfold T C
    linarith only [h,mul_nonneg (show 0 ≤ (L:ℝ)*N by positivity) hn]
  have hs := ray_screen_charge ((Nat.sqrt_le_self F).trans (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) F)) (phase_ray_accuracy hu)
    (div_nonneg hc hp.le) ht (by rw [sq]; exact Nat.sqrt_le F)
  have hz := harmonic_half_scale hf (le_refl F)
  exact screened_rays_scalar (by linarith only [hlf,hz] :
    1000 ≤ (harmonicQ F.sqrt:ℝ)) (gain_pos (F^3))
    (by linarith only [hz,phase_cube_gain hl,hlf]) hc hw hp
    (by exact_mod_cast (show F.sqrt^2 ≤ F by rw [sq]; exact Nat.sqrt_le F)) hs

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
