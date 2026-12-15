import AnalyticPhaseRays
import AnalyticPhaseBill
import AnalyticTowerGain
import AnalyticLongColumn
import AnalyticBankBudget
import AnalyticEarlyReserve
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticTerminalPower
import AnalyticTerminalBill
import AnalyticClipTransfer
import ReciprocalPhaseDepth
import CrossingRulerThreshold
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

noncomputable section
variable {N y z b : ℕ}

theorem phase_head_size (hl : 4000000000 ≤ Nat.log 2 N) :
    32 ≤ phaseHead N ∧ 2000 ≤ Real.log (phaseHead N) ∧
      100*Real.log (phaseHead N) ≤ Real.log N := by
  obtain ⟨hf,hh⟩ := phase_bank_size hl
  have hm := Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) (phaseFactor N)
  refine ⟨hf.trans hm,hh.trans (Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hf)
    (by exact_mod_cast hm)),?_⟩
  rw [phaseHead,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  linarith only [hh,(short_log_room (le_trans (by norm_num) hl)).1]

theorem phase_screen_reserve (hl : 4000000000 ≤ Nat.log 2 N) (hy : phaseHead N ≤ y)
    (hz : y ≤ z) (hn : y ≤ N) (hN : N ≤ (y+1)^2) :
    let r := phaseHead N
    2*(N:ℝ)*(139/1000) + headGain r * screenSum N r (mixCredit y z) ≤
      headGain r * screenSum N r (bandValue y z) := by
  obtain ⟨hr,ht,h2⟩ := phase_head_size hl
  have hp : 0 < phaseHead N := Nat.zero_lt_of_lt hr
  have h1 : 0 < N := hp.trans_le (hy.trans hn)
  have hh := ht.trans (Real.log_le_log (by positivity)
    (show (phaseHead N:ℝ) ≤ y by exact_mod_cast hy))
  have hc := phase_all_columns hl hy
  have hw := mul_le_mul_of_nonneg_left (square_reciprocal_price
    (show 2 ≤ y by linarith) hh hn hN) (show 0 ≤ 2*(N:ℝ) by positivity)
  have h3 := congrArg (headGain (phaseHead N) * ·) (screened_supply N (phaseHead N) hz)
  change 2*(N:ℝ)*(139/1000) + headGain (phaseHead N) * _ ≤ headGain (phaseHead N) * _
  change headGain (phaseHead N) * (∑ p ∈ priceBand y N, (screenedChannel N (phaseHead N) p:ℝ)) ≤ _ at hc
  linarith only [hc,hw,h3,screened_width hr (by linarith only [ht]) h1 h2]

theorem tower_terminal (hb : 32 ≤ b) (hl : 2000 ≤ Real.log b)
    (hy : b ≤ y) (he : y^49 ≤ (b+1)^50) (hn : y*y ≤ N) :
    headGain b * terminalBill N b y (fun _ => y.sqrt) ≤ 2*(N:ℝ)*(102/1000) := by
  have hb' : 2 ≤ b := by linarith
  have hy' : 0 < y := by linarith
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hw : y ≤ N := le_trans (Nat.le_mul_of_pos_right y hy' : y ≤ y*y) hn
  have h1 := harmonic_half_scale hb hy
  have h2 : 1000 ≤ (harmonicQ y.sqrt:ℝ) := by linarith only [hl,h1]
  have hh := terminal_scalar (G := (40/17)*headGain b)
    (W := (y:ℝ)) (V := (N:ℝ)) (Z := (harmonicQ y.sqrt:ℝ))
    (R := (y.sqrt:ℝ)^2) (B := terminalBill N b y (fun _ => y.sqrt))
    (by have := gain_pos b; positivity) (by linarith only [tower_gain hb hl])
    (by linarith only [hl]) h1 h2 (terminal_ratio hb hl hy he)
    (by positivity) (by exact_mod_cast hw) (by positivity)
    (by exact_mod_cast (show y*y.sqrt^2 ≤ N by
      rw [sq]; exact (Nat.mul_le_mul_left y (Nat.sqrt_le y)).trans hn))
    (terminal_bill_bound hb' hy N y.sqrt) (by positivity)
  linarith only [hh]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
