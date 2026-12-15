import AnalyticLayerDensity
import AnalyticBankBudget
import AnalyticShortWindow
import AnalyticInternalCost
import AnalyticPivotRates
import AnalyticWeightedGate
import AnalyticSignedHead
import ReciprocalBankScale
import RankRulerSchedule
import CrossingRulerThreshold
import LayeredBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

noncomputable section

variable {N : ℕ}

/-- The same shift length and phase scale control every column at once. -/
theorem shifted_bank_price (hl : 4000000000 ≤ Nat.log 2 N) :
    let L := innerShiftLength N
    let A := shortStart N
    let r := rankRuler N
    headGain r * internalRead N A L (waveGate r 1) ≤
      L * (N:ℝ) * Real.log N / 100 := by
  let L := innerShiftLength N
  let A := shortStart N
  let r := rankRuler N
  let F := phaseFactor N
  let H := 2*N-L
  let T : ℝ := L * (H:ℝ) * internalPrice N A
  let B : ℝ := L * (N:ℝ) * Real.log N / 200
  have hl' : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) hl')
  obtain ⟨h1,h2,_,h3⟩ := shifted_strip_room hl'
  obtain ⟨ha,hb⟩ := internal_price_bound hl'
  have hT : 0 ≤ T := mul_nonneg (by positivity) ha
  have hN := Real.log_natCast_nonneg N
  have htb : T ≤ B := by
    have hh : (H:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast Nat.sub_le (2*N) L
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg L)) hb ha
      (by positivity)
    unfold B T A
    linarith only [h,mul_nonneg (show 0 ≤ (L:ℝ)*N by positivity) hN]
  have hc : H+L ≤ 2*N :=
    (Nat.sub_add_cancel (show L ≤ 2*N by linarith only [h2,Nat.zero_le N])).le
  have hv := weighted_gate (N := N) hl' hT htb (internal_dominates N A L) (by
    intro d hd hd'
    dsimp only [T,H]
    rw [internal_pulse_sum N A L hd]
    have hp : 0 < (F:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hf)
    apply le_of_mul_le_mul_left _ hp
    rw [←mul_assoc,←sq]
    refine (internal_source_error hf he hs hd hd' hc).trans ?_
    have hw : 15200*((Nat.log 2 N:ℝ)+2)*N ≤ (F:ℝ)*L := by exact_mod_cast h3
    unfold B sourceRate
    linarith only [mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (N:ℝ)*Real.log N from mul_nonneg (by positivity) hN)])
  let w := internalRead N A L (waveGate r 1)
  have hw := (rank_bank_cost hl).2.2
  have hv' : headGain r * |w - unitShare r * T| ≤ B :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans hw
      (show 5*(bankExponent N:ℝ) ≤ bankExponent N*1024 by
        linarith only [Nat.cast_nonneg (α := ℝ) (bankExponent N)])) (abs_nonneg _)) hv
  have hr := (mul_le_mul_of_nonneg_left (le_abs_self _) (gain_pos r).le).trans hv'
  rw [mul_sub,←mul_assoc,gain_unit_product,one_mul] at hr
  change headGain r * w ≤ L * (N:ℝ) * Real.log N / 100
  unfold B at htb hr
  linarith only [htb,hr]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
