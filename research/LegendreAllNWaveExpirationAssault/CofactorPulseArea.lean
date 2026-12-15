import ChargedColumns
import ExactCarryArea
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
import ExactSpecies.SignedRSC_CarrierBridge
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
open ExactSpecies.SignedRSC_CarrierBridge
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

theorem cofactor_pulse_area {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (a H L : ℕ) :
    (∑ s ∈ range L, ∑ j ∈ markedColumn (a+s) H p, b_pulse_z j d) =
      (phaseArea a H L (d*p):ℤ) := by
  rw [←marked_area (Nat.mul_pos hd hp),Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  let x := a+s
  have h0 : x/p ≤ (x+H)/p := Nat.div_le_div_right (Nat.le_add_right ..)
  have hh : ∀ j ∈ markedColumn x H p, b_pulse_z j d = if d ∣ j then (1:ℤ) else 0 := by
    intro j hj
    have hj' : 1 ≤ j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
    split_ifs with hm
    · exact (b_pulse_z_eq_one_iff_dvd hj' hd).mpr hm
    exact (b_pulse_z_eq_zero_iff_not_dvd hj' hd).mpr hm
  rw [sum_congr rfl hh,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ht := powerStrikeInterval_card_eq_floor_diff h0 hd
  unfold powerStrikeInterval at ht
  rw [markedColumn,ht,markedColumn,Nat.card_Ioc,lifted_quotient_eq _ p d hp hd,
    lifted_quotient_eq _ p d hp hd]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
