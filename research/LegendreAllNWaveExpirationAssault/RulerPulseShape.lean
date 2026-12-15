import EarlierProjection
import AddressTent
import CofactorPrefix
import RulerTransfer
import PrefixUnitCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

def wholeMark (j : ℕ) : ℤ :=
  b_pulse_z j 1 - b_pulse_z j 2 - b_pulse_z j 3 - b_pulse_z j 5 + b_pulse_z j 30

theorem earlier_whole_mark {j : ℕ} (hj : 2 ≤ j) : earlierMark j = wholeMark j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by linarith only [hj] : j ≠ 0)
  have hh : wholeMark (i+1) = markStep i := by
    simp only [wholeMark,b_pulse_z,markStep,crest30,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_right,Int.natCast_ediv,Int.ediv_one]
    ring
  rw [hh,earlierMark,Nat.succ_sub_one,levelMark]
  split_ifs with hi
  · rfl
  have hi0 : 1 ≤ i := by linarith only [hj]
  interval_cases i <;> norm_num [markStep,crest30]

theorem whole_head_zero (W : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    unitJump W j - ((W:ℤ)-W.totient)*wholeMark j =
      if j = 1 then 0 else earlierCorrection W j := by
  rcases hj.eq_or_lt with he|he
  · subst j
    norm_num [unitJump_one,wholeMark,b_pulse_z]
  rw [ite_eq_right he.ne',earlierCorrection,earlier_whole_mark he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
