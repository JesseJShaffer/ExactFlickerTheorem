import RankRulerSchedule
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem stacked_power_room (b : ℕ) (hb : 256 ≤ b) :
    (10^10*(1136000*b+1)^2)^2 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h0 : 16*(1136000*(i+1)+1) ≤ 17*(1136000*i+1) := by linarith only [hi]
    have h1 := Nat.pow_le_pow_left h0 4
    rw [mul_pow,mul_pow] at h1
    rw [pow_succ 2 i]
    linarith only [ih, h1, Nat.zero_le ((1136000*i+1)^4)]

theorem gap_horizon {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N) :
    10^10*(Nat.log 2 N+2)^2 ≤ (rankRuler N).sqrt := by
  have h := (bank_scale (by linarith only [hl] : 568000 ≤ Nat.log 2 N)).2
  have h0 := stacked_power_room (bankExponent N) (by linarith only [hl,h])
  rw [Nat.le_sqrt,←pow_two]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)) _).trans h0

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
