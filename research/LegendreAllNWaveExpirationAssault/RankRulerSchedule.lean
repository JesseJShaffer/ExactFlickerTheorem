import CrossingRulerThreshold
import BandSchedule
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


def bankExponent (N : ℕ) := 2^(Nat.log 2 (Nat.log 2 N/568000))

def rankRuler (N : ℕ) := 2^(bankExponent N)

theorem bank_scale {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    568000 * bankExponent N ≤ Nat.log 2 N ∧ Nat.log 2 N + 1 ≤ 1136000 * bankExponent N := by
  let u := Nat.log 2 N/568000
  have hu : 1 ≤ u := (Nat.le_div_iff_mul_le (by norm_num : 0<568000)).mpr (by simpa using hl)
  have hh : bankExponent N ≤ u := Nat.pow_log_le_self 2 (Nat.ne_of_gt hu)
  have ht : u < 2*bankExponent N := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1<2) u
    rw [pow_succ'] at h
    exact h
  refine ⟨(Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_le _ _),?_⟩
  have hh' : Nat.log 2 N < 568000*(u+1) := Nat.lt_mul_div_succ _ (by norm_num)
  linarith only [ht,hh']

theorem bank_power_room {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    1*(rankRuler N)^layerRoom 0 ≤ phaseFactor N := by
  rw [one_mul,rankRuler,phaseFactor,←pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold layerRoom
  linarith only [(bank_scale hl).1]

theorem rank_ruler_horizon {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    N < (rankRuler N)^1136000 := by
  apply (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N).trans_le
  rw [rankRuler,←pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by norm_num) (bank_scale hl).2

theorem rank_ruler_under {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    2 ≤ rankRuler N ∧ rankRuler N ≤ N := by
  have hn : N ≠ 0 := by intro h;rw [h,Nat.log_zero_right] at hl;norm_num at hl
  refine ⟨Nat.le_self_pow (by unfold bankExponent; positivity) _,?_⟩
  exact (Nat.pow_le_pow_right (by norm_num : 0<2)
    (by linarith only [(bank_scale hl).1,Nat.zero_le (bankExponent N)] :
      bankExponent N ≤ Nat.log 2 N)).trans (Nat.pow_log_le_self 2 hn)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
