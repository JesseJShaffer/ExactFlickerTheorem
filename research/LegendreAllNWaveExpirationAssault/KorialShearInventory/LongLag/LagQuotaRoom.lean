import LagPower
import LagScale
import CrossingRulerThreshold

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N k M : ℕ}

/-- Reserve half the first-hit allowance for the lower digits of log₂(B²). -/
theorem quota_log_room (hk : 53 ≤ k) :
    400000000 * (80000*(2*k+9)+5) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [pow_succ]
    linarith only [ih,hi]

theorem quota_input_room (hl : 2^53 ≤ Nat.log 2 N)
    (hm : 1 ≤ M) (hu : M ≤ lagQuota N 160000000) :
    M * lagScale N ^ 2 ≤ phaseFactor N ^ 3 ∧
    200000000 * (80000 * (Nat.log 2 (M * lagScale N ^ 2) + 7) + 5) ≤ lagScale N := by
  let j := lagDepth N 160000000
  let B := lagScale N
  have hB : 2^53 ≤ B := hl.trans (Nat.le_add_right ..)
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hj : 32000000000000*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hM : M ≤ 2^j := hu
  constructor
  · have hj' : j ≤ Nat.log 2 N / 2840 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2840)).mpr (by linarith only [hj,Nat.zero_le j])
    have ha : M ≤ phaseFactor N := hM.trans (Nat.pow_le_pow_right (by norm_num) hj')
    have hD : B^2 ≤ phaseFactor N :=
      (Nat.pow_le_pow_right hb (by norm_num : 2 ≤ 4)).trans
        ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 304)).trans
          (lag_quartic_room (le_trans (by norm_num) hl)))
    rw [show phaseFactor N ^3 = phaseFactor N * (phaseFactor N * phaseFactor N) by ring]
    exact Nat.mul_le_mul ha (hD.trans (Nat.le_mul_self _))
  have hk : 53 ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by norm_num) hb.ne').mpr hB
  have hE : B^2 < 2^(2*(Nat.log 2 B+1)) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) B) (by norm_num)
  have hh : M*B^2 < 2^(j+2*(Nat.log 2 B+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt hM hE (by positivity)
  have hg := Nat.log_lt_of_lt_pow (by positivity : M*B^2 ≠ 0) hh
  have he := (quota_log_room hk).trans (Nat.pow_log_le_self 2 hb.ne')
  change 200000000 * (80000 * (Nat.log 2 (M * B ^ 2) + 7) + 5) ≤ B
  linarith only [hg,he,hj,show Nat.log 2 N ≤ B from Nat.le_add_right ..]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
