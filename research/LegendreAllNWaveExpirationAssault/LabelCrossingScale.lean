import BandTransferScale
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Through height 30+2k, an extra octave of product cut can be paid
for every two octaves of shift scale. -/
theorem crossing_octaves {j k : ℕ} (hj : 30+2*k ≤ j) :
    400*(1720*2^k*(34*(j+1))+1218) ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base =>
    have he : k+1 ≤ 2^k := Nat.lt_two_pow_self
    have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_add,mul_comm 2 k,pow_mul]
    norm_num
    linarith only [Nat.mul_le_mul_left (2^k) he, Nat.mul_le_mul_left (2^k) hp,hp]
  | succ j _ ih =>
    rw [pow_succ]
    linarith only [ih,Nat.zero_le (2^k*j)]

def crossingCut (N : ℕ) := 2^((Nat.log 2 N/34-30)/2)

theorem crossing_cut_controls {N : ℕ} (hl : 1020 ≤ Nat.log 2 N) :
    0 < crossingCut N ∧ (crossingCut N)^2*30 ≤ turnScale N ∧
    400*(1720*crossingCut N*(Nat.log 2 N+1)+1218) ≤ turnScale N := by
  let j := Nat.log 2 N/34
  let k := (j-30)/2
  have hj : 30 ≤ j := (Nat.le_div_iff_mul_le (by norm_num : 0 < 34)).mpr hl
  have hk : 30+2*k ≤ j := by unfold k;linarith [Nat.sub_add_cancel hj,Nat.mul_div_le (j-30) 2]
  have he : Nat.log 2 N+1 ≤ 34*(j+1) := by
    linarith [(Nat.div_lt_iff_lt_mul (by norm_num : 0 < 34)).mp (Nat.lt_succ_self j)]
  refine ⟨pow_pos (by norm_num : 0 < 2) k,?_,?_⟩
  · change (2^k)^2*30 ≤ 2^j
    rw [←pow_mul,mul_comm k 2,mul_comm]
    apply le_trans (Nat.mul_le_mul_right _ (by norm_num : 30 ≤ 2^30))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hk
  exact (Nat.mul_le_mul_left 400 (Nat.add_le_add_right (Nat.mul_le_mul_left
    (1720*2^k) he) 1218)).trans (crossing_octaves hk)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
