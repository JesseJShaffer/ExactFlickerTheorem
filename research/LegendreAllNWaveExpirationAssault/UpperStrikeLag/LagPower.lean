import LagScale
import CrossingRulerThreshold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

def lagDepth (N k : ℕ) := Nat.log 2 N / (200000*k)
def lagQuota (N k : ℕ) := 2^(lagDepth N k)

variable {N k : ℕ}

theorem lag_power_room (hk : 1 ≤ k)
    (hl : 200000*k*(128+k) ≤ Nat.log 2 N) :
    568000 ≤ Nat.log 2 N ∧ 128 + k ≤ lagDepth N k ∧
    lagQuota N k * lagScale N ^ 2 ≤ phaseFactor N ^ 3 ∧
    k*(80000*(Nat.log 2 (lagQuota N k * lagScale N ^ 2)+7)+5) < lagScale N := by
  let j := lagDepth N k
  let a := j/2
  have hp : 0 < 200000*k := Nat.mul_pos (by norm_num) hk
  have hj : 128+k ≤ j := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hl)
  have ha : 64 ≤ a := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have hN : 200000*k*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hhi : Nat.log 2 N < 200000*k*(j+1) := Nat.lt_mul_div_succ _ hp
  have h2 : j < 2*(a+1) := Nat.lt_mul_div_succ _ (by norm_num)
  have h3 : lagScale N ≤ 2^a := by
    have ht := Nat.mul_le_mul (show k ≤ 2*(a+1) by linarith) h2
    refine le_trans ?_ (ruler_square_control ha)
    unfold lagScale
    nlinarith only [ht,hhi,Nat.zero_le a,Nat.zero_le (a^2)]
  have h4 : lagScale N ^ 2 ≤ 2^j := calc
    _ ≤ (2^a)^2 := Nat.pow_le_pow_left h3 2
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self j 2)
  have hd : lagQuota N k * lagScale N ^ 2 ≤ 2^(j+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ h4
  have hx : j+j ≤ Nat.log 2 N / 2840 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    linarith only [hN,Nat.mul_le_mul_right j hk,Nat.zero_le j]
  refine ⟨by nlinarith only [hk,hl,Nat.zero_le (k^2)],hj,hd.trans ?_,?_⟩
  · exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) hx).trans
      (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) _)
  have hlog := Nat.log_mono_right (b:=2) hd
  rw [Nat.log_pow (by norm_num : 1 < 2)] at hlog
  unfold lagScale at hlog ⊢
  linarith only [hN,Nat.mul_le_mul_left k hlog,
    Nat.mul_le_mul_left k (show 128 ≤ j by linarith),hk]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
