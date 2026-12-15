import AnalyticReciprocalRise
import ReferenceSubrulers
import ShiftedCrestBudget
import ExactCarryArea
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


def heldVolume (N : ℕ) := (N/3)*(2*N-N/3)

theorem held_volume_cap (N : ℕ) : heldVolume N ≤ N^2 := by
  have h1 := Nat.div_mul_le_self N 3
  have h2 : 2*N-N/3 ≤ 2*N := Nat.sub_le ..
  unfold heldVolume
  nlinarith only [Nat.mul_le_mul_left (N/3) h2, Nat.mul_le_mul_right N h1,Nat.zero_le (N*N)]

theorem held_ordinate {N d B i : ℕ} (hd : 1 ≤ d) (hi : i < B) :
    |(d:ℝ)*rimArea N (d*(i+1)) - (heldVolume N:ℝ)*(1/((i:ℝ)+1))| ≤ (d:ℝ)*(d*B) := by
  let j := d*(i+1)
  have hp : 0 < j := Nat.mul_pos hd (Nat.succ_pos i)
  have ha : 4*|(j:ℝ)*(rimArea N j:ℝ) - heldVolume N| ≤ (j:ℝ)*j := by
    unfold heldVolume rimArea
    rw [Nat.cast_mul,Int.cast_natCast]
    exact_mod_cast phase_area_residual hp (2*N-N/3) (N*N) (N/3)
  have hx : (j:ℝ) ≤ d*B := by exact_mod_cast Nat.mul_le_mul_left d hi
  have hz : (0:ℝ)< (i:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_left _ hz
  rw [←abs_of_pos hz,←abs_mul,abs_of_pos hz,mul_sub,
    mul_left_comm ((i:ℝ)+1) (heldVolume N:ℝ),mul_one_div,div_self hz.ne',mul_one,
    ←mul_assoc,mul_comm ((i:ℝ)+1),←mul_assoc,mul_comm ((i:ℝ)+1)]
  have hj : (d:ℝ)*(i+1)=j := by simp [j]
  rw [hj]
  have ht := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [ha,ht,abs_nonneg ((j:ℝ)*(rimArea N j:ℝ) - heldVolume N)]

theorem reference_rungs {d : ℕ} (hd : 1 ≤ d) (N B : ℕ) :
    |(d:ℝ)*referenceLine N (d*B) d - (heldVolume N:ℝ)*reciprocalSum B| ≤ ((d:ℝ)*B)^2 := by
  rw [reference_full hd,Nat.mul_div_cancel_left B hd,reciprocalSum,Int.cast_sum,mul_sum,mul_sum,
    ←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hh := sum_le_sum (s:=range B)
    fun i hi => held_ordinate (N:=N) hd (mem_range.mp hi)
  refine hh.trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem reference_short_lift {d B : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ B) (N : ℕ) :
    |(referenceLine N (d*B) 1:ℝ) - d*referenceLine N (d*B) d - heldVolume N*Real.log d| ≤
      2*((d:ℝ)*B)^2 + (N:ℝ)^2/B := by
  have h1 := reference_rungs (le_refl 1) N (d*B)
  rw [one_mul,Nat.cast_one,one_mul,one_mul,Nat.cast_mul] at h1
  have h2 := reference_rungs hd N B
  have h3 := mul_le_mul_of_nonneg_left (reciprocal_log_scale hd hb)
    (Nat.cast_nonneg (α:=ℝ) (heldVolume N))
  have hh : (heldVolume N:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast held_volume_cap N
  have he := h3.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (heldVolume N)),←abs_mul,mul_one_div] at he
  rw [abs_le] at h1 h2 he ⊢
  constructor <;> linarith only [h1,h2,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
