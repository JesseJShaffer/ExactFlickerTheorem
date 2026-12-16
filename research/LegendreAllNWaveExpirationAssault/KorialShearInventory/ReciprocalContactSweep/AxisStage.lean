import WaveHeadHarmonic
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t k W L U P V A : ℕ}

def axisHeight (n : ℕ) := 2^(n+4)
def axisStart (n : ℕ) := genPrimorial n/(axisHeight n)^2
def axisDepth (n k : ℕ) := 4^(k*(n+4))
def axisRoom (n k : ℕ) : Prop :=
  axisHeight n ^ 102 * axisDepth n k ^ 18 ≤ genPrimorial n

theorem axis_height_bound (n : ℕ) : n+4 < axisHeight n := Nat.lt_two_pow_self

theorem axis_room_small (h : axisRoom n k) : axisHeight n ^ 2 ≤ genPrimorial n := by
  have ha := axis_height_bound n
  exact le_trans (Nat.pow_le_pow_right (by linarith : 0 < axisHeight n)
    (by norm_num : 2 ≤ 102)) ((Nat.le_mul_of_pos_right _
      (by unfold axisDepth; positivity : 0 < axisDepth n k ^ 18)).trans h)

theorem anchor_deep (n : ℕ) :
    16*2^(n+1) ≤ axisHeight n ^ 2 := by
  rw [axisHeight,show (16:ℕ) = 2^4 by norm_num,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right Nat.two_pos (by linarith)

theorem axis_stage_end (ht : t ∈ freshGaps n 2) :
    (t+2)*genPrimorial n-1 ≤ (axisHeight n*genPrimorial n)^2 := by
  let q := genPrimeAt (n+1)
  let W := genPrimorial n
  have hw : 2 ≤ W := genPrimorial_two_le n
  have hq : 2 ≤ q := (genPrimeAt_prime _).two_le
  have hu : 4*q ≤ axisHeight n := by
    refine le_trans (Nat.mul_le_mul_left 4 (wave_rail_ceiling (n+1)).1) ?_
    rw [axisHeight,show n+4 = 2+(n+1+1) by linarith,pow_add 2 2 (n+1+1)]
    exact le_rfl
  have ht' : t ≤ (9*q^2*W+3)/4 := (mem_Icc.mp (mem_filter.mp ht).1).2
  have a : 4*t ≤ 9*q^2*W+3 := (Nat.mul_le_mul_left _ ht').trans (Nat.mul_div_le _ _)
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) hw
  have he : t+2 ≤ (4*q)^2*W := by linarith only [a,hy]
  rw [mul_pow]
  exact (Nat.sub_le _ _).trans (le_trans (Nat.mul_le_mul_right W he)
    (by rw [mul_assoc,← sq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 2)))

theorem stage_square_window (ht : t ∈ freshGaps n 2) :
    let W := genPrimorial n
    (t*W).sqrt^2 ≤ t*W-1 ∧ (t*W-1) + 2*W = (t+2)*W-1 := by
  intro W
  have hs := (mem_filter.mp ht).2.2.1
  have hw : 0 < W := Nat.two_pos.trans_le (genPrimorial_two_le n)
  have ha : 1 ≤ t*W := Nat.mul_pos (mem_Icc.mp (mem_filter.mp ht).1).1 hw
  refine ⟨Nat.le_sub_one_of_lt (by rw [sq]; exact hs),?_⟩
  rw [add_mul,Nat.eq_sub_of_add_eq (show t*W-1 + 2*W + 1 = t*W+2*W by
    rw [add_right_comm,Nat.sub_add_cancel ha])]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
