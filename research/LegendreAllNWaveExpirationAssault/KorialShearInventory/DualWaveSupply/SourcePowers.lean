import WaveScanScale
import WavePowerThreshold
import WaveHeadHarmonic
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
variable {n t x p c : ℕ}
open LegendreCubeLPFGeode

theorem window_head_power (hn : 128 ≤ n) : 2^n ≤ scanY n 2 := by
  have he := wave_prefix_lower (n-64)
  have hh := Nat.sub_add_cancel (show 64 ≤ n by linarith)
  rw [Nat.add_sub_of_le (show 64 ≤ n by linarith)] at he
  have hx : (2^n)^3 < (scanY n 2+1)^3 := by
    refine lt_of_le_of_lt ?_ (he.trans_lt (wave_cube_room (by linarith)))
    rw [← pow_mul,show 64 = (2:ℕ)^6 by norm_num,← pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by norm_num; linarith)
  exact le_of_not_gt fun h => hx.not_ge (Nat.pow_le_pow_left h _)

/-- Reverse the two nested cube cutoffs at the actual end of this block. -/
theorem window_four_nine (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) :
    (t*genPrimorial n).sqrt^4 ≤ 2^12 * scanY n 2^9 := by
  let U := scanTop n 2
  let z := scanCut n 2
  let y := scanY n 2
  have hy : 2 ≤ y := (genPrimeAt_prime _).two_le.trans (wave_next_head hn)
  have hz : 2 ≤ z := hy.trans (wave_head_le_cut n)
  have hu : z^3 ≤ U := (wave_cut_bracket n).1
  have h0 : 0 < U := lt_of_lt_of_le (pow_pos (by linarith : 0 < z) 3) hu
  have hi : U < (z+1)*(y+1)^3 := (yCubeAll_spec _ _).2
  have he : U^2 ≤ 2^12*y^9 := by
    apply Nat.le_of_mul_le_mul_left _ h0
    calc
      U*U^2 = U^3 := (pow_succ' _ _).symm
      _ ≤ ((2*z)*(2*y)^3)^3 := Nat.pow_le_pow_left
        (hi.le.trans (Nat.mul_le_mul (by linarith) (Nat.pow_le_pow_left (by linarith) _))) _
      _ = z^3*(2^12*y^9) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  have hb := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hw : 1 ≤ genPrimorial n := (by norm_num : 1 ≤ 2).trans (genPrimorial_two_le _)
  have hs : t*genPrimorial n ≤ U := Nat.le_sub_one_of_lt
    (Nat.mul_lt_mul_of_pos_right (show t < scanEnd n 2+2 by linarith) hw)
  rw [show 4 = 2*2 from rfl,pow_mul]
  refine le_trans (Nat.pow_le_pow_left ?_ 2) he
  rw [sq]
  exact (Nat.sqrt_le _).trans hs

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
