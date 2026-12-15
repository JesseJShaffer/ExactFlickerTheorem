import AnalyticStrikeSupply
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {N b : ℕ}

/-- Return an integer guarantee to the physical shell, at an explicit bank height. -/
theorem cube_clear_integer (hb : 2000000000000 ≤ Nat.log 2 b) (hn : b^3 ≤ N) (A : ℕ) :
    N ≤ 5000000*(Nat.log 2 b+1)*((Ioc A (A+2*N)).filter (isZRough b)).card := by
  have hb0 : b ≠ 0 := by
    intro he
    rw [he,Nat.log_zero_right] at hb
    norm_num at hb
  have hpos : (0:ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
  have he : (2:ℝ)^(Nat.log 2 b) ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb0
  have hl := Real.log_le_log (by positivity) he
  have hu := Real.log_le_log hpos (show (b:ℝ) ≤ 2^(Nat.log 2 b+1) by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b).le)
  rw [Real.log_pow] at hl
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hu
  have hh : (2000000000000:ℝ) ≤ Nat.log 2 b := by exact_mod_cast hb
  have h2 : 1/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx : 10^12 ≤ Real.log b := by
    linarith only [hh,hl,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 b))]
  have hx' : Real.log b ≤ (Nat.log 2 b:ℝ) + 1 := by
    linarith only [hu, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Nat.log 2 b)),ht]
  exact_mod_cast (cube_clear_floor hx hn A).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 5000000))
      (Nat.cast_nonneg _))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
