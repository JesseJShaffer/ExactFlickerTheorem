import CombPressureRate
import CombShellScale
import PowerScreenRate
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-- The coarsened weighted ceiling (3N / 2a)^2 is too large even if
every single address of the square screen contributed to the opening. -/
theorem uniform_price_exceeds_screen {N : ℕ} (hn : 2^192 ≤ N) :
    2*(Nat.log 2 N / 6)*(headRows N N.sqrt).card < 3*N := by
  obtain ⟨k,hk,he,ha⟩ := power_clock_index hn
  have hs := octave_shell_card (comb_power_scale he).2
  have h0 : (0:ℤ) < N := Int.natCast_pos.mpr (by linarith)
  have hk' : (30:ℤ) ≤ k := by exact_mod_cast hk
  have h : 2*((k:ℤ)+2)*(4*(3*k+6+2)+16) < 3*(3*(k:ℤ)+6+2)^2 := by
    nlinarith [sq_nonneg ((k:ℤ)-30)]
  rw [←ha]
  push_cast at hs
  suffices hr : 2*((k:ℤ)+2)*(headRows N N.sqrt).card < 3*N by exact_mod_cast hr
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (3*(k:ℤ)+6+2))
  linarith only [mul_lt_mul_of_pos_right h h0,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℤ)+2 by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
