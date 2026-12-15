import LagBudget
import KeyOctaves
import WindowBudget
import LabelTicks
import EvenLabelEnergy
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N H : ℕ}

theorem two_cube_widths (N : ℕ) : icbrtNat N * gridRoot N ≤ N := by
  have hp := Nat.mul_le_mul (icbrtNat_spec N).1 (icbrtNat_spec (N*N+2*N)).1
  rw [←mul_pow] at hp
  have hg : (icbrtNat N * gridRoot N)^3 < (N+1)^3 :=
    lt_of_le_of_lt hp (by nlinarith)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp hg)

theorem third_key_mass (hn : 2^192 ≤ N) : keyMass N ≤ 1/3 := by
  have ha : 96 ≤ Nat.log 2 N.sqrt :=
    Nat.le_log_of_pow_le (by norm_num) (Nat.le_sqrt.mpr hn)
  have h1 : (96:ℚ) ≤ Nat.log 2 N.sqrt := by exact_mod_cast ha
  have h2 := short_key_rate (show 2^16 ≤ N by linarith)
  dsimp only at h2
  nlinarith

/-- A uniform coefficient, without any unknown sums of reciprocals. -/
theorem balanced_width_price (hn : 2^192 ≤ N) (hw : 2*H ≤ icbrtNat N) (b : ℕ) :
    2*keyMass N * windowPrice N b H ≤
      (N:ℚ) * tickEnergy N H (contacts N b) := by
  have he := (Nat.mul_le_mul_right _ hw).trans (two_cube_widths N)
  have hh : 2*(H:ℚ)*gridRoot N ≤ N := by exact_mod_cast he
  unfold windowPrice
  rw [←mul_assoc]
  have h0 : 0 ≤ tickEnergy N H (contacts N b) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hk := mul_le_mul_of_nonneg_right (third_key_mass hn)
    (show 0 ≤ (N:ℚ)+H*gridRoot N by positivity)
  linarith only [hk,hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
