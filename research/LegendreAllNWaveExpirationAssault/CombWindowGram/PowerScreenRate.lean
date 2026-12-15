import CombPressureRate
import CombEarlyRate
import BalancedWidth
import LiftedColumns
import LagBudget
import CrossingGram
import FixedScreenColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b k : ℕ}

theorem power_clock_index (hn : 2^192 ≤ N) :
    ∃ k : ℕ, 30 ≤ k ∧ 2^(6*k+12) ≤ N ∧ k+2 = Nat.log 2 N / 6 := by
  have hh : 192 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hn
  let a := Nat.log 2 N / 6
  have ha : 32 ≤ a := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mpr hh
  have hb := Nat.sub_add_cancel (show 2 ≤ a by linarith)
  refine ⟨a-2,by linarith,?_,hb⟩
  have hc : a*6 ≤ Nat.log 2 N := Nat.div_mul_le_self ..
  exact (Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (show 6*(a-2)+12 ≤ Nat.log 2 N by linarith)).trans
    (Nat.pow_log_le_self 2 (by linarith))

theorem early_power_bound (hn : 2^192 ≤ N) (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hs : b ≤ N.sqrt) (hk : 30 ≤ k) (he : 2^(6*k+12) ≤ N) :
    (32*((k:ℚ)+2))^2 * (keyMass N * (earlyMoment N b:ℚ)) ≤ (51*(N:ℚ))^2 := by
  let H := (2^k)^2
  have hl : icbrtNat N ≤ b := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_left (show 3 ≠ 0 by norm_num)).mp ((icbrtNat_spec N).1.trans_lt hb))
  have hh : 16*H ≤ icbrtNat N := (comb_power_scale he).1
  have hkb : 2^k ≤ b := le_trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) (2^k))
    (show H ≤ b by linarith)
  have ht := early_comb_cost (show 64 ≤ N by linarith) hb h2 hs (H:=H)
    (by linarith) hkb (le_refl _)
  have hp := (weight_le_keys (show 4 ≤ N by linarith)).1.trans
    (weight_le_keys (show 4 ≤ N by linarith)).2
  have ht' := mul_le_mul_of_nonneg_left ht hp
  have hw : (16:ℚ)*H*gridRoot N ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right _ hh).trans (two_cube_widths N)
  have ha : (30:ℚ) ≤ k := by exact_mod_cast hk
  have hg := mul_le_mul (third_key_mass hn)
    (show (N:ℚ)+H*gridRoot N ≤ 17*N/16 by linarith) (by positivity) (by norm_num)
  have hl' := mul_le_mul hg (show 4*((k:ℚ)+2)+16 ≤ 9*((k:ℚ)+2)/2 by linarith)
    (by positivity) (by positivity)
  have hu := pow_le_pow_left₀ (by positivity) hl' 2
  apply le_of_mul_le_mul_left _ (show 0 < ((k:ℚ)+2)^2 by positivity)
  linarith only [ht',hu]

/-- Uniform on both screens with one shared base-two clock. -/
theorem logarithmic_screen_bounds (hn : 2^192 ≤ N) :
    let a := (↑(Nat.log 2 N / 6) : ℚ)
    (2*a)^2 * (crossingWeight N N.sqrt * (fixedMoment N N.sqrt:ℚ)) ≤ (3*(N:ℚ))^2 ∧
    ∀ b, N < (b+1)^3 → 2 ≤ b → b ≤ N.sqrt →
      (32*a)^2 * (keyMass N * (earlyMoment N b:ℚ)) ≤ (51*(N:ℚ))^2 := by
  obtain ⟨k,hk,he,ha⟩ := power_clock_index hn
  dsimp only
  rw [←ha,Nat.cast_add,Nat.cast_ofNat]
  refine ⟨?_,fun _ hb h2 hs => early_power_bound hn hb h2 hs hk he⟩
  have h : 4*((k:ℚ)+2)^2*fixedMoment N N.sqrt ≤ 27*(N:ℚ)^2 := by
    exact_mod_cast fixed_comb_rate hk he
  have hp := weight_le_keys (show 4 ≤ N by linarith)
  have hu := mul_le_mul_of_nonneg_left h hp.1
  have hv := mul_le_mul_of_nonneg_right (hp.2.trans (third_key_mass hn)) (sq_nonneg (N:ℚ))
  linarith only [hu,hv]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
