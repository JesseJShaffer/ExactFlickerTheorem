import CombShellScale
import FixedScreenColumns
import LiveTickDiagonal
import TickTent
import EvenLabelEnergy
import SignedLagPressure
import BalancedWidth
import LagBudget
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N k H l : ℕ}

theorem fixed_comb_product (hn : 64 ≤ N)
    (hh : H ≤ N.sqrt+1) (hd : (2^k)^2 ≤ H) (hl : 2^l ≤ N.sqrt) :
    ((k:ℤ)+2)^2*((l:ℤ)+2)^2 * fixedMoment N N.sqrt ≤
      ((N:ℤ)+H*gridRoot N)*(4*((k:ℤ)+2)+16)*(4*((l:ℤ)+2)+16)*N := by
  have h4 : 4 ≤ N := by linarith
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr h4
  have h3 : N < (N.sqrt+1)^3 := by
    rw [pow_succ,sq]
    exact (Nat.lt_succ_sqrt N).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hk : 2^k ≤ N.sqrt := by
    by_contra! ht
    have he := Nat.pow_le_pow_left (show N.sqrt+1 ≤ 2^k from ht) 2
    nlinarith
  have ht := comb_local_pressure hn h2 hk hh hd
  have he := live_tick_source_bound (show 16 ≤ N by linarith)
  have ha := (mul_le_mul_of_nonneg_left he (sq_nonneg ((l:ℤ)+2))).trans (octave_shell_card hl)
  rw [fixed_lag_pressure h4,←lag_pressure_exact h3 h2 le_rfl]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ((l:ℤ)+2)),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ ((N:ℤ)+H*gridRoot N)*(4*((k:ℤ)+2)+16) by positivity)]

theorem comb_power_scale (hn : 2^(6*k+12) ≤ N) :
    16*(2^k)^2 ≤ icbrtNat N ∧ 2^(3*k+6) ≤ N.sqrt := by
  constructor
  · apply le_icbrtNat_of_cube_le
    rw [show 16 = (2:ℕ)^4 by norm_num,←pow_mul,←pow_add,←pow_mul]
    rwa [show (4+k*2)*3 = 6*k+12 by ring]
  rw [Nat.le_sqrt,←sq,←pow_mul]
  rwa [show (3*k+6)*2 = 6*k+12 by ring]

theorem channel_ratio {a : ℤ} (ha : 32 ≤ a) :
    17*(4*a+16)*(4*(3*a+2)+16) ≤ 108*(3*a+2)^2 := by
  nlinarith [sq_nonneg (a-32)]

/-- A power-length onset gives two logarithmic savings. -/
theorem fixed_comb_rate (hk : 30 ≤ k) (hn : 2^(6*k+12) ≤ N) :
    4*((k:ℤ)+2)^2*fixedMoment N N.sqrt ≤ 27*(N:ℤ)^2 := by
  let H := (2^k)^2
  obtain ⟨hh,hl⟩ := comb_power_scale hn
  have hh' := (Nat.mul_le_mul_right (gridRoot N) hh).trans (two_cube_widths N)
  have h0 : 64 ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (show 6 ≤ 6*k+12 by linarith)) hn
  have hi := (short_lift_range (show 8 ≤ N by linarith)).2
  have hp := fixed_comb_product (H:=H) h0 (by unfold H; linarith) (k:=k) le_rfl hl
  push_cast at hp
  rw [show 3*(k:ℤ)+6+2 = 3*((k:ℤ)+2)+2 by ring] at hp
  have h4 : (16:ℤ)*H*gridRoot N ≤ N := by exact_mod_cast hh'
  have hb : 16*((N:ℤ)+H*gridRoot N) ≤ 17*N := by linarith
  have hv := channel_ratio (show 32 ≤ (k:ℤ)+2 by exact_mod_cast (show 32 ≤ k+2 by linarith))
  apply le_of_mul_le_mul_left _ (show 0 < (3*((k:ℤ)+2)+2)^2 by positivity)
  linarith only [hp, mul_le_mul_of_nonneg_right hv (sq_nonneg (N:ℤ)),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (4*((k:ℤ)+2)+16)*(4*(3*((k:ℤ)+2)+2)+16)*N
      by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
