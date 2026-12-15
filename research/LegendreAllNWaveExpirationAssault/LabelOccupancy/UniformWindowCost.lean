import LabelTicks
import PrefixWindowCost
import OccupiedArea
import WindowMoment
import EvenLabelEnergy
import LiftedColumns
import BalancedWidth
import LagBudget
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b H n : ℕ}

/-- No individual prime density hypothesis enters the inequality. -/
theorem prefix_window_cost (hn : 64 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1) (n : ℕ) :
    (H:ℚ)^2*earlyMoment N b + ((N:ℚ)+H*gridRoot N)*slotSaving N b H n ≤
      keyMass N * ((N:ℚ)+H*gridRoot N)^2 * ((genPrimorial n).totient:ℚ)^2 := by
  let r := (N:ℚ)+H*gridRoot N
  let V := ((genPrimorial n).totient:ℚ)
  have he : (H:ℚ)^2*earlyMoment N b ≤ r*tickEnergy N H (contacts N b) := by
    unfold r
    exact_mod_cast short_window_bound hn h2 hh
  have hh' : (tickEnergy N H (contacts N b):ℚ) + slotSaving N b H n =
      ((occupiedTicks H (contacts N b)).card:ℚ)*V^2 := by
    unfold V
    exact_mod_cast slot_exact N b H n
  apply (add_le_add_left he (r*slotSaving N b H n)).trans
  rw [←mul_add,hh']
  have h0 : 0 ≤ r := by unfold r; positivity
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tick_area hb h2 hs H) (sq_nonneg V)) h0).trans
  unfold V r
  exact le_of_eq (by ring)

theorem stage_window_cost (hn : 64 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1)
    (hp : genPrimeAt n ≤ b) (hw : 2*H ≤ genPrimorial n) :
    (H:ℚ)^2*earlyMoment N b ≤
      keyMass N * ((N:ℚ)+H*gridRoot N)^2 * ((genPrimorial n).totient:ℚ)^2 := by
  have h0 := window_saving hn hb h2 hs hh hp hw
  have h : (0:ℚ) ≤ slotSaving N b H n := by exact_mod_cast h0
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) h)).trans
    (prefix_window_cost hn hb h2 hs hh n)

/-- Any generated prefix fitting the common width controls the full energy. -/
theorem generated_window_cost (hn : 2^192 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hw : genPrimorial n ≤ icbrtNat N) :
    (genPrimorial n:ℤ)^2*earlyMoment N b ≤ 3*(N:ℤ)^2*((genPrimorial n).totient:ℤ)^2 := by
  have h0 : 64 ≤ N := by linarith
  have h1 : icbrtNat N ≤ b := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_left (show 3 ≠ 0 by norm_num)).mp ((icbrtNat_spec N).1.trans_lt hb))
  have hp := (genPrimeAt_and_genPrimorial_spec n).2.2.1.trans (hw.trans h1)
  have hd := ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 2 Nat.prime_two).mpr
    (genPrimeAt_prime n).two_le
  obtain ⟨H,hH⟩ := hd
  have hh : H ≤ N.sqrt+1 := by linarith
  have hu := stage_window_cost h0 hb h2 hs hh hp hH.ge
  have ha : (2:ℚ)*H*gridRoot N ≤ N := by
    exact_mod_cast (show 2*H*gridRoot N ≤ N by
      rw [←hH]
      exact (Nat.mul_le_mul_right _ hw).trans (two_cube_widths N))
  have hc := pow_le_pow_left₀ (show (0:ℚ) ≤ N+H*gridRoot N by positivity)
    (show (N:ℚ)+H*gridRoot N ≤ 3*N/2 by linarith) 2
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul (third_key_mass hn) hc (sq_nonneg _) (by norm_num)) (sq_nonneg ((genPrimorial n).totient:ℚ))
  have hq : (genPrimorial n:ℚ)^2 * earlyMoment N b ≤ 3*(N:ℚ)^2*((genPrimorial n).totient:ℚ)^2 := by
    have hwq : (genPrimorial n:ℚ) = 2*H := by exact_mod_cast hH
    rw [hwq]
    linarith only [hu.trans hi]
  exact_mod_cast hq

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
