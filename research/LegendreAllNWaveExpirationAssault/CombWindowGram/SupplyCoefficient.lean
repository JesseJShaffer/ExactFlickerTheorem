import OuterRungRate
import PhaseSupply
import LiftedSupply
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b : ℕ}

/-- Both complementary bands are shorter than the three-halves power of the
next integer at their left endpoint. -/
theorem supply_band_rates (hn : (2^216)^3 ≤ N) (hb : N < (b+1)^3) :
    gapRate b N.sqrt ≤ 7/16 ∧ gapRate (gridRoot N) N ≤ 7/16 := by
  have hg := icbrtNat_spec (N*N+2*N)
  have hh : (2^216)^3 < (gridRoot N+1)^3 :=
    (hn.trans ((Nat.le_mul_of_pos_left N (show 0 < 2 by norm_num)).trans (Nat.le_add_left _ _))).trans_lt hg.2
  constructor
  · apply gap_rate_octave (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (show 3 ≠ 0 by norm_num)).mp (hn.trans_lt hb)))
    rw [sq]
    exact (Nat.sqrt_le N).trans hb.le
  apply gap_rate_octave (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (show 3 ≠ 0 by norm_num)).mp hh))
  exact (show N^2 ≤ N*N+2*N by rw [sq]; exact Nat.le_add_right ..).trans hg.2.le

theorem supply_coefficient (hn : (2^216)^3 ≤ N) (hb : N < (b+1)^3) :
    81/256 ≤ (1-gapRate b N.sqrt)*(1-gapRate (gridRoot N) N) := by
  obtain ⟨h1,h2⟩ := supply_band_rates hn hb
  have h := mul_le_mul (show (9:ℚ)/16 ≤ 1-gapRate b N.sqrt by linarith)
    (show (9:ℚ)/16 ≤ 1-gapRate (gridRoot N) N by linarith) (by norm_num) (by linarith)
  linarith only [h]

theorem simultaneous_supply_lower (hn : (2^216)^3 ≤ N) (hb : N < (b+1)^3) (hs : b ≤ N.sqrt) :
    let L := (81:ℚ)/256*(headRows N b).card + mixedReturn N b
    L ≤ (liftedSupply N b:ℚ) ∧
    L + ∑ x ∈ headRows N b, (shortRefund N x:ℚ) ≤
      ((headRows N N.sqrt).card:ℚ)-bilateralGrid N N.sqrt N := by
  have hu := add_le_add_left (mul_le_mul_of_nonneg_right (supply_coefficient hn hb)
    (Nat.cast_nonneg (headRows N b).card : (0:ℚ) ≤ _)) (mixedReturn N b)
  rw [←lifted_phase_split] at hu
  have h := congrArg (fun i : ℤ => (i:ℚ)) (lifted_supply_exact ((by norm_num : 4 ≤ (2^216)^3).trans hn) hb hs)
  push_cast at h
  exact ⟨hu,by rw [←h]; exact add_le_add_left hu _⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
