import TensorMean
import PairRates
import SupplyCoefficient
import BalancedWidth
import OuterRungRate
import PhaseSupply
import LagBudget
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

/-- Charge only after aggregation along each label direction. -/
def tensorCharge (N b : ℕ) : ℚ :=
  let A := headRows N b
  let z := gridRoot N
  |(1-gapRate z N)*phaseReturn A b z (fun _ => 1)| +
    |(1-gapRate b z)*phaseReturn A z N (fun _ => 1)| + |tensorMean A b z N|

theorem two_band_allowance (hn : (2^216)^3 ≤ N) :
    33/256 ≤ (1-gapRate (icbrtNat N) (gridRoot N))*(1-gapRate (gridRoot N) N) := by
  obtain ⟨_,hs⟩ := short_lift_range ((by norm_num : 8 ≤ ((2:ℕ)^216)^3).trans hn)
  obtain ⟨lo,hi⟩ := supply_band_rates hn (icbrtNat_spec N).2
  have hj := (gap_rate_key N).trans (third_key_mass ((by norm_num : 2^192 ≤ (2^216)^3).trans hn))
  rw [gap_rate_split hs (show N.sqrt ≤ gridRoot N from outer_cut_ge N)]
  have h := mul_le_mul
    (show (11:ℚ)/48 ≤ 1-(gapRate (icbrtNat N) N.sqrt + gapRate N.sqrt (gridRoot N)) by
      linarith only [lo,hj])
    (show (9:ℚ)/16 ≤ 1-gapRate (gridRoot N) N by linarith only [hi])
    (by norm_num) (by linarith only [lo,hj])
  linarith only [h]

theorem full_tensor_allowance (hn : (2^216)^3 ≤ N) :
    let b := icbrtNat N
    let A := headRows N b
    (33:ℚ)/256*A.card + (∑ x ∈ A, (missedLowerRepeats (gridRoot N) x:ℚ)) ≤
      ((A.filter Nat.Prime).card:ℚ) + tensorCharge N b := by
  let b := icbrtNat N
  let A := headRows N b
  let z := gridRoot N
  have h2 := (short_lift_range ((by norm_num : 8 ≤ (2^216)^3).trans hn)).1
  have hs := mul_le_mul_of_nonneg_right (two_band_allowance hn) (Nat.cast_nonneg A.card)
  have hl := neg_le_abs ((1-gapRate z N)*phaseReturn A b z (fun _ => 1))
  have hu := neg_le_abs ((1-gapRate b z)*phaseReturn A z N (fun _ => 1))
  have hm := neg_le_abs (tensorMean A b z N)
  dsimp only
  rw [tensor_mean_account h2 (icbrtNat_spec N).2]
  dsimp only [tensorCharge,A,b,z] at *
  linarith only [hs,hl,hu,hm]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
