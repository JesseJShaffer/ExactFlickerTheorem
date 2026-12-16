import AnalyticStripPressure
import AnalyticPressureThreshold
import AnalyticPairBound
import StripScale
import StripInventory
import StripLag
import LagPower
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N M : ℕ}


/-- The two remaining sums use only central lags and ordinary mixed quotients. -/
theorem missed_strip_inventory (hl : 2^53 ≤ Nat.log 2 N) (hm : ¬ ShellPrime N) :
    let b := icbrtNat N
    let A := (headRows N b).card
    let M := lagQuota N 320000000
    (49*A + 50*lowerCredit N b)^2 ≤ 750*(3*stripLags N b M + 5*stripInventory N b M) := by
  obtain ⟨h2,_,_,_⟩ := large_pair_inputs hl
  obtain ⟨hM,_,_,_,hs,_⟩ := strip_scales hl
  exact (missed_strip_pressure hl hm).trans (Nat.mul_le_mul_left _
    (strip_cost_reduction (icbrtNat_spec N).2 h2 hs hM))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
