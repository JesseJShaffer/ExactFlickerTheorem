import AnalyticQuotaPressure
import AnalyticPressureThreshold
import AnalyticPairBound
import LagPower
import LongInventory
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N M : ℕ}

/-- A missed shell must reach this price even with the first M-1 lags removed. -/
theorem missed_long_pressure (hl : 2^53 ≤ Nat.log 2 N) (hm : ¬ ShellPrime N)
    (hM : 1 ≤ M) (hu : M ≤ lagQuota N 160000000) :
    let b := icbrtNat N
    let A := (headRows N b).card
    (39*A + 40*lowerCredit N b)^2 ≤ 480*(3*longUpper N b M + 5*shortInventory N b M) := by
  obtain ⟨h2,hs,_,_⟩ := large_pair_inputs hl
  exact (missed_quota_pressure hl hm hM hu).trans
    (Nat.mul_le_mul_left _ (quota_cost_reduction (icbrtNat_spec N).2 h2 (hs.trans (outer_cut_ge N)) hM))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
