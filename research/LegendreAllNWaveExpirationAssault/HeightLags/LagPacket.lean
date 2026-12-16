import LagByPeriod
import LagInterior
import LagOuter
import HeightInterior
import RailCompletion
import PairReceiver
import KorialChart
import KorialBalance
import ChartCharacters
import ChartRate
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}
open CubicRSCTrapezoidGrammar

def lagClipPrice (P L : ℕ) := (108*(L:ℚ)+54)*(P+1)

theorem lag_bill (hs : 3 ≤ b) (hb : b ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4) (P L : ℕ) :
    8*(conicBill N N.sqrt:ℚ) ≤ 4*(conicFirst N N.sqrt:ℚ) + 3*lagExposed N P L +
      lagClipPrice P L + 32*heightTail N b P := by
  rw [lagClipPrice]
  linarith only [lag_inside_price (hs.trans hb) hr P,lag_outer_price hb P,lag_clip N P L]

/-- Pair labels and physical shifts can be priced independently. The
second lower bound reads only the first two address moments. -/
theorem lag_floor (hs : 3 ≤ b) (hb : b ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4) (P L : ℕ) :
    let T := 12*(((shellSet N).filter Nat.Prime).card:ℚ) +
      3*lagExposed N P L + lagClipPrice P L + 32*heightTail N b P
    4*(2*((bundleClear N b).card:ℚ)-1) ≤ T ∧ 4*(2*railFloor N b-1) ≤ T := by
  intro T
  have hn := hs.trans (hb.trans (Nat.sqrt_le_self N))
  have h1 : 2*((bundleClear N b).card:ℚ) ≤ conicFirst N N.sqrt +
      (((shellSet N).filter Nat.Prime).card:ℚ) + 1 := by exact_mod_cast bundle_supply hs hb
  have h2 : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (conicBill N N.sqrt:ℚ) := by exact_mod_cast conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt
  have ht : 4*(2*((bundleClear N b).card:ℚ)-1) ≤ T := by
    unfold T
    linarith only [h1,h2,lag_bill hs hb hr P L]
  exact ⟨ht,by linarith only [ht,rail_completion_floor N b]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
