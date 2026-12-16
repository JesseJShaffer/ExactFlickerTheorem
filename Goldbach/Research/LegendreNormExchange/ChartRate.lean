import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {p : ℕ}

/-- Local two-direction rate. Physical applications only sum labels past 3. -/
def chartRateAt (t p : ℕ) : ℚ := (1+(chartSign t p:ℚ))/(p+1)

def chartRate (t a b : ℕ) : ℚ := ∑ p ∈ gapPrimes a b, chartRateAt t p

theorem chartRateAt_nonneg (t p : ℕ) : 0 ≤ chartRateAt t p := by
  have h : (-1:ℚ) ≤ chartSign t p := by exact_mod_cast (abs_le.mp (chart_sign_small t p)).1
  exact div_nonneg (by linarith) (by positivity)

theorem chart_rate_read (x : ℕ) (hc : p.Coprime 6) :
    chartRateAt (otherRail x) p = if railAccept x p then 2/((p:ℚ)+1) else 0 := by
  rw [chartRateAt,chart_sign_accept x hc]
  split <;> norm_num

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
