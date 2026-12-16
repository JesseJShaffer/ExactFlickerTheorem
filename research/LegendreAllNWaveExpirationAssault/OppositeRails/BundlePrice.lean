import KorialChart
import KorialBalance
import PairReceiver
import ChartCharacters
import ChartRate
import ChartContacts
import ProjectiveToll
import SparsePrice
import SparseContacts
import SignedPressure
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
variable {N b : ℕ} {r : ℚ}

/-- Center the actual fixed-parent population. This step has no
independent small-prime drift term. -/
theorem shell_chart_price (hn : 2 ≤ N)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ r) :
    (1-r)*conicFirst N N.sqrt ≤ (((shellSet N).filter Nat.Prime).card:ℚ) +
      ∑ t ∈ chartLabels, chartExcess N t := by
  rw [chart_pressure_exact]
  have h := sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hr t ht)
    (chart_mass_nn N t N.sqrt)
  rw [←mul_sum,chart_supply_total] at h
  have hc : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (conicBill N N.sqrt:ℚ) := by exact_mod_cast conic_mixed_floor hn N.sqrt
  linarith only [hc,h]

theorem bundle_signed_price (hb : 3 ≤ b) (hs : b ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ r) (hr1 : r ≤ 1) :
    (1-r)*(2*((bundleClear N b).card:ℚ)-1) ≤
      (2-r)*(((shellSet N).filter Nat.Prime).card:ℚ) + ∑ t ∈ chartLabels, chartExcess N t := by
  have hn := hs.trans (Nat.sqrt_le_self N)
  have ha : 2*((bundleClear N b).card:ℚ) ≤ conicFirst N N.sqrt +
      (((shellSet N).filter Nat.Prime).card:ℚ) + 1 := by exact_mod_cast bundle_supply hb hs
  linarith only [shell_chart_price (by linarith : 2 ≤ N) hr,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr1)]

theorem bundle_dense_price (hb : 3 ≤ b) (hs : b ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4) :
    2*((bundleClear N b).card:ℚ)-1 ≤
      5*(((shellSet N).filter Nat.Prime).card:ℚ) +
        4*(∑ t ∈ chartLabels, denseExcess N t) + 4*sparseContacts N := by
  have h := sparse_one_sided N
  rw [signedPressure,densePressure,sum_add_distrib,sum_add_distrib] at h
  linarith only [h,bundle_signed_price hb hs hr (by norm_num)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
