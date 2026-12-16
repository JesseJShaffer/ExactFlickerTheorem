import LagByPeriod
import ContactGram
import GramFloor
import ProjectiveToll
import ChartContacts
import ChartRate
import ChartCharacters
import PairReceiver
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}

def lagInsideBill (N P : ℕ) :=
  ∑ t ∈ chartLabels, ∑ p ∈ lagSources N P, chartContact N t N.sqrt p

theorem lag_inside_chart (hs : 3 ≤ N.sqrt) (t P : ℕ) :
    8*(∑ p ∈ lagSources N P, chartContact N t N.sqrt p) ≤
    16/3*(chartRate t N.sqrt N * chartSupply N t N.sqrt) +
    3*(∑ p ∈ lagSources N P, lagColumn N t p) + 18*(P+1) := by
  have h := sum_le_sum (s:=lagSources N P)
    (fun p hp => projective_column_charge hs t (mem_filter.mp hp).1)
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at h
  have ht : ∑ p ∈ lagSources N P, chartRateAt t p ≤ chartRate t N.sqrt N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => chartRateAt_nonneg ..)
  have hm := mul_le_mul_of_nonneg_right ht (chart_mass_nn N t N.sqrt)
  unfold lagColumn
  have hp := projective_small N t P
  unfold lagSources at *
  linarith only [h,hm,hp]

theorem lag_inside_price (hs : 3 ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4) (P : ℕ) :
    8*lagInsideBill N P ≤ 4*(conicFirst N N.sqrt:ℚ) +
      3*lagSubtotal N P + 54*(P+1) := by
  have hl := sum_le_sum (s:=chartLabels) (fun t _ => lag_inside_chart hs t P)
  have hh := sum_le_sum (s:=chartLabels) fun t ht =>
    mul_le_mul_of_nonneg_right (hr t ht) (chart_mass_nn N t N.sqrt)
  rw [←mul_sum,chart_supply_total] at hh
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    show chartLabels.card=3 by norm_num [chartLabels]] at hl
  push_cast at hl
  rw [lagInsideBill,lagSubtotal]
  linarith only [hl,hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
