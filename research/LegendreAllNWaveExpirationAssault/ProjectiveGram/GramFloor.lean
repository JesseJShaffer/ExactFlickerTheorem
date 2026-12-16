import ProjectiveToll
import ProjectiveChart
import ContactGram
import ChartContacts
import ChartRate
import ChartCharacters
import ExchangePrime
import SparseContacts
import PairReceiver
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N t p : ℕ}

theorem gram_tangent {q h m : ℚ} (hq : 0 < q) (hm : 0 < m) :
    8*h ≤ 16/3*(2/q)*m+3*(q/(2*m))*h^2 := by
  field_simp
  nlinarith only [sq_nonneg (3*q*h-8*m)]

theorem projective_column_charge (hs : 3 ≤ N.sqrt) (t : ℕ)
    (hp : p ∈ gapPrimes N.sqrt N) :
    8*chartContact N t N.sqrt p ≤
      16/3*(chartRateAt t p * chartSupply N t N.sqrt) +
      3*(denseWeight (chartSupply N t N.sqrt) p * lagMark N t p) +
      12*(projectiveWeight (chartSupply N t N.sqrt) p * chartContact N t N.sqrt p) := by
  have hc := contact_nonneg N t p
  have h0 := mul_nonneg (chartRateAt_nonneg t p) (chart_mass_nn N t N.sqrt)
  have hp' := (mem_filter.mp hp).2
  rw [denseWeight,projectiveWeight]
  split
  · rename_i hv
    have hq : (0:ℚ)<p+1 := by positivity
    have hm : 0 < chartSupply N t N.sqrt := by linarith only [hv,hq]
    have hw := div_nonneg hq.le (mul_pos (by norm_num : (0:ℚ)<2) hm).le
    by_cases hr : p%12=1 ∨ p%12=t
    · have hx := gram_tangent (h:=chartContact N t N.sqrt p) hq hm
      rw [chart_pair_gram N t hp'.pos] at hx
      rw [projective_rate hp' (hs.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1) hr]
      linarith only [hx,mul_le_mul_of_nonneg_left (chart_same_cap N t hp'.pos) hw]
    rw [exchange_contact_zero hp hr]
    linarith only [h0,mul_nonneg hw (lag_nonneg N t p)]
  linarith only [hc,h0]

/-- One term for each ordered pair of different physical addresses. -/
theorem projective_bill_bound (hs : 3 ≤ N.sqrt) {r : ℚ}
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ r) :
    8*(conicBill N N.sqrt:ℚ) ≤
      16/3*(r*conicFirst N N.sqrt) + 3*lagPrice N + 12*projectiveToll N := by
  rw [←chart_contact_total,←chart_supply_total,lagPrice,projectiveToll]
  have h := sum_le_sum (s:=chartLabels) fun t _ =>
    sum_le_sum (s:=gapPrimes N.sqrt N) fun _ hp => projective_column_charge hs t hp
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at h
  apply h.trans
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) le_rfl
  rw [mul_sum]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hr t ht) (chart_mass_nn ..)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
