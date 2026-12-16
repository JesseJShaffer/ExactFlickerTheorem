import ProjectiveChart
import ProjectiveToll
import ContactGram
import ChartContacts
import ChartRate
import ChartCharacters
import ExchangePrime
import SparseContacts
import PairReceiver
import AffineSlope
import NormPivot
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N t p : ℕ} {a b : ℤ}

def directedColumn (N t p : ℕ) : ℚ :=
  denseWeight (chartSupply N t N.sqrt) p * (max 0 (chartContact N t N.sqrt p -
    chartRateAt t p * chartSupply N t N.sqrt))^2

def directedEnergy (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, ∑ p ∈ gapPrimes N.sqrt N, directedColumn N t p

theorem comb_energy (N : ℕ) (hp : p.Prime) (hg : 3<p)
    (ht : p%12=1 ∨ p%12=t) (h : normPivot p (railShift t) a b) :
    directedColumn N t p = denseWeight (chartSupply N t N.sqrt) p *
      (max 0 (chartComb N t N.sqrt p a b / (p+1)))^2 := by
  rw [directedColumn,comb_contact_exact N N.sqrt hp hg ht h]

theorem positive_tangent {h m : ℚ} (hm : 0<m) :
    h ≤ 7/6*m+3/2*(1/m*(max 0 (h-m))^2) := by
  rcases le_total h m with he|he
  · rw [max_eq_left (sub_nonpos.mpr he)]
    linarith
  rw [max_eq_right (sub_nonneg.mpr he)]
  field_simp
  nlinarith only [sq_nonneg (3*h-4*m)]

theorem directed_column_bound (hs : 3 ≤ N.sqrt) (t : ℕ)
    (hp : p ∈ gapPrimes N.sqrt N) :
    chartContact N t N.sqrt p ≤ 7/6*(chartRateAt t p * chartSupply N t N.sqrt)
      + 3/2*directedColumn N t p +
      (if 2*chartSupply N t N.sqrt < p+1 then chartContact N t N.sqrt p else 0) := by
  have h0 := mul_nonneg (chartRateAt_nonneg t p) (chart_mass_nn N t N.sqrt)
  rw [directedColumn,denseWeight]
  split
  · rename_i hv
    rw [ite_eq_right (not_lt_of_ge hv),add_zero]
    have hq : (0:ℚ)<p+1 := by positivity
    have hm : 0 < chartSupply N t N.sqrt := by linarith only [hv,hq]
    by_cases hr : p%12=1 ∨ p%12=t
    · rw [projective_rate (mem_filter.mp hp).2
        (hs.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1) hr,
        show ((p:ℚ)+1)/(2*chartSupply N t N.sqrt) =
          1/(2/(p+1)*chartSupply N t N.sqrt) by field_simp]
      exact positive_tangent (by positivity)
    rw [exchange_contact_zero hp hr,max_eq_left (by linarith only [h0])]
    linarith only [h0]
  rw [ite_eq_left (lt_of_not_ge ‹_›)]
  linarith only [h0]

theorem directed_bill (hs : 3 ≤ N.sqrt) {r : ℚ}
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ r) :
    (conicBill N N.sqrt:ℚ) ≤ 7/6*(r*conicFirst N N.sqrt) +
      3/2*directedEnergy N + sparseContacts N := by
  rw [←chart_contact_total,←chart_supply_total,directedEnergy,sparseContacts]
  simp only [sparseSources,sum_filter]
  have h := sum_le_sum (s:=chartLabels) fun t _ =>
    sum_le_sum (s:=gapPrimes N.sqrt N) fun _ hp => directed_column_bound hs t hp
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at h
  apply h.trans
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) le_rfl
  rw [mul_sum]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hr t ht) (chart_mass_nn ..)

def denseToll (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, ∑ p ∈ gapPrimes N.sqrt N,
    denseWeight (chartSupply N t N.sqrt) p * chartContact N t N.sqrt p

theorem toll_split (N : ℕ) : projectiveToll N = denseToll N + sparseContacts N := by
  rw [projectiveToll,denseToll,sparseContacts,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [sparseSources,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [projectiveWeight,denseWeight]
  split
  · rw [ite_eq_right (not_lt_of_ge ‹_›),add_zero]
  rw [ite_eq_left (lt_of_not_ge ‹_›),zero_mul,one_mul,zero_add]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
