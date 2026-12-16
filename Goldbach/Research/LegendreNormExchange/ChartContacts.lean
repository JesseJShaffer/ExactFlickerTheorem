import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.PairSources
import Goldbach.Research.LegendreConicPairs.PairTiles
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreNormExchange.ChartRate
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.PrimePulseGeneratorSource

def chartRows (N t s : ℕ) := (conicScreen N s).filter fun x => otherRail x=t

def chartSupply (N t s : ℕ) : ℚ :=
  ∑ x ∈ chartRows N t s, ((fullCells N x).card:ℚ)

def chartContact (N t s p : ℕ) : ℚ :=
  ∑ x ∈ chartRows N t s, ((fullCells N x).card:ℚ)*bPulse p 0 x

def chartExcess (N t : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes N.sqrt N,
    (chartContact N t N.sqrt p - chartRateAt t p * chartSupply N t N.sqrt)

theorem chart_disjoint_sum (N s : ℕ) (f : ℕ → ℚ) :
    ∑ t ∈ chartLabels, ∑ x ∈ chartRows N t s, f x = ∑ x ∈ conicScreen N s, f x := by
  simp only [chartRows,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ hx => by
    simp [chart_label (mem_filter.mp (mem_filter.mp hx).1).2]

theorem chart_supply_total (N s : ℕ) :
    ∑ t ∈ chartLabels, chartSupply N t s = (conicFirst N s:ℚ) := by
  unfold chartSupply conicFirst
  rw [chart_disjoint_sum,Nat.cast_sum]

theorem chart_contact_pulse {N s x p : ℕ} (hx : x ∈ conicScreen N s) (hp : 0 < p) :
    bPulse p 0 x = if p ∣ x then 1 else 0 := by
  have h0 : 1 ≤ 0+x := by
    rw [zero_add]
    exact Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  split <;> rename_i h
  · exact (bPulse_eq_one_iff_dvd hp h0).mpr (by simpa)
  exact (bPulse_eq_zero_iff_not_dvd hp h0).mpr (by simpa)

theorem chart_contact_total (N : ℕ) :
    ∑ t ∈ chartLabels, ∑ p ∈ gapPrimes N.sqrt N, chartContact N t N.sqrt p =
      (conicBill N N.sqrt:ℚ) := by
  unfold chartContact
  rw [sum_comm,conic_source_total,Nat.cast_sum]
  simp only [chart_disjoint_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [conic_sources hx,Nat.cast_mul,←mul_sum]
  congr 1
  rw [←sum_boole]
  exact sum_congr rfl fun p hp => by
    rw [chart_contact_pulse hx (mem_filter.mp hp).2.pos]
    split <;> simp

theorem chart_pressure_exact (N : ℕ) :
    ∑ t ∈ chartLabels, chartExcess N t =
      (conicBill N N.sqrt:ℚ) -
        ∑ t ∈ chartLabels, chartRate t N.sqrt N * chartSupply N t N.sqrt := by
  simp only [chartExcess,sum_sub_distrib,←sum_mul,chartRate,chart_contact_total]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
