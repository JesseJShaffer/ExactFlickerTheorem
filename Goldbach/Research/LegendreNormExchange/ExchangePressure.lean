import Goldbach.Research.LegendreNormExchange.ExchangePrime
import Goldbach.Research.LegendreNormExchange.ExchangeSlice
import Goldbach.Research.LegendreNormExchange.NormPivot
import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreNormExchange.ChartRate
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N t p : ℕ}

/-- Each generator is fixed once for the whole chart and prime. -/
def exchangeBank (N t : ℕ) (f : ℕ → ℤ × ℤ) :=
  ∀ p ∈ gapPrimes N.sqrt N, p%12=1 ∨ p%12=t →
    normPivot p (railShift t) (f p).1 (f p).2

theorem exchange_bank_exists (hs : 3 ≤ N.sqrt) (ht : t ∈ chartLabels) :
    ∃ f, exchangeBank N t f := by
  have h (p : ℕ) : ∃ v : ℤ × ℤ, p ∈ gapPrimes N.sqrt N → p%12=1 ∨ p%12=t →
      normPivot p (railShift t) v.1 v.2 := by
    by_cases hp : p ∈ gapPrimes N.sqrt N
    · by_cases hr : p%12=1 ∨ p%12=t
      · obtain ⟨hi,hpr⟩ := mem_filter.mp hp
        obtain ⟨a,b,hv⟩ := exchange_exists ht hpr (hs.trans_lt (mem_Ioc.mp hi).1) hr
        exact ⟨(a,b),fun _ _ => hv⟩
      exact ⟨(0,0),fun _ h1 => False.elim (hr h1)⟩
    exact ⟨(0,0),fun h1 => False.elim (hp h1)⟩
  choose f hf using h
  exact ⟨f,hf⟩

/-- Disjoint clipped cofactor lattice inside a two-orientation box. -/
def exchangeRegion (N t p : ℕ) (f : ℕ → ℤ × ℤ) :=
  if p%12=1 ∨ p%12=t then
    (exchangeTile N t p).biUnion fun u =>
      exchangeSlice N p u (railShift t) (f p).1 (f p).2
  else ∅

theorem exchange_region_count (hs : 3 ≤ N.sqrt) {f : ℕ → ℤ × ℤ}
    (hf : exchangeBank N t f) (hp : p ∈ gapPrimes N.sqrt N) :
    ((exchangeRegion N t p f).card:ℚ) = chartContact N t N.sqrt p := by
  rw [exchangeRegion]
  split
  · rename_i hr
    have hg := hs.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
    rw [exchange_contact hp hg (hf p hp hr),card_biUnion,Nat.cast_sum]
    intro u _ v _ huv
    apply disjoint_left.mpr
    intro q hq hq'
    exact huv ((mem_filter.mp hq).2.1.symm.trans (mem_filter.mp hq').2.1)
  rename_i h
  rw [exchange_contact_zero hp h,card_empty,Nat.cast_zero]

def exchangeExcess (N t : ℕ) (f : ℕ → ℤ × ℤ) : ℚ :=
  ∑ p ∈ gapPrimes N.sqrt N, (((exchangeRegion N t p f).card:ℚ) -
    chartRateAt t p * chartSupply N t N.sqrt)

theorem exchange_excess_eq (hs : 3 ≤ N.sqrt) {f : ℕ → ℤ × ℤ}
    (hf : exchangeBank N t f) : exchangeExcess N t f = chartExcess N t := by
  apply sum_congr rfl
  intro p hp
  rw [exchange_region_count hs hf hp]

theorem exchange_same_parent (hs : 3 ≤ N.sqrt) (ht : t ∈ chartLabels) :
    ∃ f, exchangeBank N t f ∧ exchangeExcess N t f = chartExcess N t := by
  obtain ⟨f,hf⟩ := exchange_bank_exists hs ht
  exact ⟨f,hf,exchange_excess_eq hs hf⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
