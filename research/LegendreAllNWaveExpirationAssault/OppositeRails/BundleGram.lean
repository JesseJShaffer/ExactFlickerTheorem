import KorialChart
import KorialBalance
import BundlePrice
import GramFloor
import DirectedEnergy
import ContactGram
import ProjectiveToll
import LagTranspose
import PairReceiver
import SparseContacts
import SparsePrice
import ChartRate
import ChartCharacters
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
variable {N b : ℕ}

theorem sparse_paid_by_toll (N : ℕ) : sparseContacts N ≤ projectiveToll N := by
  rw [toll_split,le_add_iff_nonneg_left]
  refine sum_nonneg fun t _ => sum_nonneg fun p _ => mul_nonneg ?_ (contact_nonneg ..)
  unfold denseWeight
  split
  · apply div_nonneg (by positivity)
    linarith
  exact le_rfl

/-- The same unweighted bundle population feeds three different prices.
One may choose the best on each shell. -/
theorem bundle_three_prices (hb : 3 ≤ b) (hs : b ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4)
    (ht : 60*projectiveToll N ≤ ((bundleRows N b).card:ℚ)) :
    let G := 2*((bundleClear N b).card:ℚ)-1
    let P := (((shellSet N).filter Nat.Prime).card:ℚ)
    let M := ((bundleRows N b).card:ℚ)
    G ≤ 5*P + 4*(∑ t ∈ chartLabels, denseExcess N t) + M/15 ∧
    4*G ≤ 12*P + 3*commonPrice N + M/5 ∧
    G ≤ 9*P + 12*directedEnergy N + 2*M/15 := by
  have hn := hs.trans (Nat.sqrt_le_self N)
  have ha : 2*((bundleClear N b).card:ℚ) ≤ conicFirst N N.sqrt +
      (((shellSet N).filter Nat.Prime).card:ℚ) + 1 := by exact_mod_cast bundle_supply hb hs
  have hp : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (conicBill N N.sqrt:ℚ) := by exact_mod_cast conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt
  have hl := projective_bill_bound (hb.trans hs) hr
  rw [lag_transpose] at hl
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linarith only [ht,sparse_paid_by_toll N,bundle_dense_price hb hs hr]
  · linarith only [ht,hl,ha,hp]
  linarith only [ht,ha,hp,sparse_paid_by_toll N,directed_bill (hb.trans hs) hr]

theorem bundle_fano_price (hb : 3 ≤ b) (hs : b ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4)
    (ht : 60*projectiveToll N ≤ ((bundleRows N b).card:ℚ))
    (he : 2*directedEnergy N ≤ 5*denseToll N) :
    2*((bundleClear N b).card:ℚ)-1 ≤
      9*(((shellSet N).filter Nat.Prime).card:ℚ) + ((bundleRows N b).card:ℚ)/2 := by
  have hn := hs.trans (Nat.sqrt_le_self N)
  have ha : 2*((bundleClear N b).card:ℚ) ≤ conicFirst N N.sqrt +
      (((shellSet N).filter Nat.Prime).card:ℚ) + 1 := by exact_mod_cast bundle_supply hb hs
  have hp : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (conicBill N N.sqrt:ℚ) := by exact_mod_cast conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt
  rw [toll_split] at ht
  have h0 : 0 ≤ sparseContacts N :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => contact_nonneg ..
  linarith only [ht,ha,hp,he,h0,directed_bill (hb.trans hs) hr]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
