import CrossingAxisSum
import CrossingAxisSets
import OwnerCrossingLabel
import LabelRankBalance
import OwnerPrice
import CrossingPriceBand
import ClippedLabelWave
import OwnerTurnoverRead
import PricedCrestTurns
import LimitsAndBounds.LPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open LimitsAndBounds.LPFownershipRules

def productSignal (N J a b : ℕ) :=
  if a*b ∈ Ioc N (bandTop N J) then
    labelSpin a * (ownerPrice (a*b):ℤ) * bandSignal N J (a*b)
  else 0

def orderedSignal (N J D b : ℕ) :=
  ∑ a ∈ (outerAxis (bandTop N J) D).filter (fun a => lpfOf a ≤ lpfOf b),
    productSignal N J a b

theorem ordered_wave_identity {N D : ℕ} (hd : 0 < D) (hn : D^4 ≤ N) (J : ℕ) :
    paidChunk crestSign (crossingPrice D) N (J+1) (N-J) =
      ∑ b ∈ innerAxis (bandTop N J) D, orderedSignal N J D b := by
  let f := fun p a => labelSpin a * (ownerPrice p:ℤ) * bandSignal N J p
  rw [band_transpose]
  trans ∑ p ∈ Ioc N (bandTop N J), ∑ a ∈ crossingLabels p D, f p a
  · refine sum_congr rfl fun p _ => ?_
    simp only [crossingPrice,mul_sum,sum_mul,f]
    exact sum_congr rfl fun _ _ => by ring
  exact (axes_sum hd hn f).trans (axes_by_source N (bandTop N J) D f)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
