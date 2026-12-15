import LagClipped
import LagScale
import AnalyticLagSuffix
import CrossingRulerThreshold
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
variable {N M r : ℕ} {A S : Finset ℕ}

/-- Uniform over arbitrary subsets of screened physical slots and arbitrary
    subfamilies of proper source primes, including choices made after screening. -/
theorem first_hits_bound (hl : 568000 ≤ Nat.log 2 N) (hm : 1 ≤ M)
    (hf : M * lagScale N ^ 2 ≤ phaseFactor N ^ 3) (hr : (phaseFactor N).sqrt ≤ r)
    (ha : A ⊆ (shellSet N).filter (isZRough r)) (hs : S ⊆ gapPrimes 0 N) :
    lagScale N ^ 2 * firstHits A S M ≤
      N * (80000 * (Nat.log 2 (M * lagScale N ^ 2) + 7) + 5) := by
  let D := M * lagScale N ^ 2
  have h0 : 0 < lagScale N := by unfold lagScale; positivity
  have hd : 1 ≤ D := by unfold D; exact Nat.mul_pos hm (by positivity)
  refine (Nat.mul_le_mul_left _ (first_hits_split ha hs M (N/D))).trans ?_
  rw [mul_add]
  have h1 : lagScale N ^ 2 * (N/D*M) ≤ N := by
    rw [show lagScale N ^ 2 * (N/D*M) = N/D*D by unfold D; ring]
    exact Nat.div_mul_le_self _ _
  refine le_trans (Nat.add_le_add h1 (lag_suffix_hits hl hd hf hr)) ?_
  exact le_of_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
