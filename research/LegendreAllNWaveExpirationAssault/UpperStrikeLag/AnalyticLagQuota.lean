import LagPower
import LagScale
import LagClipped
import LagPeerCount
import AnalyticFirstHits
import CrossingRulerThreshold
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {A S : Finset ℕ} {N k M r : ℕ}

/-- The cutoff on how often each label may be charged grows as a small power
    of N at each requested precision k. The union of the charged hits is
    strictly smaller than N / (k times the binary scale). -/
theorem lag_quota_cost (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N)
    (hr : (phaseFactor N).sqrt ≤ r) (ha : A ⊆ (shellSet N).filter (isZRough r))
    (hs : S ⊆ gapPrimes 0 N) :
    k * lagScale N * firstHits A S (lagQuota N k) < N := by
  obtain ⟨hl',_,hf,hc⟩ := lag_power_room hk hl
  have hn : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,Nat.log_zero_right] at hl'
    norm_num at hl'
  have hp : 1 ≤ lagQuota N k := Nat.one_le_two_pow
  have hh := first_hits_bound hl' hp hf hr ha hs
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (lagScale N))
  linarith only [Nat.mul_le_mul_left k hh,Nat.mul_lt_mul_of_pos_left hc hn]

theorem lag_light_quota (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N)
    (hr : (phaseFactor N).sqrt ≤ r) (ha : A ⊆ (shellSet N).filter (isZRough r))
    (hm : M ≤ lagQuota N k) :
    k * lagScale N * (lagLight A M).card <
      k * lagScale N * (A.filter Nat.Prime).card + N := by
  have h := lag_light_le (ha.trans (filter_subset ..)) M
  have ht : firstHits A (gapPrimes 0 N) M ≤ firstHits A (gapPrimes 0 N) (lagQuota N k) :=
    sum_le_sum fun p _ => min_le_min_right _ hm
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add_left ht _))) ?_
  rw [mul_add]
  exact Nat.add_lt_add_left (lag_quota_cost hk hl hr ha (Subset.refl _)) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
