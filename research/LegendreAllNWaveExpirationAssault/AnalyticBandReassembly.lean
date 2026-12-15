import AnalyticHeldError
import AnalyticSampleError
import AnalyticCrestSample
import CrossingPriceBand
import ClippedLabelWave
import CrestBandEquality
import OwnerTurnoverRead
import PricedCrestTurns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def sampleWaveHeld (N U D m x : ℕ) : ℝ :=
  ∑ p ∈ Ioc N U, (crossingPrice D p:ℝ) *
    ∑ s ∈ range (N/3), crestSample m (((x+s:ℕ):ℝ)/(30*p))

theorem crest_band_reassembly {N J : ℕ} (hl : 5 ≤ J) (hj : 2*J ≤ N) (D m : ℕ) :
    (m:ℝ)^2 * (paidChunk crestSign (crossingPrice D) N (J+1) (N-J):ℝ) =
      2 * ((sampleWaveHeld N (bandTop N J) D m (N*N+(2*N-N/3)) -
        sampleWaveHeld N (bandTop N J) D m (N*N)) +
        (heldError N (bandTop N J) D m (N*N+(2*N-N/3)) -
        heldError N (bandTop N J) D m (N*N))) := by
  rw [band_transpose,Int.cast_sum]
  simp only [sampleWaveHeld,heldError,←sum_sub_distrib,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [band_integral hp hl hj]
  simp only [Int.cast_mul,Int.cast_sum,Int.cast_ofNat,Int.cast_sub,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sampleError,sampleError]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
