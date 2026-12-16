import DepthLaneReference
import DepthPairGrid
import DepthPairBudget
import OuterRungRate
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N j p q : ℕ}

theorem lanes_mass (hj : 0 < j) (hn : 2^(18*j) ≤ N) :
    ∑ i ∈ Ico 6 18, laneRate N j i = gapRate (icbrtNat N) N :=
  sum_fiberwise_of_maps_to (fun _ hp => lane_in_range hj hn hp) _

theorem lane_expand (hj : 0 < j) (hn : 2^(18*j) ≤ N) :
    let S := gapPrimes (icbrtNat N) N
    laneFlux (laneRate N j) =
      ∑ p ∈ S, ∑ q ∈ S, laneKernel (depthLane j p) (depthLane j q) *
        (1/(p:ℚ)) * (1/(q:ℚ)) := by
  let S := gapPrimes (icbrtNat N) N
  have h : ∀ p ∈ S, depthLane j p ∈ Ico 6 18 := fun _ hp => lane_in_range hj hn hp
  dsimp only
  rw [←sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun i _ => ?_
  change _ = ∑ p ∈ depthSlice N j i, _
  have he (p : ℕ) (hp : p ∈ depthSlice N j i) :
      ∑ q ∈ S, laneKernel (depthLane j p) (depthLane j q) * (1/(p:ℚ)) * (1/(q:ℚ)) =
      ∑ l ∈ Ico 6 18, laneKernel i l * (1/(p:ℚ)) * laneRate N j l := by
    rw [←sum_fiberwise_of_maps_to h,(mem_filter.mp hp).2]
    refine sum_congr rfl fun l _ => ?_
    rw [laneRate,mul_sum]
    exact sum_congr rfl fun _ hq => by rw [(mem_filter.mp hq).2]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [←sum_mul,←mul_sum]
  rfl

theorem lane_smaller (hj : 100000 ≤ j) (hn : 2^(18*j) ≤ N) (hu : N < 2^(18*j+18))
    (hp : p ∈ gapPrimes (icbrtNat N) N) (hq : q ∈ gapPrimes (icbrtNat N) N) :
    laneKernel (depthLane j p) (depthLane j q) * (1/(p:ℚ)) * (1/(q:ℚ)) ≤
      rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ)) +
      if p = q then (1/(p:ℚ))/10000 else 0 := by
  have hj' : 0 < j := by linarith
  have hi := lane_in_range hj' hn hp
  have hl := lane_in_range hj' hn hq
  have hp' : p ∈ depthSlice N j (depthLane j p) := mem_filter.mpr ⟨hp,rfl⟩
  have hq' : q ∈ depthSlice N j (depthLane j q) := mem_filter.mpr ⟨hq,rfl⟩
  by_cases hd : p = q
  · subst q
    have h1 := (lane_kernel_range hi hi).2
    have h2 : (10000:ℚ) ≤ p := by
      have he : 14 ≤ depthLane j p*j := by nlinarith [(mem_Ico.mp hi).1]
      exact_mod_cast (show 10000 ≤ 2^14 by norm_num : (10000:ℕ) ≤ _).trans
        ((Nat.pow_le_pow_right (by norm_num) he).trans (lane_left hp').le)
    have h3 := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 10000) h2
    rw [ite_eq_left rfl]
    apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg rung_pair_nonneg (by positivity))
      (by positivity))
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ 1/p by positivity)
    linarith only [h4,mul_le_mul_of_nonneg_right
      (show laneKernel (depthLane j p) (depthLane j p) ≤ 1 by linarith)
      (show (0:ℚ) ≤ 1/p*(1/p) by positivity)]
  rw [ite_eq_right hd,add_zero]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (by positivity)) (by positivity)
  unfold laneKernel
  split
  · rename_i h
    rw [rungPair,ite_eq_left ⟨hd,shallow_product hj' hn hi hl hp' hq' h⟩]
    exact lane_share hj hu hp'
  exact rung_pair_nonneg

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
