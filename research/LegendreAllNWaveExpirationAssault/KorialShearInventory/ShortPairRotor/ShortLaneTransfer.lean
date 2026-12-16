import ShortLaneFlux
import ShortRotorPanel
import DepthPairGrid
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N j p q : ℕ}

theorem edge_nonneg : 0 ≤ edgeWeight N p q := by
  unfold edgeWeight; split <;> norm_num

theorem short_lane_expand (hj : 0 < j) (hn : 2^(18*j) ≤ N) :
    let S := gapPrimes (icbrtNat N) N
    shortFlux (laneRate N j) =
      ∑ p ∈ S, ∑ q ∈ S, shortLane (depthLane j p) (depthLane j q) *
        (1/(p:ℚ)) * (1/(q:ℚ)) := by
  let S := gapPrimes (icbrtNat N) N
  have h : ∀ p ∈ S, depthLane j p ∈ Ico 6 18 := fun _ hp => lane_in_range hj hn hp
  dsimp only
  rw [←sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun i _ => ?_
  change _ = ∑ p ∈ depthSlice N j i, _
  have he (p : ℕ) (hp : p ∈ depthSlice N j i) :
      ∑ q ∈ S, shortLane (depthLane j p) (depthLane j q) * (1/(p:ℚ)) * (1/(q:ℚ)) =
      ∑ l ∈ Ico 6 18, shortLane i l * (1/(p:ℚ)) * laneRate N j l := by
    rw [←sum_fiberwise_of_maps_to h,(mem_filter.mp hp).2]
    refine sum_congr rfl fun l _ => ?_
    rw [laneRate,mul_sum]
    exact sum_congr rfl fun _ hq => by rw [(mem_filter.mp hq).2]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [←sum_mul,←mul_sum]
  rfl

theorem short_lane_smaller (hj : 100000 ≤ j) (hn : 2^(18*j) ≤ N)
    (hp : p ∈ gapPrimes (icbrtNat N) N) (hq : q ∈ gapPrimes (icbrtNat N) N) :
    shortLane (depthLane j p) (depthLane j q) * (1/(p:ℚ)) * (1/(q:ℚ)) ≤
      edgeWeight N p q * (1/(p:ℚ)) * (1/(q:ℚ)) +
      if p = q then (1/(p:ℚ))/10000 else 0 := by
  have hj' : 0 < j := by linarith
  have hi := lane_in_range hj' hn hp
  have hl := lane_in_range hj' hn hq
  have hp' : p ∈ depthSlice N j (depthLane j p) := mem_filter.mpr ⟨hp,rfl⟩
  have hq' : q ∈ depthSlice N j (depthLane j q) := mem_filter.mpr ⟨hq,rfl⟩
  by_cases hd : p = q
  · subst q
    have h1 : shortLane (depthLane j p) (depthLane j p) ≤ 1/2 := by
      unfold shortLane; split <;> norm_num
    have h2 : (10000:ℚ) ≤ p := by
      have he : 14 ≤ depthLane j p*j := by nlinarith [(mem_Ico.mp hi).1]
      exact_mod_cast (show 10000 ≤ 2^14 by norm_num : (10000:ℕ) ≤ _).trans
        ((Nat.pow_le_pow_right (by norm_num) he).trans (lane_left hp').le)
    have h3 := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 10000) h2
    rw [ite_eq_left rfl]
    apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg edge_nonneg (by positivity))
      (by positivity))
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ 1/p by positivity)
    linarith only [h4,mul_le_mul_of_nonneg_right
      (show shortLane (depthLane j p) (depthLane j p) ≤ 1 by linarith)
      (show (0:ℚ) ≤ 1/p*(1/p) by positivity)]
  rw [ite_eq_right hd,add_zero]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (by positivity)) (by positivity)
  unfold shortLane
  split
  · rename_i h
    have hh : p*q ≤ N := by
      have hi' := (mem_Ico.mp hi).1
      have hl' := (mem_Ico.mp hl).1
      refine (Nat.mul_le_mul (lane_right hj' (by linarith) hp')
        (lane_right hj' (by linarith) hq')).trans ?_
      rw [←pow_add,←add_mul]
      exact (Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (Nat.mul_le_mul_right j (by linarith : depthLane j p+1+(depthLane j q+1) ≤ 18))).trans hn
    rw [edgeWeight,ite_eq_left ⟨hd,hh⟩]
  exact edge_nonneg

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
