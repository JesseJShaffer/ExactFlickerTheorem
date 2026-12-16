import SignedPolarity
import SourceContraction
import DualInventory
import SignedPrice
import WaveTensor
import WaveTensorPrice
import WaveTensorScale
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag

/-- Fixed for the whole board at this modulus, including all ties. -/
def turnAt (n t : ℕ) (D : Finset ℕ) (m : ℕ) : Bool :=
  if lambda2Weight D m * cap2Err n t m < 0 then true else false

def orientedRead (n t : ℕ) (D : Finset ℕ) (m : ℕ) :=
  strandSum n t m (turnAt n t D m)

def priceStrands (n t c : ℕ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ cap2LcmImage D, lambda2Weight D m / m * (orientedRead n t D m:ℚ)

theorem price_turn_exact (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    let D := cap2SetSelbergSupport n c
    lambda2Weight D m / m * (orientedRead n t D m:ℚ) =
      lambda2Weight D m / m * (strandSum n t m false:ℚ) +
        2*max (-(lambda2Weight D m * cap2Err n t m)) 0 := by
  intro D
  have h0 : 0 < (m:ℚ) := Nat.cast_pos.mpr (wave_lcm_support hm).1
  have he : (waveTensorRead n t (waveExactRadius n) m:ℚ) + cap2Card n t =
      (m:ℚ)*cap2DivCount n t m := by
    exact_mod_cast wave_tensor_count hn ht (wave_exact_radius_bound n) hm
  have hu : (waveTensorRead n t (waveExactRadius n) m:ℚ)/m = cap2Err n t m := by
    rw [cap2Err,div_eq_iff h0.ne',sub_mul,div_mul_cancel₀ _ h0.ne',mul_comm _ (m:ℚ)]
    exact eq_sub_of_add_eq he
  unfold orientedRead turnAt
  by_cases h : lambda2Weight D m * cap2Err n t m < 0
  · rw [ite_eq_left h,max_eq_left (neg_nonneg.mpr h.le),← strand_turn hn ht,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,← hu]
    ring
  · rw [ite_eq_right h,max_eq_right (neg_nonpos.mpr (le_of_not_gt h)),mul_zero,add_zero]

theorem price_combined (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    let D := cap2SetSelbergSupport n c
    sourceProjection n t c - unitProjection n t c + 2*negativeModes n t D =
      (sourceSum n t:ℚ)/totalG D idQ + priceStrands n t c := by
  intro D
  rw [source_contraction hn ht hc,negativeModes,priceStrands]
  rw [add_assoc,mul_sum,← sum_add_distrib]
  exact congrArg (fun a : ℚ => (sourceSum n t:ℚ)/totalG D idQ + a)
    (sum_congr rfl fun m hm => (price_turn_exact hn ht hm).symm)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
