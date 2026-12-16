import WaveSharedAxis
import WaveCommonRung
import WaveUnitPromotion
import WaveTensorScale
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open GoldbachO1GreedyDualOffDiag
variable {D : Finset ℕ} {W c k : ℕ}

theorem wave_root_pairs (hs : QuadSupport D idQ) :
    waveScalePrice D (fun m => m.sqrt) + 1 ≤
      ∑ v ∈ D ×ˢ D, ((v.1.lcm v.2).sqrt:ℚ)/v.1.lcm v.2 := by
  have hm : 1 ∈ cap2LcmImage D := mem_image.mpr
    ⟨(1,1),mem_product.mpr ⟨hs.unit,hs.unit⟩,by simp⟩
  have he : ∑ m ∈ cap2LcmImage D, |lambda2Weight D m| * m.sqrt / (m:ℚ) =
      waveScalePrice D (fun m => m.sqrt) + 1 := by
    rw [← sum_erase_add _ _ hm,lambda2Weight_one hs,Nat.sqrt_one,Nat.cast_one,
      abs_one,mul_one,div_one]
    rfl
  rw [← he,sum_product,← lcm_fiber_sum D (fun p =>
    ((p.1.lcm p.2).sqrt:ℚ)/p.1.lcm p.2)]
  refine sum_le_sum fun m _ => ?_
  rw [lambda2Weight]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_mul,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [← div_eq_mul_inv,(mem_filter.mp hp).2,abs_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_of_le_one_left (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left (abs_nonneg _) (best_abs_le_one hs hd)).trans
    (best_abs_le_one hs he)

theorem wave_root_mass (hs : QuadSupport D idQ) (hw : 6 ∣ W)
    (hu : D ⊆ waveUnits W c) (hk : 1 < k) (h : ∀ r ∈ D.erase 1, k ≤ r.sqrt) :
    waveScalePrice D (fun m => m.sqrt) + 1 ≤ (c:ℚ)*(1+1/((k:ℚ)-1)) := by
  have hf (v : ℕ × ℕ) (hv : v ∈ D ×ˢ D) : v.1.gcd v.2 ∈ D :=
    hs.closed (Nat.gcd_dvd_left _ _) (mem_product.mp hv).1
  refine (wave_root_pairs hs).trans ?_
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wave_common_mass hw hu hs.unit hk h)
      (Nat.cast_nonneg c))
  rw [mul_sum]
  exact sum_le_sum fun r hr => wave_gcd_strip hw hu (support_pos hs hr)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
