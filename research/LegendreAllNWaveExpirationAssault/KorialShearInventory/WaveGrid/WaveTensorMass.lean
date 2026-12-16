import WaveTensorScale
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open GoldbachO1GreedyDualOffDiag
variable {D : Finset ℕ} {r : ℕ}

theorem wave_id_totient (r : ℕ) : kernelG idQ r ≤ idQ r := by
  rw [kernelG_id_eq_totient,idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply]
  exact Nat.cast_le.mpr (Nat.totient_le _)

theorem wave_id_column (hs : QuadSupport D idQ) (hr : r ∈ D) :
    kernelG idQ r * column D idQ (fun _ => 1) r ≤ totalG D idQ := by
  have h := column_mass hs hr
  rw [column,← sum_filter]
  refine le_trans ?_ h
  refine mul_le_mul (wave_id_totient r) ?_ ?_ (hs.pos _ (support_pos hs hr)).le
  · refine sum_le_sum fun d hd =>
      one_div_le_one_div_of_le (hs.good _ (mem_filter.mp hd).1) (wave_id_totient d)
  · refine sum_nonneg fun d hd => ?_
    exact (one_div_pos.mpr (hs.pos _ (support_pos hs (mem_filter.mp hd).1))).le

/-- A stage-uniform bound for the absolute grouped coefficients.
    Only a cubic power of the reciprocal mass remains. -/
theorem wave_group_mass (hs : QuadSupport D idQ) :
    ∑ m ∈ cap2LcmImage D, |lambda2Weight D m| / m ≤ (totalG D idQ)^3 := by
  have h1 : (∑ m ∈ cap2LcmImage D, |lambda2Weight D m| / m) ≤
      mainForm D idQ (fun _ => 1) := by
    rw [mainForm,← lcm_fiber_sum D (fun p => (1:ℚ)*1/idQ (p.1.lcm p.2))]
    refine sum_le_sum fun m _ => ?_
    rw [lambda2Weight]
    refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg m)).trans ?_
    rw [div_eq_mul_inv,sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [← div_eq_mul_inv,(mem_filter.mp hp).2,idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply,abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (best_abs_le_one hs hd) (best_abs_le_one hs he) (abs_nonneg _) zero_le_one)
      (Nat.cast_nonneg _)
  apply h1.trans
  let G := totalG D idQ
  rw [kernel_diagonal hs,show totalG D idQ ^ 3 = G^2*∑ r ∈ D, 1 / kernelG idQ r from pow_succ ..,
    mul_sum]
  refine sum_le_sum fun r hr => ?_
  let S := column D idQ (fun _ => 1) r
  have hh := hs.good _ hr
  have hn : 0 ≤ S := by
    unfold S column
    exact sum_nonneg fun d hd => by
      split
      · exact (one_div_pos.mpr (hs.pos _ (support_pos hs hd))).le
      · exact le_rfl
  have hsq := pow_le_pow_left₀ (mul_nonneg hh.le hn) (wave_id_column hs hr) 2
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hh]
  change kernelG idQ r * S^2 * kernelG idQ r ≤ G^2
  rw [show kernelG idQ r * S^2 * kernelG idQ r = (kernelG idQ r*S)^2 by ring]
  exact hsq

theorem wave_group_charge (hs : QuadSupport D idQ) {w : ℕ → ℚ} {B : ℚ}
    (hb : 0 ≤ B) (hw : ∀ m ∈ (cap2LcmImage D).erase 1, w m ≤ B) :
    waveScalePrice D w ≤ B*((totalG D idQ)^3-1) := by
  have hm : 1 ∈ cap2LcmImage D := mem_image.mpr
    ⟨(1,1),mem_product.mpr ⟨hs.unit,hs.unit⟩,by simp⟩
  have he := wave_group_mass hs
  rw [← sum_erase_add _ _ hm,lambda2Weight_one hs,abs_one,Nat.cast_one,div_one] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr he) hb)
  rw [mul_sum]
  refine sum_le_sum fun m h => ?_
  rw [← mul_div_assoc,mul_comm B]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw m h) (abs_nonneg _))
    (Nat.cast_nonneg m)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
