import AnalyticLayerDensity
import AnalyticLayerMass
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem frontier_mass {B : Finset ℕ} (hm : (∑ p ∈ B, (p:ℝ)⁻¹) ≤ 4) (r : ℕ) :
    (2:ℝ)^r * bandMass B r ≤ 6561 := by
  refine (single_le_sum ?_ (mem_range.mpr (Nat.lt_succ_self r))).trans
    (tilted_band_mass hm r)
  exact fun i _ => mul_nonneg (by positivity) (band_mass_pos B i)

theorem omitted_layer_mass {B : Finset ℕ} (hm : (∑ p ∈ B, (p:ℝ)⁻¹) ≤ 4) (r : ℕ) :
    (2:ℝ)^r * |(∑ k ∈ range (B.card+1), bandShare B k) -
      ∑ k ∈ range (r+1), bandShare B k| ≤ 6561 := by
  rcases le_total r B.card with h|h
  · rw [←sum_range_add_sum_Ico (bandShare B) (Nat.succ_le_succ h),add_sub_cancel_left]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
    rw [mul_sum]
    refine le_trans ?_ (tilted_band_mass hm B.card)
    calc
      _ ≤ ∑ k ∈ Ico (r+1) (B.card+1), (2:ℝ)^k * bandMass B k := by
        refine sum_le_sum fun k hk => ?_
        rw [bandShare,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (band_mass_pos B k)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (le_of_lt (mem_Ico.mp hk).1)) (band_mass_pos B k)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
        (fun i _ _ => mul_nonneg (by positivity) (band_mass_pos B i))
  have he : (∑ k ∈ range (B.card+1), bandShare B k) = ∑ k ∈ range (r+1), bandShare B k := by
    refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
    intro k _ hk
    have he := powersetCard_eq_empty.mpr (lt_of_not_ge
      fun hu : k ≤ B.card => hk (mem_range.mpr (Nat.succ_le_succ hu)))
    simp [bandShare,bandMass,he]
  rw [he,sub_self,abs_zero,mul_zero]
  norm_num

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
