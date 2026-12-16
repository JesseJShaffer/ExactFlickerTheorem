import WaveRungPacking
import WaveUnitPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {W c t k : ℕ} {D : Finset ℕ}

theorem wave_inv_rung (hw : 6 ∣ W) (hs : D ⊆ waveUnits W c) (ht : 1 < t) :
    ∑ r ∈ D.filter (fun i => i.sqrt = t), (1:ℚ)/(r*r.sqrt) ≤
      -(1:ℚ)/((t+1:ℕ)-1:ℚ) - -1/((t:ℚ)-1) := by
  have ht' : 1 < (t:ℚ) := by exact_mod_cast ht
  have hp : 0 < (t:ℚ)-1 := by linarith
  have ht0 : 0 < (t:ℚ) := by linarith
  calc
    _ ≤ ∑ _ ∈ D.filter (fun i => i.sqrt = t), (1:ℚ)/(t*t*t) := by
      refine sum_le_sum fun i hi => ?_
      have he := (mem_filter.mp hi).2
      rw [he]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_sqrt.mp he.ge) ht0.le)
    _ ≤ (t:ℚ)*(1/(t*t*t)) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ hs)).trans
        (wave_rung_card hw (by linarith)))
    _ ≤ _ := by
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith

theorem wave_common_mass (hw : 6 ∣ W) (hs : D ⊆ waveUnits W c) (h1 : 1 ∈ D)
    (hk : 1 < k) (h : ∀ r ∈ D.erase 1, k ≤ r.sqrt) :
    ∑ r ∈ D, (1:ℚ)/(r*r.sqrt) ≤ 1 + 1/((k:ℚ)-1) := by
  let M := c.sqrt+k
  have hm : k ≤ M := Nat.le_add_left _ _
  have hf (i : ℕ) (hi : i ∈ D.erase 1) : i.sqrt ∈ Ico k M :=
    mem_Ico.mpr ⟨h i hi,lt_of_le_of_lt
      (Nat.sqrt_le_sqrt (mem_Icc.mp (mem_filter.mp (hs (mem_erase.mp hi).2)).1).2)
      (Nat.lt_add_of_pos_right (by linarith))⟩
  let f := fun t : ℕ => -(1:ℚ)/((t:ℚ)-1)
  rw [← sum_erase_add _ _ h1,← sum_fiberwise_of_maps_to hf,
    Nat.sqrt_one,Nat.cast_one,mul_one,div_one,add_comm]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ t ∈ Ico k M, (f (t+1) - f t) :=
      sum_le_sum fun t ht => wave_inv_rung hw ((erase_subset _ _).trans hs)
        (lt_of_lt_of_le hk (mem_Ico.mp ht).1)
    _ = f M - f k := sum_Ico_sub f hm
    _ ≤ _ := by
      have hp : 1 ≤ (M:ℚ) := by exact_mod_cast hk.le.trans hm
      have he : f M ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hp)
      rw [show f k = -(1/((k:ℚ)-1)) from neg_div ..]
      linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
