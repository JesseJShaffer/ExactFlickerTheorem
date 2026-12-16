import WaveUnitPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {W c t q : ℕ}

/-- The half-slot with quotient 1 modulo 3 is reserved for a multiple of 3. -/
theorem wave_rung_card (hw : 6 ∣ W) (ht : 0 < t) :
    ((waveUnits W c).filter fun i => i.sqrt = t).card ≤ t := by
  let a := (t*t)/2
  let j := (a+1)/3
  let J := (Icc a (a+t)).erase (3*j+1)
  have hj : 3*j+1 ∈ Icc a (a+t) := by
    by_cases he : t = 1
    · subst t
      exact mem_Icc.mpr ⟨by norm_num [j,a],by norm_num [j,a]⟩
    have h := Nat.mod_add_div (a+1) 3
    have h' := Nat.mod_lt (a+1) (by norm_num : 0 < 3)
    have ht2 : 2 ≤ t := lt_of_le_of_ne ht (Ne.symm he)
    unfold j
    exact mem_Icc.mpr ⟨by linarith,by linarith [Nat.zero_le ((a+1)%3)]⟩
  have hJ : J.card = t := by
    rw [card_erase_of_mem hj,Nat.card_Icc]
    rw [add_assoc,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
  have odd (i : ℕ) (hi : i ∈ waveUnits W c) : i = 2*(i/2)+1 := by
    have hx := Nat.not_coprime_of_dvd_of_dvd (m := i) (n := W) (by norm_num : 1 < 2)
    have h : ¬ 2 ∣ i := fun hd =>
      hx hd ((by norm_num : 2 ∣ 6).trans hw) (mem_filter.mp hi).2
    have he := (Nat.mod_two_eq_zero_or_one i).resolve_left
      (fun e => h (Nat.dvd_of_mod_eq_zero e))
    linarith only [he,Nat.mod_add_div i 2]
  refine le_trans (card_le_card_of_injOn (t := J) (fun i => i/2) ?_ ?_) hJ.le
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,mem_Icc.mpr ⟨?_,?_⟩⟩
    · intro h
      have hd : 3 ∣ i := ⟨2*j+1,by linarith only [odd i hi,h]⟩
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) hd
        ((by norm_num : 3 ∣ 6).trans hw) (mem_filter.mp hi).2
    · exact Nat.div_le_div_right (he ▸ Nat.sqrt_le i)
    · have h1 := Nat.lt_succ_sqrt i
      rw [he,Nat.succ_eq_add_one] at h1
      have h2 := Nat.div_add_mod (t*t) 2
      unfold a
      have h3 : t*t%2 < 2 := Nat.mod_lt _ (by norm_num)
      nlinarith only [h1,h2,h3,odd i hi]
  · intro i hi k hk he
    change i / 2 = k / 2 at he
    linarith only [odd i (mem_filter.mp hi).1,odd k (mem_filter.mp hk).1,he]

theorem wave_rung_sum (hw : 6 ∣ W) (c : ℕ) :
    ∑ i ∈ waveUnits W c, (1:ℚ)/i.sqrt ≤ c.sqrt := by
  have hs (i : ℕ) (hi : i ∈ waveUnits W c) : i.sqrt ∈ Icc 1 c.sqrt := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨Nat.sqrt_pos.mpr h1,Nat.sqrt_le_sqrt h2⟩
  rw [← sum_fiberwise_of_maps_to hs]
  calc
    _ ≤ ∑ _ ∈ Icc 1 c.sqrt, (1:ℚ) := by
      refine sum_le_sum fun t ht => ?_
      have hp : 0 < (t:ℚ) := Nat.cast_pos.mpr (mem_Icc.mp ht).1
      rw [sum_congr rfl (g := fun _ => (1:ℚ)/t)
        (fun i hi => by rw [(mem_filter.mp hi).2]),sum_const,nsmul_eq_mul,← mul_div_assoc,
        mul_one,div_le_iff₀ hp,one_mul]
      exact Nat.cast_le.mpr (wave_rung_card hw (mem_Icc.mp ht).1)
    _ = _ := by simp


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
