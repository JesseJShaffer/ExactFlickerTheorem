module

public import QuadTriangle

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open ArithmeticFunction

theorem quad_transpose (h : ℕ) :
    quadMean h =
      ∑ m ∈ Finset.Icc 1 h, quadTaper h m*shadowDivisorWeight m.primeFactors (slotG h) := by
  have h1 : ∀ m ∈ Finset.Icc 1 h, quadTaper h m*shadowDivisorWeight m.primeFactors (slotG h) =
      ∑ d ∈ Finset.Icc 1 h, if d ∣ m then quadTaper h m*((moebius d:ℚ)*slotG h d) else 0 := by
    intro m hm
    rw [quad_wave_read (Finset.mem_Icc.mp hm).1 _ (fun _ he => slotG_off he),Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by split <;> simp
  rw [Finset.sum_congr rfl h1,Finset.sum_comm,quadMean]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter,← Finset.sum_mul,quadCoef]
  have hp : 0 < d := (Finset.mem_Icc.mp hd).1
  apply (div_eq_iff (show (d:ℚ) ≠ 0 by positivity)).mpr
  change _ = (∑ m ∈ taperHits h d, quadTaper h m)*_*_
  rw [mul_right_comm,quad_taper_sum hp]
  ring

def quadSingle (h m : ℕ) : ℚ :=
  if m.primeFactors.card = 1 then slotCenter h m.minFac else 0

theorem quad_single_pos (h m : ℕ) : 0 ≤ quadSingle h m := by
  unfold quadSingle
  split
  · exact slot_center_nonneg _ (Nat.minFac_pos _)
  exact le_rfl

theorem quad_mean_row {h m : ℕ} (hm : m ∈ Finset.Icc 1 h) :
    shadowDivisorWeight m.primeFactors (slotG h) ≤
    (if m=1 then slotG h 1 else 0)+quadSingle h m+packedSum h m/h := by
  obtain ⟨hp,hb⟩ := Finset.mem_Icc.mp hm
  have hh : 0 < h := hp.trans hb
  have hv := div_nonneg (packed_sum_pos h m) (Nat.cast_nonneg (α:=ℚ) h)
  by_cases he : m=1
  · rw [he,ite_eq_left rfl,Nat.primeFactors_one]
    have h0 : shadowDivisorWeight ∅ (slotG h) = slotG h 1 := by simp [shadowDivisorWeight]
    rw [h0]
    subst m
    exact (le_add_of_nonneg_right (quad_single_pos _ _)).trans (le_add_of_nonneg_right hv)
  rw [ite_eq_right he,zero_add]
  have hs := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he,Nat.minFac_dvd m,
    (show 0<m from hp).ne'⟩
  rcases (show 1 ≤ m.primeFactors.card from Finset.card_pos.mpr ⟨_,hs⟩).eq_or_lt with hc|hc
  · have hu : m.primeFactors={m.minFac} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hs,fun _ hd => Finset.card_le_one.mp hc.ge _ hd _ hs⟩
    rw [quadSingle,ite_eq_left hc.symm,hu,shadow_divisor_weight_single_hit]
    have ht := slot_center_range hh (Nat.minFac_pos m) (show 0<1 by norm_num)
      (by rw [mul_one]; exact (Nat.minFac_le hp).trans hb)
    rw [slotBond,mul_one] at ht
    exact (sub_nonneg.mp ht.1).trans (le_add_of_nonneg_right hv)
  have ht := packed_centered_read hp hb (Finset.Subset.refl _) hs hc
  exact (le_abs_self _).trans (((le_div_iff₀ (by positivity : (0:ℚ)<h)).mpr ht).trans
    (le_add_of_nonneg_left (quad_single_pos _ _)))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
