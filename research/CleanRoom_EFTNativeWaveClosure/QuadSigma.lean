module

public import QuadCount

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_inverse_labels {m h : ℕ} (hm : m ∈ Finset.Icc 1 h) :
    (1/(m:ℚ))*packedSum h m = ∑ d ∈ packedLabels h m,1/(d:ℚ) := by
  have hp : 0 < m := (Finset.mem_Icc.mp hm).1
  have hit : ∀ d ∈ packedLabels h m, m/d ∈ packedLabels h m ∧ m/(m/d) = d := by
    intro d hd
    obtain ⟨hb,hdv⟩ := Finset.mem_filter.mp hd
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hp hdv) (Finset.mem_Icc.mp hb).1,
      (Nat.div_le_self m d).trans (Finset.mem_Icc.mp hm).2⟩,Nat.div_dvd_of_dvd hdv⟩,
      Nat.div_div_self hdv hp.ne'⟩
  rw [packedSum,Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => m/d) (fun d hd => (hit d hd).1) ?_ ?_ ?_
  · intro a ha b hb he
    rw [← (hit a ha).2, he,(hit b hb).2]
  · exact fun b hb => ⟨_,(hit b hb).1,(hit b hb).2⟩
  intro d hd
  have hv : (↑(m/d):ℚ)*(d:ℚ) = m := by
    exact_mod_cast Nat.div_mul_cancel (Finset.mem_filter.mp hd).2
  have hb : 0 < m/d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hit d hd).1).1).1
  rw [eq_div_iff (by positivity : (↑(m/d):ℚ) ≠ 0),mul_assoc,mul_comm (d:ℚ),hv,
    one_div,inv_mul_cancel₀ (by positivity)]

theorem quad_packed_charge {h : ℕ} (hh : 0 < h) :
    (∑ m ∈ Finset.Icc 1 h,quadTaper h m*(packedSum h m/h)) ≤ 2 := by
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,div_le_iff₀ (by positivity : (0:ℚ)<h)]
  refine le_trans (b:=∑ m ∈ Finset.Icc 1 h,∑ d ∈ packedLabels h m,1/(d:ℚ)) ?_ ?_
  · refine Finset.sum_le_sum fun m hm => ?_
    rw [← quad_inverse_labels hm]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity : 0 ≤ 1/(h:ℚ)))
      (packed_sum_pos _ _)
  rw [quad_exchange h (fun d => 1/(d:ℚ))]
  refine le_trans (b:=(∑ i ∈ Finset.Icc 1 h,(1:ℚ)/((i:ℚ)^2))*h) ?_ ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hp : 0 < d := (Finset.mem_Icc.mp hd).1
    have he : (↑(h/d):ℚ)*(d:ℚ) ≤ h := by exact_mod_cast Nat.div_mul_le_self h d
    field_simp
    exact he
  exact mul_le_mul_of_nonneg_right ((taper_reciprocal_squares hh).trans
    (sub_le_self _ (by positivity))) (by positivity)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
