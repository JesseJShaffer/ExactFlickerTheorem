module

public import QuadSigma

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_mean_upper {h : ℕ} (hh : 0<h) : quadMean h ≤ 2*slotH h+1 := by
  have h0 : 1 ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨le_rfl,hh⟩
  have h1 : (∑ m ∈ Finset.Icc 1 h, quadTaper h m*(if m=1 then slotG h 1 else 0))
      ≤ slotH h-1 := by
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',ite_eq_left h0]
    rw [← lifted_slot_one hh]
    apply mul_le_of_le_one_left (dual_G_pos (by norm_num))
    rw [quadTaper,Nat.cast_one,div_one]
    exact sub_le_self _ (by positivity)
  rw [quad_transpose]
  have hu := Finset.sum_le_sum (s:=Finset.Icc 1 h) (fun m hm =>
    mul_le_mul_of_nonneg_left (quad_mean_row hm) (quad_taper_pos hm))
  simp only [mul_add, Finset.sum_add_distrib] at hu
  exact hu.trans (by linarith only [h1,quad_single_charge hh,quad_packed_charge hh])

theorem quad_triangle_upper {q h N : ℕ} (hq : 0 < q) (hh : 0 < h) (hn : q*h ≤ N)
    (L : ℕ) :
    phaseTriangle L N (quadRay h q) ≤ (2*(slotH h-1)+7/2)*(N:ℚ)^2 := by
  have he : (q:ℚ)^2*h^2 ≤ (N:ℚ)^2 := by rw [← mul_pow];exact_mod_cast Nat.pow_le_pow_left hn 2
  linarith only [he,mul_le_mul_of_nonneg_right (quad_mean_upper hh) (sq_nonneg (N:ℚ)),
    (abs_le.mp (quad_triangle_error (h:=h) hq L N)).2]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
