module

public import RotationBend

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def turnTags (T A : ℕ) := Finset.Icc 1 T ×ˢ Finset.Icc (-(A:ℤ)) (A:ℤ)
def turnSlope (z : ℚ) (v : ℕ) : ℚ := -z/(v*v:ℚ)
def turnClose (z : ℚ) (J : ℕ) (v : ℕ) (c : ℕ × ℤ) :=
  |(c.1:ℚ)*turnSlope z v-c.2| ≤ 1/(J:ℚ)
instance turnCloseTest (z : ℚ) (J v : ℕ) (c : ℕ × ℤ) : Decidable (turnClose z J v c) :=
  by unfold turnClose; infer_instance
def turnCrowd (z : ℚ) (J T A : ℕ) (v : ℕ) : ℚ :=
  ∑ c ∈ turnTags T A, if turnClose z J v c then (1:ℚ) else 0

theorem turn_crowd_nonneg (z : ℚ) (J T A v : ℕ) : 0 ≤ turnCrowd z J T A v :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem turn_short_covered {z : ℚ} {J T A v : ℕ} (hj : 0 < J)
    (hm : T*|turnSlope z v| + (1:ℚ) ≤ A)
    (u : ℚ) (hd : u.den ≤ T) (he : |u.den*turnSlope z v-u.num| ≤ 1/(J:ℚ)) :
    1 ≤ turnCrowd z J T A v := by
  have h1 : |(u.num:ℚ)| ≤ A := by
    have h2 := abs_sub (u.den*turnSlope z v) (u.den*turnSlope z v-u.num)
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg u.den : (0:ℚ)≤u.den)] at h2
    have hJ : 1/(J:ℚ) ≤ 1 := (div_le_self (by norm_num) (by exact_mod_cast hj))
    have h3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (u.den:ℚ) ≤ T)
      (abs_nonneg (turnSlope z v))
    linarith only [h2,h3,hJ,he,hm]
  have hc : (u.den,u.num) ∈ turnTags T A := Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨u.den_pos,hd⟩,Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (abs_le.mp h1).1,by exact_mod_cast (abs_le.mp h1).2⟩⟩
  have ht := Finset.single_le_sum (s:=turnTags T A)
    (f:=fun c => if turnClose z J v c then (1:ℚ) else 0)
    (fun _ _ => by split <;> norm_num) hc
  rw [ite_eq_left (show turnClose z J v (u.den,u.num) from he)] at ht
  exact ht

theorem turn_unit_error (z : ℚ) (v : ℕ) : |turnPhase z v| ≤ 1 := by
  rw [turnPhase,abs_le]
  constructor <;> linarith only [Int.fract_nonneg (z/v),Int.fract_lt_one (z/v)]

theorem turn_cover_step {z η : ℚ} {J T A v : ℕ}
    (hj : 0 < J) (ht : 0 < T) (hv : 0 < v) (hz : 0 ≤ z)
    (hm : T*|turnSlope z v| + (1:ℚ) ≤ A)
    (hη : 1/(T:ℚ)+2*(z*J*J/((v:ℚ)*v*v)+1/J) ≤ η) :
    ∃ t : ℕ, 0 < t ∧ t ≤ J ∧
      |∑ i ∈ Finset.range t, turnPhase z (v+i)| ≤
        t*η + ∑ i ∈ Finset.range t, turnCrowd z J T A (v+i) := by
  obtain ⟨u,hd,he⟩ := turn_reduced_return hj (turnSlope z v)
  by_cases h : u.den ≤ T
  · refine ⟨1,Nat.one_pos,hj,?_⟩
    have hp : 0 ≤ η := le_trans (by positivity) hη
    simpa using (turn_unit_error z v).trans
      ((turn_short_covered hj hm u h he).trans (le_add_of_nonneg_left hp))
  refine ⟨u.den,u.den_pos,hd,?_⟩
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => turn_crowd_nonneg _ _ _ _ _)
  refine (turn_block hv hz hj hd he).trans ?_
  have hb : 1 ≤ (u.den:ℚ)*(1/T) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast le_of_not_ge h
  linarith only [hb,mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg u.den)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
