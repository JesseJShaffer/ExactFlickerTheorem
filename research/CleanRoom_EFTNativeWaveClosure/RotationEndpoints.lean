module

public import RotationCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_endpoint {D N d e Y Z : ℕ} (hD : 1 ≤ D) (hN : D^64 ≤ N)
    (hd : 1 ≤ d) (he : 1 ≤ e) (h1 : d ≤ D^2) (h2 : e ≤ D^2)
    (hY : N ≤ Y*D) (hl : N*N ≤ Z) (hu : Z ≤ 2*(N*N)) :
    |∑ v ∈ Finset.Ioc (Y/d) (N/d), turnPhase ((Z:ℚ)/(d*e:ℚ)) v| ≤
      29*N/(D:ℚ)^5 := by
  have hd0 : 0 < D := hD
  have hp : 0 < d := hd
  have ht : 0 < e := he
  have hm : N ≤ (Y/d+1)*D^3 := by
    refine hY.trans ((Nat.mul_le_mul_right D (Nat.lt_mul_div_succ Y hp).le).trans ?_)
    rw [mul_comm d, mul_assoc, pow_succ D 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
  apply turn_interval hD hN _ (Nat.div_le_self _ _)
  · exact div_le_div₀ (Nat.cast_nonneg _) (by rw [pow_two]; exact_mod_cast hl) (by positivity)
      (by exact_mod_cast (Nat.mul_le_mul h1 h2).trans_eq (show D^2*D^2=D^4 by ring))
  · exact (div_le_self (Nat.cast_nonneg _)
      (by exact_mod_cast (Nat.mul_le_mul hd he : 1*1 ≤ d*e) : (1:ℚ) ≤ d*e)).trans
        (by rw [pow_two]; exact_mod_cast hu)
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hm)

theorem turn_floor (Z d e v : ℕ) :
    (↑(Z/(d*e*v)):ℚ) = (Z:ℚ)/(d*e)*(1/v)-1/2 - turnPhase ((Z:ℚ)/(d*e)) v := by
  have h : (↑(Z/(d*e*v)):ℚ) = ↑⌊(Z:ℚ)/(d*e)/v⌋ := by
    rw [show (Z:ℚ)/(d*e)/v=Z/↑(d*e*v) by push_cast; ring,
      Rat.floor_natCast_div_natCast,← Int.natCast_ediv,Int.cast_natCast]
  rw [h,turnPhase,Int.fract]
  ring

theorem turn_pair (L N d e Y : ℕ) (hy : Y ≤ N) :
    (nearSourceLiftedCount L (L+N) Y N d e:ℚ) =
      N/(d*e:ℚ)*(slotH (N/d) - slotH (Y/d)) +
      (∑ v ∈ Finset.Ioc (Y/d) (N/d), turnPhase ((L:ℚ)/(d*e:ℚ)) v) -
      ∑ v ∈ Finset.Ioc (Y/d) (N/d), turnPhase ((↑(L+N):ℚ)/(d*e:ℚ)) v := by
  have h : slotH (N/d) - slotH (Y/d) = ∑ v ∈ Finset.Ioc (Y/d) (N/d),1/(v:ℚ) := by
    have hle : Y/d ≤ N/d := Nat.div_le_div_right hy
    have hi : Finset.Icc 1 (N/d) = Finset.Icc 1 (Y/d) ∪ Finset.Ioc (Y/d) (N/d) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
      exact ⟨fun ha => (le_or_gt i (Y/d)).imp (fun hh => ⟨ha.1,hh⟩) (fun hh => ⟨hh,ha.2⟩),
        fun ha => ha.elim (fun hh => ⟨hh.1,hh.2.trans hle⟩) (fun hh =>
          ⟨lt_of_le_of_lt (Nat.zero_le _) hh.1,hh.2⟩)⟩
    have hd : Disjoint (Finset.Icc 1 (Y/d)) (Finset.Ioc (Y/d) (N/d)) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_Ioc.mp h').1.not_ge (Finset.mem_Icc.mp h).2
    unfold slotH
    rw [hi,Finset.sum_union hd,add_sub_cancel_left]
  rw [nearSourceLiftedCount,Nat.cast_sum,h,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _)),turn_floor,turn_floor,
    Nat.cast_add]
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
