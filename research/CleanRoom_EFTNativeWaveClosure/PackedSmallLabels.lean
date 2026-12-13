module

public import PackedCenteredRead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem packed_sum_pos (N x : ℕ) : 0 ≤ packedSum N x :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem packed_small_labels (L N D : ℕ) (hD : D ≤ N) :
    (∑ x ∈ Finset.Ioc L (L+N),packedSum D x) ≤ 2*(D:ℚ)*N := by
  unfold packedSum packedLabels
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have h : (∑ _d ∈ Finset.Icc 1 D,2*(N:ℚ))=2*(D:ℚ)*N := by
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    ring
  rw [← h]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  obtain ⟨hp,hq⟩ := Finset.mem_Icc.mp hd
  exact_mod_cast (packed_pulse_count L N hp).le.trans (show N+d ≤ 2*N by linarith)

theorem packed_label_length {M N u : ℕ} (hM : 0 < M) (hu : 0 < u) (hn : u ≤ N) :
    ((packedLabels N u).filter fun d => N/M < d).card ≤ M := by
  have he : ((packedLabels N u).filter fun d => N/M < d).card ≤ (Finset.Icc 1 M).card := by
    refine Finset.card_le_card_of_injOn (fun d => u/d) ?_ ?_
    · intro d hd
      obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hd
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hm
      have hp := (Finset.mem_Icc.mp ha).1
      have hh : u < M*d := by
        rw [mul_comm]
        exact hn.trans_lt ((Nat.div_lt_iff_lt_mul hM).mp hg)
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu hb) hp,
        ((Nat.div_lt_iff_lt_mul hp).mpr hh).le⟩
    intro d hd e heq h
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp heq).1).2
    have hpos := Nat.div_pos (Nat.le_of_dvd hu ha)
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    apply Nat.eq_of_mul_eq_mul_left hpos
    change u/d=u/e at h
    rw [Nat.div_mul_cancel ha,h,Nat.div_mul_cancel hb]
  simpa using he

theorem packed_split {M N u x : ℕ} (hM : 0 < M) (hu : 0 < u) (hn : u ≤ N) (hx : u ∣ x) :
    packedSum N u ≤ packedSum (N/M) x + (if N/M < u then (M:ℚ)*N else 0) := by
  have hsub : (packedLabels N u).filter (fun d => ¬N/M < d) ⊆ packedLabels (N/M) x := by
    intro d hd
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1,le_of_not_gt k⟩,
      h2.trans hx⟩
  unfold packedSum
  rw [← Finset.sum_filter_add_sum_filter_not (packedLabels N u) (fun d => N/M < d),add_comm]
  apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
  split
  · refine le_trans (Finset.sum_le_sum (g:=fun _ => (N:ℚ)) (fun d hd =>
      Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2)) ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (packed_label_length hM hu hn)) (Nat.cast_nonneg _)
  · rename_i h
    refine le_of_eq (Finset.sum_eq_zero fun d hd => ?_)
    obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hd
    exact (h (hg.trans_le (Nat.le_of_dvd hu (Finset.mem_filter.mp hd).2))).elim


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
