module

public import MatchedFour

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_complement {M N v : ℕ} (hM : 0 < M) (hv : 0 < v) (hn : v ≤ N) :
    (∑ d ∈ (packedLabels N v).filter (fun d => N/M < d),(d:ℚ)) ≤ (v:ℚ)*slotH M := by
  let D := (packedLabels N v).filter (fun d => N/M < d)
  have hm (d : ℕ) (h : d ∈ D) : v/d ∈ Finset.Icc 1 M := by
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp h
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hd
    have hd' := (Finset.mem_Icc.mp hb).1
    have hh : v < M*d := by
      rw [mul_comm]
      exact hn.trans_lt ((Nat.div_lt_iff_lt_mul hM).mp hl)
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv he) hd',
      ((Nat.div_lt_iff_lt_mul hd').mpr hh).le⟩
  have hmul (d : ℕ) (h : d ∈ D) : v/d*d=v :=
    Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hi : Set.InjOn (fun d => v/d) (D : Set ℕ) := by
    intro d hd e he h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < v/d from (Finset.mem_Icc.mp (hm d hd)).1)
    change v/d = v/e at h
    rw [hmul d hd,h,hmul e he]
  have hsub : D.image (fun d => v/d) ⊆ Finset.Icc 1 M := by
    intro i h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    exact hm _ hd
  rw [slotH,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun i : ℕ => (v:ℚ)*(1/(i:ℚ))) (fun _ _ _ => by positivity))
  rw [Finset.sum_image hi]
  refine Finset.sum_le_sum fun d hd => ?_
  have hp : 0 < v/d := (Finset.mem_Icc.mp (hm d hd)).1
  rw [← mul_div_assoc,mul_one]
  exact le_of_eq ((eq_div_iff (by positivity : (↑(v/d):ℚ)≠0)).mpr
    (by rw [mul_comm]; exact_mod_cast hmul d hd))

theorem matched_split {M N v x : ℕ} (hM : 0 < M) (hv : 0 < v) (hn : v ≤ N) (hx : v ∣ x) :
    packedSum N v ≤ packedSum (N/M) x + (if N/M < v then (v:ℚ)*slotH M else 0) := by
  have hs : (packedLabels N v).filter (fun d => ¬N/M < d) ⊆ packedLabels (N/M) x := by
    intro d hd
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1,le_of_not_gt k⟩,
      h2.trans hx⟩
  unfold packedSum
  rw [← Finset.sum_filter_add_sum_filter_not (packedLabels N v) (fun d => N/M < d),add_comm]
  apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
  split
  · exact matched_complement hM hv hn
  rename_i h
  refine le_of_eq (Finset.sum_eq_zero fun d hd => ?_)
  obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hd
  exact (h (hg.trans_le (Nat.le_of_dvd hv (Finset.mem_filter.mp hd).2))).elim

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
