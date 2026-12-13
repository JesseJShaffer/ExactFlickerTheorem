module

public import PackedSquarePotential

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedPotential (j : ℕ) : ℚ := 4*repPotential (max 1 j)/3

theorem packed_level {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) (j : ℕ) :
    (∑ x ∈ (repShell N).filter (fun x => x.primeFactors.card=j),
      (repFlex N x+packedExtra x)) ≤ (packedPotential j-packedPotential (j+1))*N := by
  cases j with
  | zero =>
    have hn' : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h|h
      · rw [h,Nat.log_zero_right] at hn
        norm_num at hn
      exact h
    have he : (repShell N).filter (fun x => x.primeFactors.card=0) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hx
      have hl : 1 < x := lt_of_le_of_lt (Nat.mul_pos hn' hn') (Finset.mem_Ioc.mp hx).1
      have hm := Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hl.ne',Nat.minFac_dvd x,(Nat.zero_lt_of_lt hl).ne'⟩
      exact (Finset.card_pos.mpr (show x.primeFactors.Nonempty from ⟨_,hm⟩)).ne' hc
    rw [he,Finset.sum_empty]
    simp [packedPotential]
  | succ j =>
    rw [Finset.sum_add_distrib,packedPotential,packedPotential,max_eq_right (Nat.succ_pos j),
      max_eq_right (Nat.succ_pos (j+1))]
    linarith only [rep_flex_level hn (j+1),packed_extra_level hn (j+1)]

theorem packed_square_total {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    1000*(∑ x ∈ repShell N,(repFlex N x+packedExtra x)) ≤ 3*N := by
  let g (x : ℕ) := x.primeFactors.card
  obtain ⟨m,hm⟩ := ((repShell N).image g).exists_nat_subset_range
  have hg : ∀ x ∈ repShell N, g x ∈ Finset.range m := fun x h => hm (Finset.mem_image_of_mem g h)
  have h := Finset.sum_le_sum (s:=Finset.range m) (fun j _ => packed_level hn j)
  rw [Finset.sum_fiberwise_of_maps_to hg,← Finset.sum_mul,Finset.sum_range_sub'] at h
  have hu : packedPotential 0 ≤ 3/1000 := by norm_num [packedPotential,repPotential]
  have hh : 0 ≤ packedPotential m := by unfold packedPotential repPotential; positivity
  linarith only [h,mul_le_mul_of_nonneg_right ((sub_le_self _ hh).trans hu) (Nat.cast_nonneg N)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
