module

public import PackedScope

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem packed_clip {N J a i : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hj : 3 ≤ J) (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hi : i ∈ Finset.range N) :
    10000*(∑ j ∈ Finset.range N,packedPaid N J a (N*N+i+j+1)) ≤
      86*((↑N.factorial:ℚ)*N*N) := by
  have hp := lt_of_lt_of_le (by positivity) hs
  have he := Finset.sum_le_sum (s:=Finset.range N) (fun j h =>
    packed_paid_bound hp ha (tapered_frame_address hi h).1 (tapered_frame_address hi h).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at he
  have hc : 1000*(∑ j ∈ Finset.range N,(repFlex N (N*N+i+j+1)+packedExtra (N*N+i+j+1))) ≤ 3*N := by
    rw [slot_rank_translate (N*N+i) N (fun x => repFlex N x+packedExtra x)]
    have hsub : Finset.Ioc (N*N+i) (N*N+i+N) ⊆ repShell N := by
      intro x hx
      have h := Finset.mem_Ioc.mp hx
      exact Finset.mem_Ioc.mpr ⟨(Nat.le_add_right _ _).trans_lt h.1,
        h.2.trans (by linarith [Finset.mem_range.mp hi])⟩
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => add_nonneg (rep_flex_nonneg N x) (packed_extra_nonneg x)))
      (by norm_num : (0:ℚ) ≤ 1000)).trans (packed_square_total hn)
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  have ht : 2 ≤ N := by
    apply le_trans _ hs
    exact (show 2=(2:ℕ)^1 by norm_num).le.trans
      (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 5*slotOctave J (1600*a)
        by linarith [packed_scale hj ha]))
  linarith only [he,mul_le_mul_of_nonneg_left hc hz,packed_outer_clip ht hi hj ha hs,
    mul_le_mul_of_nonneg_left (rep_base_clip hs (N*N+i)) hz]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
