module

public import DualShared

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem dual_outer_budget {N L M : ℕ} :
    (∑ x ∈ Finset.Ioc L (L+N),dualOuter N M x) ≤
      (N.factorial:ℚ)*(2*↑(N/M)*N + ((packedPrimes N M).card:ℚ)*(M*N)) := by
  unfold dualOuter
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (packed_small_labels L N _ (Nat.div_le_self _ _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (packed_near_count N L M))
      (by positivity))) (Nat.cast_nonneg _)

theorem dual_outer_clip {N i J a : ℕ} 
    (hj : 3 ≤ J) (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N) :
    10000*(∑ j ∈ Finset.range N, dualOuter N 4096 (N*N+i+j+1)) ≤
      6*((N.factorial:ℚ)*N*N) := by
  have hm := packed_prime_count hs 4096
  have hb : (1000000000000:ℚ) ≤ slotOctave J (1600*a) := by exact_mod_cast packed_scale hj ha
  have he : ((packedPrimes N 4096).card:ℚ)*500000000000 ≤ 8193*N := by
    linarith only [hm,mul_le_mul_of_nonneg_left hb
      (Nat.cast_nonneg (α:=ℚ) (packedPrimes N 4096).card),Nat.cast_nonneg (α:=ℚ) (packedPrimes N 4096).card]
  have hd : (↑(N/4096):ℚ)*4096 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 4096
  have h : 10000*(2*↑(N/4096)*(N:ℚ)+((packedPrimes N 4096).card:ℚ)*(4096*N)) ≤ 6*(N:ℚ)*N := by
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) N),
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℚ) N),sq_nonneg (N:ℚ)]
  rw [slot_rank_translate]
  have hg := dual_outer_budget (L:=N*N+i) (N:=N) (M:=4096)
  push_cast at hg
  linarith only [hg,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) N.factorial)]



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
