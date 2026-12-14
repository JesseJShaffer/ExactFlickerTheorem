module

public import PackedOuterRead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem packed_outer_budget {N L M : ℕ} (hm : 0 < M) (hn : 2 ≤ N)
    (hl : N*N ≤ L) (hh : L+N ≤ N*N+2*N) :
    (∑ x ∈ Finset.Ioc L (L+N),packedOuterCharge N x) ≤
      (N.factorial:ℚ)*(2*↑(N/M)*N + ((packedPrimes N M).card:ℚ)*(M*N)) := by
  have he := Finset.sum_le_sum (s:=Finset.Ioc L (L+N)) (fun x h =>
    packed_outer_bound hm hn (hl.trans_lt (Finset.mem_Ioc.mp h).1)
      (show x < (N+1)*(N+1) by linarith [(Finset.mem_Ioc.mp h).2]))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add
    (packed_small_labels L N _ (Nat.div_le_self _ _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (packed_near_count N L M))
      (by positivity))) (Nat.cast_nonneg _))

theorem packed_scale {J a : ℕ} (hj : 3 ≤ J) (ha : 2*J+17 ≤ a) :
    1000000000000 ≤ slotOctave J (1600*a) := by
  have hm : 8 ≤ 2^J := (show 8=(2:ℕ)^3 by norm_num).le.trans
    (Nat.pow_le_pow_right (by norm_num) hj)
  have ht : 588800 ≤ slotReserve J (1600*a) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (show 0 < (2:ℕ)^(J-3) by positivity))
      (Nat.mul_le_mul_left 1600 (show 23 ≤ a by linarith))
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (Nat.pow_le_pow_left ht 2))
  norm_num

theorem packed_outer_clip {N i J a : ℕ} (hn : 2 ≤ N) (hi : i ∈ Finset.range N)
    (hj : 3 ≤ J) (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N) :
    10000*(∑ j ∈ Finset.range N, packedOuterCharge N (N*N+i+j+1)) ≤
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
  have hg := packed_outer_budget (M:=4096) (by norm_num) hn (Nat.le_add_right (N*N) i)
    (by linarith [Finset.mem_range.mp hi])
  push_cast at hg
  linarith only [hg,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) N.factorial)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
