module

public import MatchedWindow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_once {N s : ℕ} (hs : 0 < s) (L : ℕ) :
    ((Finset.Ioc L (L+N)).filter (matchedHit N s)).card ≤ (matchedPrimes N s).card := by
  have hi : (Finset.Ioc L (L+N)).filter (matchedHit N s) ⊆
      (matchedPrimes N s).biUnion (fun p => (Finset.Ioc L (L+N)).filter fun x => p ∣ x) := by
    intro x hx
    obtain ⟨hx,p,hp,hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,hd⟩⟩
  refine ((Finset.card_le_card hi).trans Finset.card_biUnion_le).trans ?_
  refine le_trans (Finset.sum_le_sum (fun p hp =>
    packed_once ((Nat.le_mul_of_pos_left N hs).trans_lt
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1) L)) ?_
  simp

theorem matched_one_band {N a : ℕ} (ha : 1350000 ≤ a) (hs : 2^(4*a+128) ≤ N)
    (j L : ℕ) :
    (∑ x ∈ Finset.Ioc L (L+N), if matchedHit N (2^j) x then
      101*(N:ℚ)/(100*(2:ℚ)^j) else 0) ≤ 101*(N:ℚ)^2/130000000 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h := matched_prime_count ha hs (by positivity : 0 < (2:ℕ)^j)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  have he := Nat.cast_le (α:=ℚ) |>.mpr (matched_once (by positivity : 0 < (2:ℕ)^j) (N:=N) L)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) N),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) N)]

theorem matched_outer_clip {N a : ℕ} (ha : 1350000 ≤ a) (hs : 2^(4*a+128) ≤ N)
    (L : ℕ) :
    1000000*(∑ x ∈ Finset.Ioc L (L+N),matchedOuter N x) ≤ 256*(N:ℚ)^2 := by
  have ht := Finset.sum_le_sum (s:=Finset.range 17) (fun j _ => matched_one_band ha hs j L)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_comm] at ht
  have hm := packed_small_labels L N _ (Nat.div_le_self N (2^16))
  have hu : (↑(N/2^16:ℕ):ℚ)*(2:ℚ)^16 ≤ N := by exact_mod_cast Nat.div_mul_le_self N (2^16)
  unfold matchedOuter matchedBands
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  norm_num at ht
  linarith only [ht,hm,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℚ) N),sq_nonneg (N:ℚ)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
