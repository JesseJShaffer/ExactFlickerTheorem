module

public import MatchedMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_mask_count {a N p : ℕ} (ha : 1350000 ≤ a)
    (hs : 2^(4*a+128) ≤ N) (hp : p ∈ rungPrimes (2^32)) (L : ℕ) :
    320000*(((Finset.Ioc L (L+N)).filter (matchedMask (2^a) p)).card:ℚ)
      ≤ (N:ℚ)/((p:ℚ)*p) := by
  let D := (2:ℕ)^a
  have hd : 0 < D := by unfold D; positivity
  have h1 := (Finset.mem_filter.mp hp).2.pos
  have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hm := harmonic_mask_clip L N (Nat.mul_pos h1 h1) hd
    (show rungPrimes D \ {p} ⊆ rungPrimes D from Finset.sdiff_subset)
  rw [Nat.cast_mul] at hm
  have hv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (N:ℚ)/((p:ℚ)*p))
    (by norm_num : (0:ℚ)<337500) (matched_punctured ha p)
  have hb := (Nat.cast_le (α:=ℚ)).mpr (matched_mask_image h1 N L D)
  have he : (p:ℚ)*p ≤ 2^64 := by
    exact_mod_cast (Nat.mul_le_mul h2 h2).trans (by norm_num : (2:ℕ)^32*2^32 ≤ 2^64)
  have hg : 2^64*(D:ℚ)^4 ≤ N/((p:ℚ)*p) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2^64*(D:ℚ)^4)).trans ?_
    rw [show 2^64*(D:ℚ)^4*2^64 = 2^128*(D:ℚ)^4 by ring]
    exact (matched_size hs).2.2
  unfold D at *
  linarith only [hb,hm,hv,hg,show 0 ≤ (D:ℚ)^4 by positivity]

theorem matched_power_clip {a N : ℕ} (ha : 1350000 ≤ a)
    (hs : 2^(4*a+128) ≤ N) (L : ℕ) :
    320000*(∑ x ∈ Finset.Ioc L (L+N),matchedPower (2^a) x) ≤ 2*N := by
  unfold matchedPower
  rw [Finset.sum_comm,Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cube_repeat_mass
    (show 1 ≤ (2:ℕ)^32 by norm_num)) (Nat.cast_nonneg (α:=ℚ) N))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  have h0 : (2:ℚ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hp' : (0:ℚ) < p := by linarith
  have hh : 0 ≤ slotH p := Finset.sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right (matched_mask_count ha hs hp L) hh).trans ?_
  have hc : (0:ℚ) < p-1 := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (N:ℚ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) hp'.le)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
