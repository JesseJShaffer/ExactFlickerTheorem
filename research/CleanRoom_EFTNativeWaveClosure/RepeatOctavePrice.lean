module

public import RepeatRankPartition

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem rep_cut_exists (J : ℕ) :
    2400*(2:ℕ)^J*((2*J+20)+3) ≤ 2^(2*J+20) := by
  have h : 2400*((2*J+20)+3) ≤ 2^J*2^20 := by
    have he : J+1 ≤ 2^J := Nat.lt_two_pow_self
    linarith only [he,Nat.zero_le J]
  rw [two_mul J,pow_add,pow_add]
  linarith only [Nat.mul_le_mul_left (2^J) h]

theorem rep_octave_onset {N J a : ℕ} (ha : 1 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N) : (2^a)^3 ≤ N := by
  have h1 : 0 < 2*2^J*2^(J-3) := by positivity
  have h2 : a ≤ slotReserve J (1600*a) := by
    unfold slotReserve
    exact (show a ≤ 1600*a by linarith).trans (Nat.le_mul_of_pos_left _ h1)
  have h3 : a ≤ slotOctave J (1600*a) := by
    unfold slotOctave
    exact (h2.trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) _)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show a*3 ≤ 5*slotOctave J (1600*a)
    by linarith only [h3,ha])).trans hs

theorem rep_base_clip {N a J : ℕ} (hs : 2^(5*slotOctave J (1600*a)) ≤ N) (L : ℕ) :
    200*(∑ j ∈ Finset.range N,repBase J a (L+j+1)) ≤ N := by
  have he := slot_reserve_clip hs L
  rw [slot_rank_translate,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) he
  intro x _
  unfold repBase
  split
  · have ht : (2:ℚ)^J ≤ (2:ℚ)^(J-3)*8 := by
      rw [show (8:ℚ) = 2^3 by norm_num,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by rcases le_total J 3 with h|h <;> [linarith; rw [Nat.sub_add_cancel h]])
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg a)]
  rw [mul_zero]

theorem rep_top_clip {N J a i : ℕ} (hs : (2^a)^3 ≤ N) (hi : i ∈ Finset.range N)
    (ha : 2400*2^J*(a+3) ≤ (2:ℕ)^a) :
    200*((2:ℚ)^J*∑ j ∈ Finset.range N,repHeight N a (N*N+i+j+1)) ≤ N := by
  have ht := rep_height_clip hs hi
  have hc : 2400*(2:ℚ)^J*(a+3) ≤ 2^a := by exact_mod_cast ha
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^a by positivity)
  linarith only [mul_le_mul_of_nonneg_left ht (show (0:ℚ) ≤ 200*2^J by positivity),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
