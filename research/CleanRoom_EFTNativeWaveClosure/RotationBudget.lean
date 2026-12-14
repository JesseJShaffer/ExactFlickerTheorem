module

public import RotationBinary

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_growth {t : ℕ} (ht : 80000 ≤ t) : 7800000*t ≤ 2^t := by
  have he : 32 ≤ t := by linarith
  clear ht
  induction t,he using Nat.le_induction with
  | base => norm_num
  | succ t h ih =>
    rw [pow_succ]
    linarith only [h,ih]

theorem turn_octave_price {N D t b : ℕ} (ht : 80000 ≤ t) (hd : D = 2^t)
    (hn : 0 < N) {h : ℚ} (h0 : 0 ≤ h)
    (hh : h ≤ (b+1:ℚ)*slotCenter N 2) (hu : slotH N ≤ 65*t*slotCenter N 2) :
    (N*h/(slotH D)^2 + 60*N/(D:ℚ))*slotH N ≤
      (65*(b+1:ℚ)/t+1/2000)*N := by
  have ht' : 0 < (t:ℚ) := by exact_mod_cast (show 0 < t by linarith)
  have hd' : 0 < (D:ℚ) := by rw [hd]; positivity
  have hc := cube_octave_range hn
  have hc' : 0 < slotCenter N 2 := by linarith only [hc.1]
  have hl : t*slotCenter N 2 ≤ slotH D := by rw [hd]; exact cube_center_octaves hn _
  have hk : 0 < slotH D := lt_of_lt_of_le (by positivity) hl
  have hmain : N*h/(slotH D)^2*(65*t*slotCenter N 2) ≤ 65*(b+1:ℚ)/t*N := by
    refine le_trans (b:=N*((b+1:ℚ)*slotCenter N 2)/(t*slotCenter N 2)^2*(65*t*slotCenter N 2))
      (by gcongr) ?_
    field_simp
    exact le_rfl
  have he : 60*N/(D:ℚ)*(65*t*slotCenter N 2) ≤ (1:ℚ)/2000*N := by
    have hs : 7800000*(t:ℚ) ≤ D := by rw [hd]; exact_mod_cast turn_growth ht
    have hs' := (mul_le_mul_of_nonneg_left hc.2 ht'.le).trans_eq (mul_one _)
    field_simp
    linarith only [hs,hs']
  refine (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ N*h/(slotH D)^2 + 60*N/(D:ℚ))).trans ?_
  rw [add_mul,add_mul (65*_/_)]
  exact add_le_add hmain he

theorem turn_clip_bound {N b L : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hb : b < turnIndex N) (hl : N*N ≤ L) (hu : L+N ≤ 2*(N*N)) :
    (∑ x ∈ Finset.Ioc L (L+N),turnPrice N (N/2^b) x) ≤
      (65*(b+1:ℚ)/turnIndex N+1/2000)*N := by
  obtain ⟨ht,hs,he⟩ := turn_index_bounds hn
  obtain ⟨h1,h2,h3,h4⟩ := turn_binary_range ht hs hb
  have hp := lt_of_lt_of_le (by positivity) hs
  exact (turn_price (Nat.one_le_pow _ _ (show 0<2 by norm_num)) hs h2 h3 h1 hl hu).trans
    (turn_octave_price ht rfl hp (sub_nonneg.mpr (slotH_mono h3)) h4 (turn_H_upper ht hs he))

def turnWidth (N : ℕ) := turnIndex N / 10000

theorem turn_fixed_clip {N i : ℕ} (hn : 5757600 ≤ Nat.log 2 N) (hi : i ∈ Finset.range N) :
    (∑ j ∈ Finset.range N,turnPrice N (N/2^turnWidth N) (N*N+i+j+1)) ≤ 8/1000*(N:ℚ) := by
  have ht := (turn_index_bounds hn).1
  have hm : 10000*turnWidth N ≤ turnIndex N := Nat.mul_div_le _ _
  have hb : turnWidth N < turnIndex N := by linarith
  have hi' := Finset.mem_range.mp hi
  have he : N*N+i+N ≤ 2*(N*N) := by nlinarith
  rw [slot_rank_translate]
  refine (turn_clip_bound hn hb (Nat.le_add_right _ _) he).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
  have hd : 80000 ≤ (turnIndex N:ℚ) := by exact_mod_cast ht
  have hu : 10000*(turnWidth N:ℚ) ≤ turnIndex N := by exact_mod_cast hm
  rw [← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < (turnIndex N:ℚ))]
  linarith only [hd,hu]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
