module

public import RotationTerminal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def turnIndex (N : ℕ) := Nat.log 2 N / 64

theorem turn_index_bounds {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    80000 ≤ turnIndex N ∧ (2^turnIndex N)^64 ≤ N ∧
    N < 2^(64*(turnIndex N+1)) := by
  have hp : N ≠ 0 := by
    intro he
    rw [he,Nat.log_zero_right] at hn
    linarith
  have ht : 80000 ≤ turnIndex N :=
    (Nat.le_div_iff_mul_le (by norm_num : 0<64)).mpr (by linarith)
  refine ⟨ht,?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (show 0<2 by norm_num)
      (Nat.div_mul_le_self _ 64)).trans (Nat.pow_log_le_self 2 hp)
  · have he := Nat.lt_div_mul_add (a:=Nat.log 2 N) (show 0<64 by norm_num)
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by unfold turnIndex; linarith only [he]))

theorem turn_H_gap {N Y : ℕ} (hy : 1 ≤ Y) (a : ℕ)
    (hu : 2^a*Y ≤ N*N) :
    slotH (2^a*Y) - slotH Y ≤ a*slotCenter N 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc] at hu ⊢
    have hh := (Nat.le_mul_of_pos_left _ (show 0<2 by norm_num)).trans hu
    have hh' := ih hh
    have hp : 0 < Y := hy
    have h := slotH_dilate (show 0<2 by norm_num) (by positivity) hh
    rw [← mul_assoc 2 N] at h
    rw [Nat.cast_add,Nat.cast_one]
    unfold slotCenter at *
    linarith only [h,hh']

theorem turn_binary_range {N t b : ℕ} (ht : 80000 ≤ t)
    (hn : (2^t)^64 ≤ N) (hb : b < t) :
    let Y := N/2^b
    2^t ≤ Y ∧ N ≤ Y*2^t ∧ Y ≤ N ∧
    slotH N - slotH Y ≤ (b+1:ℚ)*slotCenter N 2 := by
  intro Y
  have hp : 0 < (2:ℕ)^b := by positivity
  have h1 : 2^t ≤ Y := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [← pow_add]
    rw [← pow_mul] at hn
    exact (Nat.pow_le_pow_right (by norm_num) (by linarith : t+b ≤ t*64)).trans hn
  have h2 : 1 ≤ Y := (Nat.one_le_pow t _ (by norm_num : 0<2)).trans h1
  have h3 : N ≤ 2^(b+1)*Y := by
    have hh := Nat.lt_mul_div_succ N hp
    change N < 2^b*(Y+1) at hh
    rw [pow_succ,mul_assoc]
    exact hh.le.trans (Nat.mul_le_mul_left _ (by linarith))
  have h4 : 2^(b+1)*Y ≤ N*N := by
    have hh : 2^b*Y ≤ N := Nat.mul_div_le _ _
    have hh2 : 2 ≤ N := (Nat.le_self_pow (by linarith : t ≠ 0) 2).trans
      (h1.trans (Nat.div_le_self _ _))
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul hh2 hh
  refine ⟨h1,h3.trans ?_,Nat.div_le_self _ _,?_⟩
  · rw [mul_comm Y]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hb)
  · have hg := turn_H_gap h2 _ h4
    rw [Nat.cast_add,Nat.cast_one] at hg
    exact (sub_le_sub (slotH_mono h3) le_rfl).trans hg

theorem turn_H_upper {N t : ℕ} (ht : 80000 ≤ t)
    (hn : (2^t)^64 ≤ N) (hu : N < 2^(64*(t+1))) :
    slotH N ≤ 65*t*slotCenter N 2 := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hd : 2^(64*(t+1)) ≤ N*N := by
    refine le_trans ?_ (Nat.mul_le_mul hn hn)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hm := (slotH_mono hu.le).trans (cube_H_octaves hn' hd)
  have he := (cube_octave_range hn').1
  have ht' : (80000:ℚ) ≤ t := by exact_mod_cast ht
  push_cast at hm
  linarith only [hm,he,mul_le_mul_of_nonneg_right ht' (by linarith only [he] :
    0 ≤ slotCenter N 2)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
