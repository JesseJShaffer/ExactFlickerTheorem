module

public import MatchedBond

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_height {h : ℕ} (hh : 2^84 ≤ h) : 40 ≤ slotG h 1 := by
  have h0 : 0 < h := lt_of_lt_of_le (by norm_num) hh
  rw [lifted_slot_one h0]
  have hp := (cube_center_octaves h0 84).trans (slotH_mono hh)
  norm_num at hp
  linarith only [hp,(cube_octave_range h0).1]

theorem matched_label {h r : ℕ} (hr : 0 < r) (hh : r ≤ h) (hy : h ≤ 4096*r) :
    (h:ℚ)*slotG h r ≤ 13*(h-(r:ℚ)) := by
  have h0 := hr.trans_le hh
  have hm : h/r ≤ 4096 := (Nat.div_le_div_right hy).trans_eq (Nat.mul_div_cancel _ hr)
  have he := dual_H_octaves (show 0<1 by norm_num) 12
  norm_num [show slotH 1 = 1 by norm_num [slotH]] at he
  have ha : slotH (h/r) ≤ 13 := by linarith only [slotH_mono hm,he]
  have hb : slotH (h/r) ≤ (↑(h/r):ℚ) := by
    have hu : 1 ≤ h/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
    have h1 := (slotH_window (by norm_num : 0 < 1) hu).2
    norm_num [show slotH 1 = 1 by norm_num [slotH]] at h1
    linarith only [h1]
  have h2 : (r:ℚ) ≤ h := by exact_mod_cast hh
  rw [slotG,mul_sub,mul_div_cancel₀ _ (by positivity : (h:ℚ)≠0)]
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℚ) r)]

theorem matched_short {h r : ℕ} (hr : 0 < r) (hy : 4096*r ≤ h) :
    72*(r:ℚ)*slotG h r ≤ (h:ℚ)-r := by
  have hm := (Nat.le_div_iff_mul_le hr).mpr hy
  have he := dual_H_octaves (show 0<1 by norm_num) 7
  norm_num [show slotH 1 = 1 by norm_num [slotH]] at he
  have hw := (slotH_window (show 0<128 by norm_num)
    (show 128 ≤ h/r by linarith)).2
  have ha : slotG h r ≤ 8 + (↑(h/r):ℚ)/128 := by
    rw [slotG]
    norm_num at hw
    linarith only [he,hw,(by positivity : 0 ≤ (↑(h/r):ℚ)*r/h)]
  have h1 : (r:ℚ)*↑(h/r) ≤ h := by exact_mod_cast Nat.mul_div_le h r
  have h2 : 4096*(r:ℚ) ≤ h := by exact_mod_cast hy
  linarith only [h1,h2,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℚ) r)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
