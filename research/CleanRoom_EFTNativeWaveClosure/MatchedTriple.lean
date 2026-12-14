module

public import MatchedSlope

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Two companion factors together cost at most the initial value at r. -/
theorem matched_companions {h r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hrh : r ≤ h) (hst : s ≤ t) (hp : h ≤ r*s) (hu : 2*h*h ≤ s*t*r) :
    slotG h s + slotG h t ≤ slotG r 1 := by
  have hh := hr.trans_le hrh
  by_cases he : t ≤ h
  · let A := h/s+1
    have hA : 0 < A := Nat.succ_pos _
    have hlo : h ≤ s*A := by
      unfold A
      rw [mul_add,mul_one,mul_comm s]
      exact (Nat.lt_div_mul_add hs).le
    have hhi : s*A ≤ 2*h := by
      unfold A
      rw [mul_add,mul_one]
      linarith only [Nat.mul_div_le h s,hst,he]
    have hmid : A*h ≤ t*r := by
      apply le_of_mul_le_mul_left _ hs
      rw [← mul_assoc,← mul_assoc]
      exact (Nat.mul_le_mul_right h hhi).trans hu
    exact (add_le_add (lifted_ratio_le hh hs hlo) le_rfl).trans
      ((lifted_product hA ht he).trans (lifted_ratio_le (Nat.mul_pos hA hh) ht hmid))
  rw [slotG_off (lt_of_not_ge he),add_zero]
  exact lifted_ratio_le hh hs (by rwa [mul_comm s])

theorem matched_slope {h r : ℕ} (hr : 2 ≤ r) (hrh : r ≤ h)
    (hh : 40 ≤ slotG h 1) {V : ℚ}
    (ha : slotG h 1 - 3*slotG h r ≤ V)
    (hb : slotG h 1 - slotG h r - slotG r 1 ≤ V) :
    (r:ℚ)*slotG h 1 + ((h:ℚ)-r)/24 ≤ (h:ℚ)*V := by
  have h1 : (r:ℚ) ≤ h := by exact_mod_cast hrh
  have hd := sub_nonneg.mpr h1
  have hr' : 0 < r := by linarith
  rcases le_total h (4096*r) with he|he
  · have hc := matched_label hr' hrh he
    linarith only [hc,hd,mul_le_mul_of_nonneg_left hh hd,
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℚ) h)]
  have hg : 1/12 ≤ V := by linarith only [hb,matched_gain hr (by linarith : 2*r ≤ h)]
  have hc := matched_short hr' he
  linarith only [hc,mul_le_mul_of_nonneg_left hg hd,
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℚ) r)]

theorem matched_three_labels {h r s t : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hst : s ≤ t) (hrh : r ≤ h) (hp : h ≤ r*s) (hu : 2*h*h ≤ s*t*r)
    (hh : 40 ≤ slotG h 1) :
    (r:ℚ)*slotG h 1 + ((h:ℚ)-r)/24 ≤
      (h:ℚ)*(slotG h 1 - slotG h r - slotG h s - slotG h t) := by
  have h1 : 0 < r := by linarith
  have h2 := h1.trans_le hrs
  apply matched_slope hr hrh hh
  · linarith only [matched_drop (h1.trans_le hrh) h1 h2 hrs,
      matched_drop (h1.trans_le hrh) h1 (h2.trans_le hst) (hrs.trans hst)]
  linarith only [matched_companions h1 h2 (h2.trans_le hst) hrh hst hp hu]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
