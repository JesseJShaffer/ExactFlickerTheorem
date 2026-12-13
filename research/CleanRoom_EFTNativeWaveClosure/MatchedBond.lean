module

public import LiftedFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_origin {N q : ℕ} (hq : 0 < q) (h : q ≤ N) :
    ((q:ℚ)-1)/q ≤ slotBond N q 1 := by
  have hb := slot_bond_mono hq hq (show 0 < 1 by norm_num) h
  rw [slotBond, mul_one,lifted_self hq,sub_zero,lifted_slot_one hq] at hb
  have hw := (slotH_window (show 0<1 by norm_num) (show 1 ≤ q from hq)).1
  norm_num [show slotH 1=1 by norm_num [slotH]] at hw
  exact hw.trans hb

/-- The bond has grown past its initial value after the first full doubling. -/
theorem matched_gain {h r : ℕ} (hr : 2 ≤ r) (hc : 2*r ≤ h) :
    slotG r 1 + 1/12 ≤ slotG h 1 - slotG h r := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < 2*r := by positivity
  have hv := slot_bond_mono h1 h0 (show 0<1 by norm_num) hc
  have hm := slotH_dilate (by norm_num : 0<2) (by norm_num : 0<2) hr
  have hs : slotH 2 = 3/2 := by
    rw [show 2=1+1 by rfl,slotH_step]
    norm_num [slotH]
  have h4 : slotH (2*2) = 25/12 := by
    rw [show 2*2=2+1+1 by rfl,slotH_step,slotH_step,hs]
    norm_num
  have he : slotG (2*r) r = slotG 2 1 := by
    simpa only [mul_one,one_mul,mul_comm r] using slotG_scale 2 1 h0
  rw [slotBond,slotBond,mul_one,lifted_slot_one h1,he,
    lifted_slot_one (by norm_num : 0<2)] at hv
  rw [lifted_slot_one h0]
  linarith only [hv,hm,hs,h4]

theorem matched_drop {h a b : ℕ} (hh : 0<h) (ha : 0<a) (hb : 0<b)
    (he : a ≤ b) : slotG h b ≤ slotG h a := by
  have hv := (dual_scale_mono (Nat.mul_pos ha hh) (Nat.mul_pos ha hb)
    (Nat.mul_le_mul_right h he)).1
  rw [slotG_scale h b ha,mul_comm a b,slotG_scale h a hb] at hv
  exact hv

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
