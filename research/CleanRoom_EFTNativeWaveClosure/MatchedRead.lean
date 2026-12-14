module

public import MatchedCredit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_read_two {h r s : ℕ} (hr : 2 ≤ r) (hrs : r < s)
    (hrh : r ≤ h) (ht : h ≤ s) (hh : 40 ≤ slotG h 1) :
    (r:ℚ)*slotG h 1 + ((h:ℚ)-r)/24 ≤
      (h:ℚ)*shadowDivisorWeight {r,s} (slotG h) := by
  have hp : 0 < r := by linarith
  have hs : slotG h s = 0 := by
    rcases ht.eq_or_lt with h'|h'
    · rw [← h',lifted_self (hp.trans_le hrh)]
    exact slotG_off h'
  have hv := dual_G_pos (N:=h) (Nat.mul_pos hp (hp.trans hrs))
  rw [shadow_divisor_weight_double_hit hrs.ne.symm,hs]
  apply matched_slope hr hrh hh
  · linarith only [hv,dual_G_pos (N:=h) hp]
  linarith only [hv,dual_G_pos (N:=r) (show 0<1 by norm_num)]

theorem matched_read_three {h r s t : ℕ} (hr : 2 ≤ r) (hrs : r < s)
    (hst : s < t) (hrh : r ≤ h) (hp : h ≤ r*s) (hu : 2*h*h ≤ s*t*r)
    (hh : 40 ≤ slotG h 1) :
    (r:ℚ)*slotG h 1 + ((h:ℚ)-r)/24 ≤
      (h:ℚ)*shadowDivisorWeight {r,s,t} (slotG h) := by
  have h1 : r ∉ ({s,t}:Finset ℕ) := by simp [hrs.ne,(hrs.trans hst).ne]
  have h2 : 0 < r := by linarith
  have h3 := h2.trans hrs
  have h4 := h3.trans hst
  have h5 : h < r*(s*t) := by rw [mul_comm r]; nlinarith
  refine (matched_three_labels hr hrs.le hst.le hrh hp hu hh).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [shadow_divisor_weight_pivot (Finset.mem_insert_self r {s,t}),Finset.erase_insert h1,
    shadow_divisor_weight_double_hit hst.ne.symm]
  simp only [mul_one,slotG_off h5]
  linarith only [dual_G_pos (N:=h) (Nat.mul_pos h2 h3),dual_G_pos (N:=h) (Nat.mul_pos h2 h4),
    dual_G_pos (N:=h) (Nat.mul_pos h3 h4)]

theorem matched_small_read {N q r s : ℕ} (hn : 0 < N) (hq : 0 < q) (hqr : q < r)
    (hrs : r < s) (hp : q*r ≤ N) :
    shadowDivisorWeight {q,r,s} (slotG N) ≤ ((q:ℚ)-1)*r/N := by
  have hr := hq.trans hqr
  have h1 : q ∉ ({r,s}:Finset ℕ) := by simp [hqr.ne,(hqr.trans hrs).ne]
  have he := (dual_bond_sides hn hq hr (hr.trans hrs)).1
  have hu := (slot_center_range hn hq (d:=1) (by norm_num)
    (by simpa using (Nat.le_mul_of_pos_right q hr).trans hp)).1
  have hv := (slot_center_range hn hq hr hp).2.2
  rw [shadow_divisor_weight_pivot (Finset.mem_insert_self q {r,s}),Finset.erase_insert h1,
    shadow_divisor_weight_pivot (Finset.mem_insert_self r {s}),
    Finset.erase_insert (show r ∉ ({s}:Finset ℕ) by simpa using hrs.ne),
    shadow_divisor_weight_single_hit]
  change dualBond N q r 1 - dualBond N q r s ≤ _
  rw [dualBond,mul_one]
  linarith only [he,hu,hv]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
