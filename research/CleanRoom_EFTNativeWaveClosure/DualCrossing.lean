module

public import DualRange

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Raise both rulers together. The first bond cannot lose more than
one harmonic unit per octave, and at the upper ruler the joint label fits. -/
theorem dual_far_cut {N q r d : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hr : 0 < r) (hd : 0 < d) (hqn : q ≤ N) {b : ℕ} (he : q*(r*d) ≤ 2^b*N) :
    dualBond N q r d ≤ (b:ℚ)+1/2 := by
  let T := 2^b*N
  have hh : N ≤ T := Nat.le_mul_of_pos_left N (by positivity)
  have ht := hn.trans_le hh
  have hr' := Nat.mul_pos hr hd
  have ha := slot_bond_stride ht hq (show 0 < 1 by norm_num) hd
  rw [mul_one] at ha
  have hb := slot_bond_mono hn hq hd hh
  have hc := (slot_center_range ht hq (show 0 < 1 by norm_num)
    (by simpa using hqn.trans hh)).1
  have he' := (slot_center_range ht hq hr' he).2.1
  have h1 := (dual_scale_mono hn hr' hh).2
  have h2 := (dual_scale_mono hn (Nat.mul_pos hq hr') hh).1
  have hg : slotBond T q (r*d)-slotBond N q (r*d) ≤ b := by
    unfold slotBond
    have hh' : slotH T-slotH N ≤ b := dual_H_octaves hn b
    linarith only [h1,h2,hh']
  unfold dualBond
  linarith only [ha,hb,hc,he',hg]

theorem dual_crossing {N q r d k : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hr : 0 < r) (hd : 0 < d) (hqn : q ≤ N) (hrn : r ≤ N)
    (hg : (k:ℚ) < dualBond N q r d) :
    2^k < q ∧ 2^k < r ∧ 2^k*d < N ∧
    (0 < k → 2^(k-1)*N < q*(r*d)) := by
  refine ⟨lt_of_not_ge fun h => hg.not_ge (dual_small_pivot hn hq hr hd hqn h),
    lt_of_not_ge fun h => hg.not_ge ((dual_swap N q r d).le.trans
      (dual_small_pivot hn hr hq hd hrn h)),
    lt_of_not_ge fun h => hg.not_ge (dual_edge_cut hn hq hr hd h),?_⟩
  intro hk
  by_contra! h
  have he := dual_far_cut hn hq hr hd hqn h
  rw [Nat.cast_sub hk,Nat.cast_one] at he
  linarith only [he,hg]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
