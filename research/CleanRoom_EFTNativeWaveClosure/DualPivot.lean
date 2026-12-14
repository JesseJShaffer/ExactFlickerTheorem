module

public import PackedFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def dualBond (N q r d : ℕ) : ℚ := slotBond N q d-slotBond N q (r*d)

theorem dual_swap (N q r d : ℕ) : dualBond N q r d = dualBond N r q d := by
  unfold dualBond slotBond
  rw [mul_left_comm q r]
  ring

theorem dual_scale_mono {u v d : ℕ} (hu : 0 < u) (hd : 0 < d) (h : u ≤ v) :
    slotG u d ≤ slotG v d ∧ slotG v d-slotG u d ≤ slotH v-slotH u := by
  refine ⟨?_,by
    have hh := grid_remainder_mono hd hu h
    unfold gridRemainder at hh
    linarith only [hh]⟩
  induction v,h using Nat.le_induction with
  | base => exact le_rfl
  | succ v hv ih =>
    apply ih.trans
    apply sub_nonneg.mp
    rw [slotG_step (hu.trans_le hv) hd]
    positivity

theorem dual_G_pos {N d : ℕ} (hd : 0 < d) :
    0 ≤ slotG N d := by
  rcases le_total d N with h|h
  · have hh := (dual_scale_mono hd hd h).1
    have hz := grid_remainder_zero hd
    unfold gridRemainder at hz
    linarith only [hz,hh]
  rcases h.eq_or_lt with h|h
  · rw [h]
    have hz := grid_remainder_zero hd
    unfold gridRemainder at hz
    linarith only [hz]
  rw [slotG_off h]

theorem dual_bond_pos {N q d : ℕ} (hn : 0 < N) (hq : 0 < q) (hd : 0 < d) :
    0 ≤ slotBond N q d := by
  have hg := (dual_scale_mono hn (Nat.mul_pos hq hd) (Nat.le_mul_of_pos_left N hq)).1
  rw [slotG_scale N d hq] at hg
  exact sub_nonneg.mpr hg

theorem dual_bond_sides {N q r d : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hr : 0 < r) (hd : 0 < d) :
    0 ≤ dualBond N q r d ∧ dualBond N q r d ≤ slotBond N q d ∧
      dualBond N q r d ≤ slotG N d := by
  have h := dual_bond_pos hn hq (Nat.mul_pos hr hd)
  exact ⟨sub_nonneg.mpr (slot_bond_stride hn hq hd hr),sub_le_self _ h,
    (sub_le_self _ h).trans (sub_le_self _ (dual_G_pos (Nat.mul_pos hq hd)))⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
