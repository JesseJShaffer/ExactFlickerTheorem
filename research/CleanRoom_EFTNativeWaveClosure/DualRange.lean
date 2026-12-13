module

public import DualPivot

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem dual_H_octaves {v : ℕ} (hv : 0 < v) (b : ℕ) :
    slotH (2^b*v)-slotH v ≤ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    let t := 2^b*v
    have ht : 0 < t := by unfold t; positivity
    have hh := (slotH_window ht (Nat.le_mul_of_pos_left t (show 0 < 2 by norm_num))).2
    rw [show ((↑(2*t):ℚ)-t)/t = 1 by push_cast; field_simp; ring] at hh
    rw [pow_succ',mul_assoc,Nat.cast_add,Nat.cast_one]
    unfold t at hh
    linarith only [hh,ih]

theorem dual_edge_cut {N q r d : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hr : 0 < r) (hd : 0 < d) {b : ℕ} (he : N ≤ 2^b*d) :
    dualBond N q r d ≤ b := by
  refine (dual_bond_sides hn hq hr hd).2.2.trans ?_
  have hh := (dual_scale_mono hn hd he).1
  have he' := grid_remainder_range hd (Nat.le_mul_of_pos_left d (show 0 < 2^b by positivity))
  unfold gridRemainder at he'
  linarith only [hh,he'.1,dual_H_octaves hd b]

theorem dual_small_pivot {N q r d : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hr : 0 < r) (hd : 0 < d) (hqn : q ≤ N) {b : ℕ} (hb : q ≤ 2^b) :
    dualBond N q r d ≤ b := by
  have hh := slot_bond_stride hn hq (show 0 < 1 by norm_num) hd
  rw [mul_one] at hh
  have he := (slot_center_range hn hq (show 0 < 1 by norm_num) (by simpa using hqn)).1
  exact (dual_bond_sides hn hq hr hd).2.1.trans (hh.trans
    ((sub_nonneg.mp he).trans ((slot_center_mono N hb).trans (slot_center_octave hn b))))

theorem dual_small_label {N q r d : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hr : 0 < r) (hd : 0 < d) (he : q*(r*d) ≤ N) :
    dualBond N q r d * N ≤ ↑(q*(r*d)) := by
  have ha := (slot_center_range hn hq hd ((Nat.mul_le_mul_left q
    (Nat.le_mul_of_pos_left d hr)).trans he)).1
  have hb := (le_div_iff₀ (by positivity : (0:ℚ)<N)).mp
    (slot_center_range hn hq (Nat.mul_pos hr hd) he).2.2
  unfold dualBond
  rw [Nat.cast_mul q]
  linarith only [mul_nonneg ha (Nat.cast_nonneg (α:=ℚ) N),hb,
    Nat.cast_nonneg (α:=ℚ) (r*d)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
