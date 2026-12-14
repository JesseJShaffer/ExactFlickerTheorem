module

public import LiftedTerminal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_uniform_cell {N q : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hh : 2 ≤ N/q) (L : ℕ) :
    phaseTriangle L N (liftedCell N q) ≤
      893/864*(N:ℚ)^2 * (slotCenter N q / q) / (slotH (N/q)-1) := by
  let h := N/q
  have hv := lifted_height hh
  have hp := lifted_value_pos hh
  have hw : 0 ≤ liftedFactor N q := div_nonneg
    (dual_bond_pos hn hq (by norm_num)) (by positivity)
  have hu := lifted_upper hh hq (Nat.mul_div_le N q) L h.factorial
  have hd := sub_nonneg.mp (slot_center_range hn hq (show 0<1 by norm_num)
    (by rw [mul_one]; nlinarith [Nat.mul_div_le N q])).1
  have he : phaseTriangle L N (liftedCell N q) =
      liftedFactor N q * phaseTriangle L N (liftedTaper h h.factorial q) := by
    simp only [phaseTriangle,liftedCell,Finset.mul_sum,h]
  rw [he]
  calc
    _ ≤ liftedFactor N q * (893/864*h.factorial*(h:ℚ)*(N:ℚ)^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu]) hw
    _ = 893/864*(N:ℚ)^2 * (slotBond N q 1 / q) / (slotH h-1) := by
      have hh' : 0 < h := by unfold h; linarith
      have he' : 0 < (h.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos h
      change 0 < slotH h-1 at hv
      change slotBond N q 1 / ((q:ℚ)*liftedValue h) * _ = _
      unfold liftedValue
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hd (Nat.cast_nonneg _)) (by positivity)) hv.le

theorem lifted_band_height {N q b d t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N)
    (hd : 0 < d) (he : b+d*t=2398*t) (hq : 0 < q) (hu : q ≤ 2^b) :
    2 ≤ N/q ∧ (d:ℚ)*t*slotCenter N 2 ≤ slotH (N/q)-1 := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hb : 2^(d*t+t) ≤ N/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [← pow_add,show d*t+t+b=2399*t by linarith]
    exact hn
  have hp := (cube_octave_range hn').1
  have hs := (cube_center_octaves hn' (d*t+t)).trans (slotH_mono hb)
  have hv : 2400 ≤ (t:ℚ) := by exact_mod_cast ht
  push_cast at hs
  constructor
  · exact (Nat.pow_le_pow_right (by norm_num : 0<2) (show 1 ≤ d*t+t from Nat.add_pos_left (Nat.mul_pos hd (show 0<t by linarith)) _)).trans hb
  linarith only [hs,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℚ) t),hv]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
