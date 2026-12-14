module

public import HarmonicPivotStep

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem slot_scaled_error {N d c : ℕ} (hd : 0 < d) (hc : 0 < c) (h : d ≤ N) :
    let e := slotH (c*N) - slotH (c*d) - slotG N d
    0 ≤ e ∧ 2*e ≤ 1-(d:ℚ)/N := by
  have he := grid_remainder_range (Nat.mul_pos hc hd) (Nat.mul_le_mul_left c h)
  unfold gridRemainder at he
  have hh : (c:ℚ) ≠ 0 := by positivity
  rw [slotG_scale N d hc,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hh] at he
  exact he

/-- The central cell has two short divisors and two long partners. -/
theorem slot_central_pair {N q d e : ℕ} (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (hqN : q ≤ N) (hdN : d ≤ N) (heN : e ≤ N)
    (hl : N*N < q*d*e) (hu : q*d*e < (N+1)*(N+1)) :
    0 ≤ slotCenter N q - (slotBond N q d+slotBond N q e) ∧
    slotCenter N q - (slotBond N q d+slotBond N q e) ≤ 1 := by
  have hn := hq.trans_le hqN
  have hp : N < q*d := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul h heN)
  have hr : N < q*e := by
    rw [mul_right_comm q] at hl
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul h hdN)
  have hdd : 2 ≤ d := by
    by_contra! h
    have hz : d = 1 := by linarith
    rw [hz,mul_one] at hp
    exact hp.not_ge hqN
  have hee : 2 ≤ e := by
    by_contra! h
    have hz : e = 1 := by linarith
    rw [hz,mul_one] at hr
    exact hr.not_ge hqN
  have hd' : 2/(N:ℚ) ≤ (d:ℚ)/N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdd) (by positivity)
  have he' : 2/(N:ℚ) ≤ (e:ℚ)/N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hee) (by positivity)
  have h1 := slot_scaled_error hd (Nat.mul_pos hq hn) hdN
  have h2 := slot_scaled_error he (Nat.mul_pos hq hd) heN
  have h3 := slot_shell_variation hn hl.le hu
  rw [show q*N*d=q*d*N by ac_rfl] at h1
  unfold slotCenter slotBond
  rw [slotG_off hp,slotG_off hr]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hd',he']

/-- A single constant centers every complementary pair on this row. -/
theorem slot_mirror_pair {N q d e : ℕ} (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (hqN : q ≤ N) (hl : N*N < q*d*e) (hu : q*d*e < (N+1)*(N+1)) :
    0 ≤ slotCenter N q - (slotBond N q d+slotBond N q e) ∧
    slotCenter N q - (slotBond N q d+slotBond N q e) ≤ 1 := by
  have hn := hq.trans_le hqN
  rcases le_or_gt d N with h1|h1
  · rcases le_or_gt e N with h2|h2
    · exact slot_central_pair hq hd he hqN h1 h2 hl hu
    have hh : q*d ≤ N := by
      by_contra! h
      exact hu.not_ge (Nat.mul_le_mul h h2)
    rw [slot_bond_off hq h2,add_zero]
    have hm := slot_center_range hn hq hd hh
    exact ⟨hm.1,hm.2.1.trans (by norm_num)⟩
  · have hh : q*e ≤ N := by
      by_contra! h
      rw [mul_right_comm q] at hu
      exact hu.not_ge (Nat.mul_le_mul h h1)
    rw [slot_bond_off hq h1,zero_add]
    have hm := slot_center_range hn hq he hh
    exact ⟨hm.1,hm.2.1.trans (by norm_num)⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
