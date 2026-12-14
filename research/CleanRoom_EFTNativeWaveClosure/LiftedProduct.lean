module

public import LiftedCube

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_self {c : ℕ} (hc : 0 < c) : slotG c c = 0 := by
  have hh := grid_remainder_zero hc
  unfold gridRemainder at hh
  linarith only [hh]

/-- Multiplication on one integral axis gives an additive lower bound. -/
theorem lifted_product {A h b : ℕ} (hA : 0 < A) (hb : 0 < b) (hle : b ≤ h) :
    slotG A 1 + slotG h b ≤ slotG (A*h) b := by
  have hv := slot_bond_mono (d:=b) (Nat.mul_pos hA hb) hA hb (Nat.mul_le_mul_left A hle)
  rw [slotBond,slotBond,slotG_scale h b hA,lifted_self (Nat.mul_pos hA hb)] at hv
  have he : slotG (A*b) b = slotG A 1 := by
    simpa only [mul_one,mul_comm b A] using slotG_scale A 1 hb
  rw [he] at hv
  linarith only [hv]

theorem lifted_ratio_le {x d A : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hle : x ≤ d*A) : slotG x d ≤ slotG A 1 := by
  have hv := (dual_scale_mono hx hd hle).1
  exact hv.trans_eq (by simpa only [mul_one] using slotG_scale A 1 hd)

/-- Rounding costs at most a factor two, supplied by the removed prime. -/
theorem lifted_triple {h a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ h) (hb' : b ≤ h) (hc' : c ≤ h) (hx : 2*h*h ≤ a*b*c) :
    slotG h a + slotG h b + slotG h c ≤ slotG h 1 := by
  let A := h/a+1
  have hh := ha.trans_le ha'
  have hA : 0 < A := Nat.succ_pos _
  have hlo : h ≤ a*A := by
    unfold A
    rw [mul_add,mul_one,mul_comm a]
    exact (Nat.lt_div_mul_add ha).le
  have hhi : a*A ≤ 2*h := by
    unfold A
    rw [mul_add,mul_one]
    linarith only [Nat.mul_div_le h a,ha']
  have hmid : A*h ≤ b*c := by
    apply le_of_mul_le_mul_left _ ha
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul_right h hhi).trans hx
  have hg := (add_le_add (lifted_ratio_le hh ha hlo) le_rfl).trans
    ((lifted_product hA hb hb').trans (lifted_ratio_le (Nat.mul_pos hA hh) hb hmid))
  have hv := slot_bond_mono (d:=1) hc hc (show 0 < 1 by norm_num) hc'
  rw [slotBond,slotBond,mul_one,lifted_self hc] at hv
  linarith only [hg,hv]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
