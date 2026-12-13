module

public import QuadStar

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_off {h m : ℕ} (hh : 0 < h) (hm : h ≤ m) : slotG h m = 0 := by
  rcases hm.eq_or_lt with he|he
  · rw [← he,lifted_self hh]
  exact slotG_off he

theorem quad_height {h a b c d : ℕ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (h3 : h ≤ a*b*c) (h4 : 2*h*h ≤ a*b*c*d) :
    slotG h a + slotG h b + slotG h c + slotG h d ≤ 2*slotG h 1 := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hd := hc.trans_le hcd
  have hu := quad_pair hh ha hb
  rcases le_total h (a*b) with he|he
  · have hv := quad_pair hh hc hd
    have hx := he.trans (Nat.mul_le_mul (hab.trans hbc) (hbc.trans hcd))
    linarith only [hu,hv,quad_off hh he,quad_off hh hx]
  have hv := matched_companions (Nat.mul_pos ha hb) hc hd he hcd h3
    (show 2*h*h ≤ c*d*(a*b) by rwa [mul_comm (c*d),← mul_assoc])
  have hm := slot_bond_mono (d:=1) (Nat.mul_pos ha hb) (Nat.mul_pos ha hb)
    (by norm_num) he
  rw [slotBond,slotBond,mul_one,lifted_self (Nat.mul_pos ha hb)] at hm
  linarith only [hm,hv,hu]

theorem quad_three_height {h a b c : ℕ} (hh : 0 < h) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h3 : h ≤ a*b*c) :
    slotG h a + slotG h b + slotG h c ≤ 2*slotG h 1 := by
  linarith only [quad_pair hh ha hb,quad_pair hh (Nat.mul_pos ha hb) hc,quad_off hh h3]

def quadRead (h : ℕ) (S : Finset ℕ) :=
  shadowDivisorWeight S (fun d => (slotG h d)^2)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
