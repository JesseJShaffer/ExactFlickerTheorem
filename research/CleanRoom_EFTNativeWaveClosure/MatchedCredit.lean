module

public import MatchedTriple

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Extra payment at a pair of distinct sources, using the original cofactor. -/
def matchedCredit (N q r : ℕ) : ℚ :=
  let h := N/q
  slotBond N q 1 * ((h:ℚ)-r) / 24 / ((h:ℚ)*slotG h 1)

theorem matched_credit_pos {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : r ≤ N/q) :
    0 ≤ matchedCredit N q r := by
  have hp := dual_bond_pos hn hq (by norm_num : 0<1)
  have hv := dual_G_pos (N:=N/q) (by norm_num : 0<1)
  have hh : (r:ℚ) ≤ ↑(N/q) := by exact_mod_cast hr
  have hf := sub_nonneg.mpr hh
  unfold matchedCredit
  dsimp
  positivity

theorem matched_fraction {N q r : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hh : 2 ≤ N/q) :
    (↑(N/q):ℚ)*(((q:ℚ)-1)*r/N) ≤ slotBond N q 1*r := by
  have he : q ≤ N := by nlinarith [Nat.mul_div_le N q]
  have hp : (q:ℚ)*↑(N/q) ≤ N := by exact_mod_cast Nat.mul_div_le N q
  have hi : 1 ≤ (q:ℚ) := by exact_mod_cast hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (matched_origin hq he) (Nat.cast_nonneg _))
  have hv := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (sub_nonneg.mpr hi) (Nat.cast_nonneg (α:=ℚ) r))
  field_simp
  linarith only [hv]

theorem matched_payment {N q r x : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hh : 2 ≤ N/q) (hx : 0 < x) (hd : q ∣ x)
    (hv : (r:ℚ)*slotG (N/q) 1 + ((↑(N/q):ℚ)-r)/24 ≤
      (↑(N/q):ℚ)*shadowDivisorWeight (x/q).primeFactors (slotG (N/q))) :
    ((q:ℚ)-1)*r/N + matchedCredit N q r ≤ liftedCell N q x := by
  let h := N/q
  have hh' : 0 < h := by unfold h; linarith
  have hs : 0 < slotG h 1 := by rw [lifted_slot_one hh']; exact lifted_height hh
  have ha := lifted_cell_product hq hh hx hd
  rw [← lifted_slot_one hh'] at ha
  have hm := mul_le_mul_of_nonneg_left hv (dual_bond_pos hn hq (by norm_num : 0 < 1))
  have ht := mul_le_mul_of_nonneg_left (matched_fraction (r:=r) hn hq hh) hs.le
  have hc : 0 < (h:ℚ)*slotG h 1 := by positivity
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,matchedCredit]
  rw [mul_div_cancel₀ _ hc.ne']
  unfold h at *
  linarith only [hm,ht,congrArg (fun z : ℚ => (↑(N/q):ℚ)*z) ha]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
