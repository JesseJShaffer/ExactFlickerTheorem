module

public import QuadFace

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_edge {a b M t : ℚ} (hu : M ≤ a+b) (ht : a+b ≤ M+t) :
    (a+b-M)^2 ≤ t^2 := by
  linarith only [mul_nonneg (show 0 ≤ t-(a+b-M) by linarith)
    (show 0 ≤ t+(a+b-M) by linarith)]

theorem quad_star {M a b c d x y z u : ℚ}
    (ha : a ≤ M) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c) (hp : 0 ≤ d)
    (hs : a+b+c+d ≤ 2*M)
    (hx : a+b ≤ M+x) (hy : a+c ≤ M+y) (hz : a+d ≤ M+z) (hu : b+c ≤ M+u)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    a^2+b^2+c^2+d^2 ≤ M^2+x^2+y^2+z^2+u^2 := by
  rcases le_total M (b+c) with h|h
  · have hf := mul_nonneg (show 0 ≤ 2*M-a-b-c-d by linarith)
      (show 0 ≤ 2*M-a-b-c+d by linarith)
    linarith only [hf,quad_edge (by linarith : M ≤ a+b) hx,
      quad_edge (by linarith : M ≤ a+c) hy,quad_edge h hu,sq_nonneg z]
  rcases le_total M (a+d) with g|g
  · have hf := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2*M-a-b-c-d by linarith)
    linarith only [hf,quad_edge (by linarith : M ≤ a+b) hx,
      quad_edge (by linarith : M ≤ a+c) hy,quad_edge g hz,sq_nonneg u]
  linarith only [quad_partial_star ha hb hc hd hp h g hx hy hx' hy',sq_nonneg z,sq_nonneg u]

theorem quad_pair {h a b : ℕ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    slotG h a + slotG h b ≤ slotG h 1 + slotG h (a*b) := by
  have hd := (dual_bond_sides hh ha hb (show 0<1 by norm_num)).1
  rw [dualBond,slotBond,slotBond,mul_one,mul_one] at hd
  linarith


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
