module

public import QuadHeight

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_four {h a b c d : ℕ} (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (h3 : h ≤ a*b*c) (h4 : 2*h*h ≤ a*b*c*d) :
    0 ≤ quadRead h {a,b,c,d} := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have hu := quad_star (matched_drop hh (show 0 < 1 by norm_num) ha ha)
    (matched_drop hh ha hb hab.le) (matched_drop hh hb hc hbc.le) (matched_drop hh hc hd hcd.le)
    (dual_G_pos hd) (quad_height hh ha hab.le hbc.le hcd.le h3 h4)
    (quad_pair hh ha hb) (quad_pair hh ha hc) (quad_pair hh ha hd) (quad_pair hh hb hc)
    (dual_G_pos (Nat.mul_pos ha hb)) (dual_G_pos (Nat.mul_pos ha hc))
  have hi : a ∉ ({b,c,d} : Finset ℕ) := by
    simp [hab.ne,(hab.trans hbc).ne,((hab.trans hbc).trans hcd).ne]
  have hj : b ∉ ({c,d} : Finset ℕ) := by simp [hbc.ne,(hbc.trans hcd).ne]
  have h1 : h ≤ a*b*d := h3.trans (Nat.mul_le_mul_left _ hcd.le)
  have h2 : h ≤ a*(c*d) := by
    rw [mul_assoc] at h3
    exact h3.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hbc.le hcd.le))
  have h5 : h ≤ b*(c*d) := h2.trans (Nat.mul_le_mul_right _ hab.le)
  have h6 : h ≤ a*b*(c*d) := h2.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right a hb))
  rw [quadRead,shadow_divisor_weight_two_pivots (Finset.mem_insert_self a {b,c,d})
    (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c,d})) hab.ne.symm,
    Finset.erase_insert hi,Finset.erase_insert hj,shadow_divisor_weight_double_hit hcd.ne.symm]
  simp only [mul_one,quad_off hh h3,quad_off hh h1,quad_off hh h2,quad_off hh h5,quad_off hh h6]
  linarith only [hu,sq_nonneg (slotG h (b*d)),sq_nonneg (slotG h (c*d))]

theorem quad_three {h a b c : ℕ} (hh : 0 < h) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (h3 : h ≤ a*b*c) :
    0 ≤ quadRead h {a,b,c} := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hu := quad_star (matched_drop hh (show 0 < 1 by norm_num) ha ha)
    (matched_drop hh ha hb hab.le) (matched_drop hh hb hc hbc.le) (dual_G_pos hc) le_rfl
    (by rw [add_zero]; exact quad_three_height hh ha hb hc h3)
    (quad_pair hh ha hb) (quad_pair hh ha hc)
    (show slotG h a+0 ≤ slotG h 1+0 from add_le_add_left
      (matched_drop hh (show 0 < 1 by norm_num) ha ha) _) (quad_pair hh hb hc)
    (dual_G_pos (Nat.mul_pos ha hb)) (dual_G_pos (Nat.mul_pos ha hc))
  have hi : a ∉ ({b,c} : Finset ℕ) := by simp [hab.ne,(hab.trans hbc).ne]
  rw [quadRead,shadow_divisor_weight_pivot (Finset.mem_insert_self a {b,c}),
    Finset.erase_insert hi,shadow_divisor_weight_double_hit hbc.ne.symm]
  simp only [mul_one,← mul_assoc a b c,quad_off hh h3]
  linarith only [hu]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
