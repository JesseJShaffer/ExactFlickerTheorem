module

public import TangentLabel

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentPlane (D a b c d : ℕ) (P U : ℤ) (i j : ℕ) :=
  tangentMask D (tangentX b d P i j)*tangentMask D (tangentY a c U i j)

theorem tangent_expand (D a b c d A B : ℕ) (P U : ℤ) :
    tangentSum A B (tangentPlane D a b c d P U) =
    ∑ z∈tangentLabels D,∑ y∈tangentLabels D,
      tangentWeight D z*tangentWeight D y*
      tangentSum A B (tangentCell a b c d (tangentFactor z) (tangentFactor y) P U) := by
  let I := Finset.range A ×ˢ Finset.range B
  let V := tangentLabels D ×ˢ tangentLabels D
  let f (w : ℕ × ℕ) (v : (Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ)) :=
    tangentWeight D v.1*tangentWeight D v.2*
      tangentCell a b c d (tangentFactor v.1) (tangentFactor v.2) P U w.1 w.2
  trans (∑ w∈I,∑ v∈V,f w v)
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [tangentPlane,tangentMask,tangentMask,Finset.sum_mul,Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [f,tangentCell]
    ring
  rw [Finset.sum_comm,Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_product]
  simp only [f,tangentSum,Finset.mul_sum]

theorem tangent_term {a b c d j : ℕ} (he : a*d=b*c+1)
    (A B : ℕ) (P U : ℤ) {z y : Finset ℕ × Finset ℕ}
    (hz : z∈tangentLabels (2^j)) (hy : y∈tangentLabels (2^j)) :
    let D := 2^j
    tangentWeight D z*tangentWeight D y*
      tangentSum A B (tangentCell a b c d (tangentFactor z) (tangentFactor y) P U) ≤
    (A:ℚ)*B*(tangentWeight D z/tangentFactor z * (tangentWeight D y/tangentFactor y))+
      2*(D:ℚ)^8*((A:ℚ)+B) := by
  intro D
  obtain ⟨hp,hx⟩ := tangent_label_span hz
  obtain ⟨hq,hu⟩ := tangent_label_span hy
  have h := tangent_cell_carry he hp hq P U A B
  have hr : (tangentFactor z:ℚ)*tangentFactor y ≤ (D:ℚ)^2*(D:ℚ)^2 := by
    exact_mod_cast Nat.mul_le_mul hx hu
  have hk := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (show (0:ℚ) ≤ 2 by norm_num))
    (show 0 ≤ (A:ℚ)+B by positivity))
  have hv := mul_le_mul (tangent_label_amp hz) (tangent_label_amp hy)
    (abs_nonneg _) (by positivity)
  have hn := mul_le_mul hv hk (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at hn
  have hs := (le_abs_self _).trans hn
  simp only [div_eq_mul_inv,mul_inv_rev] at hs ⊢
  dsimp only [D] at hs ⊢
  linarith only [hs]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
