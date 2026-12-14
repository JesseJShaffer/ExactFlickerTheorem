module

public import LiftedCenter

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_triangle_error {h q : ℕ} (hh : 2 ≤ h) (hq : 0 < q) (L N B : ℕ) :
    864*|phaseTriangle L N (liftedTaper h B q) - (B:ℚ)*(h-1:ℚ)*(N:ℚ)^2| ≤
      (q:ℚ)^2*((B:ℚ)*(29*(h:ℚ)^3+468*(h:ℚ)^2)) := by
  have he : (∑ r ∈ Finset.Icc 1 h, taperedWeight h B r *
      (if r=1 then (N:ℚ)^2 else 0)) = (B:ℚ)*(h-1:ℚ)*(N:ℚ)^2 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,by linarith⟩)]
    · rw [tapered_weight_first,ite_eq_left rfl]
    · intro r _ hv
      rw [ite_eq_right hv,mul_zero]
  unfold liftedTaper
  rw [triangle_exchange,← he,← Finset.sum_sub_distrib]
  have hm : ∀ r ∈ Finset.Icc 1 h,
      4*|taperedWeight h B r*phaseTriangle L N (liftedRay q r) -
          taperedWeight h B r*(if r=1 then (N:ℚ)^2 else 0)| ≤
      (q:ℚ)^2*∑ t ∈ r.primeFactors.powerset,taperedWeight h B r*(rayProduct t:ℚ)^2 := by
    intro r hr
    have hw := (tapered_weight_bounds B hr).1
    have hu := lifted_centered hq (Finset.mem_Icc.mp hr).1 L N
    simp only [Nat.cast_mul,mul_pow,← Finset.sum_div,← Finset.mul_sum] at hu
    rw [← mul_sub,abs_mul,abs_of_nonneg hw,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hu hw]
  have hu := Finset.sum_le_sum hm
  rw [← Finset.mul_sum,← Finset.mul_sum] at hu
  have htotal := hu.trans (mul_le_mul_of_nonneg_left (conductor_exchange_total h B) (sq_nonneg _))
  have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (conductor_grid_total hh)
    (Nat.cast_nonneg (α:=ℚ) B)) (sq_nonneg (q:ℚ))
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
  linarith only [htotal,hg]

theorem lifted_upper {h q N : ℕ} (hh : 2 ≤ h) (hq : 0 < q) (hN : q*h ≤ N) (L B : ℕ) :
    864*phaseTriangle L N (liftedTaper h B q) ≤ 893*B*(h:ℚ)*(N:ℚ)^2 := by
  have he := lifted_triangle_error hh hq L N B
  have hu := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℚ)≤864)).trans he
  have hv : (q:ℚ)*h ≤ N := by exact_mod_cast hN
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 2)
    (show (0:ℚ)≤B*(29*(h:ℚ)+468) by positivity)
  linarith only [hu,hb,show (0:ℚ)≤B*(N:ℚ)^2 by positivity]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
