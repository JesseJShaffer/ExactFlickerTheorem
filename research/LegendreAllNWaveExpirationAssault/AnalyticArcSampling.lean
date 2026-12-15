import AnalyticSlotArc
import AnalyticGridMass
import AnalyticGridComb
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def arcSample (m : ℕ) (t : ℝ) :=
  ∑ j ∈ range m, slotArc (j/(m:ℝ)) * gridWeight m j t

theorem arc_grid_error (B m j : ℕ) (t : ℝ) :
    (B:ℝ) * |(slotArc (j/(m:ℝ)) - slotArc t)*gridWeight m j t| ≤
      gridWeight m j t + (B:ℝ)^3 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ gridWeight m j t from sq_nonneg _),←mul_assoc]
  let x := j/(m:ℝ)
  let k := round (x-t)
  have hb : (0:ℝ) ≤ B := Nat.cast_nonneg _
  rcases le_total ((B:ℝ) * |x-t-k|) 1 with he|he
  · have hh := (mul_le_mul_of_nonneg_left (slot_arc_lipschitz x t k) hb).trans he
    exact (mul_le_of_le_one_left (show 0 ≤ gridWeight m j t from sq_nonneg _) hh).trans
      (le_add_of_nonneg_right (by positivity))
  have hu : |slotArc x - slotArc t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [slot_arc_range x,slot_arc_range t]
  have hw : gridWeight m j t ≤ (B:ℝ)^2 := grid_comb_far hb m (x-t) he
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ gridWeight m j t from sq_nonneg _))
  rw [show (B:ℝ)^3 = B*(B:ℝ)^2 by ring]
  exact mul_le_mul (mul_le_of_le_one_right hb hu) hw (sq_nonneg _) hb

theorem arc_sample_bound (m B : ℕ) (hm : B^3 ≤ m) (t : ℝ) :
    (B:ℝ)*|arcSample m t - (m:ℝ)^2*slotArc t| ≤ 2*(m:ℝ)^2 := by
  conv_lhs => rw [arcSample,mul_comm ((m:ℝ)^2),←grid_weight_sum m t,mul_sum,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)).trans
  simp only [mul_sum,←sub_mul]
  apply (sum_le_sum (fun j (_ : j ∈ range m) => arc_grid_error B m j t)).trans
  rw [sum_add_distrib,grid_weight_sum,sum_const,card_range,nsmul_eq_mul,two_mul]
  apply add_le_add le_rfl
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (Nat.cast_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
