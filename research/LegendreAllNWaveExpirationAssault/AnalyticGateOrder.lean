import AnalyticCenteredRead
import AnalyticOwnerFunctional
import ShiftedCrestBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem grid_monotone {f g : ℕ → ℤ} (h : ∀ i : ℕ, 1 ≤ i → f i ≤ g i) (N : ℕ) :
    gridFunctional N f ≤ gridFunctional N g := by
  simp only [gridFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_le]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h (i+1) (Nat.succ_pos _))
    (Int.natCast_nonneg _)

theorem owner_monotone {f g : ℕ → ℤ} (h : ∀ i : ℕ, 1 ≤ i → f i ≤ g i) (N H L : ℕ) :
    ownerFunctional N H L f ≤ ownerFunctional N H L g := by
  simp only [ownerFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Int.cast_le.mpr ?_)
    (Real.log_natCast_nonneg _)
  exact sum_le_sum fun s _ => sum_le_sum fun j hj =>
    h j ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)

theorem centered_domination {f g : ℕ → ℤ} (h : ∀ i : ℕ, 1 ≤ i → |f i| ≤ g i) (N : ℕ) :
    |centeredRead N f| ≤ centeredRead N g + 2*gridFunctional N g := by
  have h1 (i : ℕ) (hi : 1 ≤ i) : (-g) i ≤ f i := (abs_le.mp (h i hi)).1
  have h2 (i : ℕ) (hi : 1 ≤ i) : f i ≤ g i := (abs_le.mp (h i hi)).2
  have hm := grid_monotone h1 N
  have hp := owner_monotone h1 N (2*N-N/3) (N/3)
  rw [map_neg] at hm hp
  rw [abs_le,centeredRead,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply]
  constructor <;> linarith only [hm,hp,grid_monotone h2 N,owner_monotone h2 N (2*N-N/3) (N/3)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
