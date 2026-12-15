import AnalyticRungLog
import AnalyticFactorialShift
import ExactCarryArea
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem log_base_span {N d : ℕ} (hn : 1 ≤ N) (hd : 1 ≤ d) (hd' : d ≤ N) :
    |logAtBase N d| ≤ 2*(N:ℝ) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hx := Real.log_le_log (show (0:ℝ) < d by exact_mod_cast hd)
    (show (d:ℝ) ≤ N by exact_mod_cast hd')
  have h1 := Real.log_natCast_nonneg d
  rw [logAtBase,abs_le]
  constructor <;> linarith only [h1,hx,hn0,Real.log_le_sub_one_of_pos hn0]

theorem lift_area_grid {N H L d : ℕ} (hd : 0 < d) (hy : d^2 ≤ N)
    (hl : H+L ≤ 2*N) :
    let T : ℝ := (d:ℝ)*phaseArea (N*N) H L d
    |T-(L:ℝ)*H| ≤ (d:ℝ)^2 ∧ T ≤ 2*(N:ℝ)^2 := by
  intro T
  have hu := phase_area_residual hd H (N*N) L
  have hx : |T-(L:ℝ)*H| ≤ (d:ℝ)^2 := by
    unfold T
    exact_mod_cast (show |(d:ℤ)*phaseArea (N*N) H L d-(L:ℤ)*H| ≤ (d:ℤ)^2
      by linarith only [hu,sq_nonneg (d:ℤ)])
  have hw : L*H ≤ N^2 := by
    have hx : ((H:ℤ)+L)^2 ≤ (2*(N:ℤ))^2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
    exact_mod_cast (show (L:ℤ)*H ≤ (N:ℤ)^2 by nlinarith only [hx,sq_nonneg ((H:ℤ)-L)])
  have he : (d:ℝ)^2 ≤ (N:ℝ)^2 := by
    exact_mod_cast hy.trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) N)
  have hv : (L:ℝ)*H ≤ (N:ℝ)^2 := by exact_mod_cast hw
  exact ⟨hx,by linarith only [(abs_le.mp hx).2,he,hv]⟩

theorem scaled_factorial_cost {F N H L d : ℕ} (hn : 1 ≤ N) (hd : 1 ≤ d)
    (hd' : d ≤ F) (hf : F^4 ≤ N) (hl : H+L ≤ 2*N) :
    (F:ℝ)^2 * |d*projectedLog N H L d - (L:ℝ)*H*logAtBase N d| ≤ 6*(N:ℝ)^2 := by
  have hu := (Nat.pow_le_pow_left hd' 2).trans
    ((Nat.pow_le_pow_right (hd.trans hd') (by norm_num : 2 ≤ 4)).trans hf)
  have hs := log_base_span hn hd ((Nat.le_self_pow (by norm_num : 2 ≠ 0) d).trans hu)
  obtain ⟨hh,hw⟩ := lift_area_grid hd hu hl
  have ht := projected_area_error hn hd hl
  have h0 : (0:ℝ) < N := by exact_mod_cast hn
  have hh1 : (F:ℝ)^2 ≤ N := by exact_mod_cast
    (Nat.pow_le_pow_right (hd.trans hd') (by norm_num : 2 ≤ 4)).trans hf
  have hh2 : (F:ℝ)^2*(d:ℝ)^2 ≤ N := by
    exact_mod_cast (show F^2*d^2 ≤ N by
      apply (Nat.mul_le_mul_left (F^2) (Nat.pow_le_pow_left hd' 2)).trans
      rw [←pow_add]
      exact hf)
  have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) d)
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),←mul_assoc] at he
  have he' := he.trans (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [show 2*(N:ℝ)^2*(2/(N:ℝ)) = 4*N by field_simp; ring] at he'
  have hz := mul_le_mul hh hs (abs_nonneg _) (sq_nonneg _)
  rw [←abs_mul] at hz
  have ht1 := mul_le_mul_of_nonneg_left he' (sq_nonneg (F:ℝ))
  have ht2 := mul_le_mul_of_nonneg_left hz (sq_nonneg (F:ℝ))
  have ht3 := mul_le_mul_of_nonneg_right hh1 h0.le
  have ht4 := mul_le_mul_of_nonneg_right hh2 h0.le
  rw [←abs_of_nonneg (sq_nonneg (F:ℝ)),←abs_mul,abs_le] at ht1 ht2 ⊢
  rw [abs_of_nonneg (sq_nonneg (F:ℝ))] at ht1 ht2
  constructor <;> linarith only [ht1,ht2,ht3,ht4]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
