import ChartRate
import ChartCharacters
import ChartHead
import SignedPressure
import RiemannHypothesis.Research.PegBoard.Erdos1141MertensThird

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open PegBoard
variable {t p s : ℕ}

theorem chart_rate_short (t p : ℕ) :
    (chartRateAt t p:ℝ) ≤ 2/((p:ℝ)+1) := by
  have h : (chartSign t p:ℝ) ≤ 1 := by exact_mod_cast (abs_le.mp (chart_sign_small t p)).2
  rw [chartRateAt]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem chart_wheel_step (t : ℕ) (hp : p.Prime) :
    (1-1/(p:ℝ))^2 ≤ chartStep t p := by
  have hi : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  rw [chartStep,ite_eq_left hp]
  push_cast
  refine le_trans ?_ (sub_le_sub_left (chart_rate_short t p) 1)
  field_simp
  linarith

theorem chart_wheel_compare (t : ℕ) (hs : 3 ≤ s) :
    (3*wheelProd s)^2 ≤ (chartRetention t 3 s:ℝ) := by
  unfold chartRetention
  induction s,hs using Nat.le_induction with
  | base =>
    have h3 : Nat.primesLE 3 = {2,3} := by
      ext n
      rw [Nat.mem_primesLE, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h,g⟩
        have := g.two_le
        interval_cases n <;> simp
      rintro (rfl|rfl) <;> norm_num
    norm_num [wheelProd,h3]
  | succ s hs ih =>
    have hh : s+1 ∉ s.primesLE := by simp [Nat.mem_primesLE]
    rw [prod_Ioc_succ_top hs,Rat.cast_mul]
    unfold wheelProd
    rw [Nat.primesLE_succ]
    split <;> rename_i hp
    · rw [prod_insert hh,mul_comm (1-1/_),←mul_assoc,mul_pow]
      exact mul_le_mul ih (chart_wheel_step t hp) (sq_nonneg _)
        (Rat.cast_nonneg.mpr (chart_retention_pos t le_rfl s).le)
    rw [chartStep,ite_eq_right hp,Rat.cast_one,mul_one]
    exact ih

/-- The promoted Peg Board estimate pays for the short initial segment. -/
theorem chart_wheel_floor (t : ℕ) (hs : 3 ≤ s) :
    (1/Real.log s)^2 ≤ (chartRetention t 3 s:ℝ) := by
  have hp := Real.log_pos (show 1 < (s:ℝ) by exact_mod_cast (by linarith : 1<s))
  have h : 1/(3*Real.log s) ≤ wheelProd s := erdos_1141_mertens_third s hs
  apply le_trans _ (chart_wheel_compare t hs)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hp]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
