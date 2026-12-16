import AnalyticRailMass
import AnalyticRailTail
import ChartCharacters
import AnalyticDamping

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
variable {t a b n : ℕ}

def railLogStep (d : ℕ) := Real.log d - Real.log (d-1:ℕ)

theorem log_cut_sum (hab : a ≤ b) :
    ∑ d ∈ Ioc a b, railLogStep d = Real.log b - Real.log a := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ioc_succ_top hj,ih,railLogStep,Nat.add_sub_cancel]
    ring

theorem log_step_charge (ha : 2 ≤ n) :
    railLogStep (n+1) * (Real.log ((n+1:ℕ):ℝ))⁻¹ ≤
      Real.log (Real.log ((n+1:ℕ):ℝ)) - Real.log (Real.log n) := by
  have hn : 1 < (n:ℝ) := by exact_mod_cast ha
  have hi := Real.log_pos hn
  have hj := Real.log_pos (show 1 < ((n+1:ℕ):ℝ) by push_cast; linarith)
  have h := Real.log_le_sub_one_of_pos (div_pos hi hj)
  rw [Real.log_div hi.ne' hj.ne',div_eq_mul_inv] at h
  rw [railLogStep,Nat.add_sub_cancel,sub_mul,mul_inv_cancel₀ hj.ne']
  linarith only [h]

theorem log_damping_sum (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ d ∈ Ioc a b, railLogStep d * (Real.log d)⁻¹) ≤
      Real.log (Real.log b) - Real.log (Real.log a) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ioc_succ_top hj]
    linarith only [ih,log_step_charge (ha.trans hj)]

theorem damped_split_upper (ht : t ∈ chartLabels) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Ioc a b, splitLogWeight t d * (Real.log d)⁻¹ ≤
      Real.log (Real.log b / Real.log a) + 31/Real.log a := by
  have h1 : 1 < (a:ℝ) := by exact_mod_cast ha
  have h2 : 1 < (b:ℝ) := by exact_mod_cast ha.trans hab
  let f := fun j => splitLogWeight t j - railLogStep j
  have hf (n : ℕ) (hn : a ≤ n) (_ : n ≤ b) : (∑ j ∈ Ioc a n, f j) ≤ 31 := by
    unfold f
    rw [sum_sub_distrib,log_cut_sum hn]
    have h0 : 0 < a := by linarith
    linarith only [(split_log_band ht h0).1,(split_log_band ht (h0.trans_le hn)).2,
      rail_cut_add (splitLogWeight t) hn]
  have hw (j : ℕ) (hj : a < j) : (Real.log ((j+1:ℕ):ℝ))⁻¹ ≤ (Real.log j)⁻¹ := by
    have h3 : 1 < (j:ℝ) := by exact_mod_cast (show 1<j by linarith)
    exact inv_anti₀ (Real.log_pos h3)
      (Real.log_le_log (by linarith) (by push_cast; linarith))
  have hp : 0 ≤ (Real.log ((b+1:ℕ):ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by push_cast; linarith))
  have hd := damped_cut_upper f (fun d => (Real.log d)⁻¹) hab hf hp hw
  simp only [f,sub_mul,sum_sub_distrib] at hd
  have ht' : (Real.log ((a+1:ℕ):ℝ))⁻¹ ≤ (Real.log a)⁻¹ := inv_anti₀ (Real.log_pos h1)
    (Real.log_le_log (by linarith) (by push_cast; linarith))
  rw [Real.log_div (Real.log_pos h2).ne' (Real.log_pos h1).ne',div_eq_mul_inv]
  linarith only [hd,ht',log_damping_sum ha hab]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
