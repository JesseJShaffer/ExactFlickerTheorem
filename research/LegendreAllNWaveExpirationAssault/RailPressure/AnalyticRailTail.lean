import ChartPeriod
import ChartCharacters
import AnalyticDamping

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
variable {a b t : ℕ}

theorem rail_cut_add (f : ℕ → ℝ) (h : a ≤ b) :
    (∑ j ∈ Icc 1 a, f j) + ∑ j ∈ Ioc a b, f j = ∑ j ∈ Icc 1 b, f j := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Icc_succ_top (Nat.succ_pos k),sum_Ioc_succ_top hk,←add_assoc,ih]

def railH (t b : ℕ) := ∑ j ∈ Icc 1 b, (chartSign t j:ℝ)/j

theorem rail_weight_tail (ht : t ∈ chartLabels) (h : a ≤ b) :
    |railH t b - railH t a| ≤ 3/((a:ℝ)+1) := by
  have hh := damped_chart_cut (fun j => (j:ℝ)⁻¹) h (chart_level_cut ht a)
    (by positivity) (fun j hj => by
      have : 0 < j := Nat.zero_lt_of_lt hj
      exact inv_anti₀ (by positivity) (by push_cast; linarith))
  unfold railH
  rw [←rail_cut_add _ h,add_sub_cancel_left]
  simpa only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one,Int.cast_ofNat] using hh

theorem rail_first_clipped (_ht : t ∈ chartLabels) (f : ℕ → ℝ) (hb : 0 < b) :
    ∑ j ∈ Icc 1 b, (chartSign t j:ℝ)*f j =
       f 1 + ∑ j ∈ Ioc 4 b, (chartSign t j:ℝ)*f j := by
  have hi : (chartSign t 1:ℝ)=1 := by rw [show chartSign t 1 = 1 from rfl]; norm_num
  have h4 (a : ℕ) (ha : 0<a) (hc : a≤4) :
      ∑ j ∈ Icc 1 a, (chartSign t j:ℝ)*f j = f 1 := by
    have h2 : chartSign t 2=0 := rfl
    have h3 : chartSign t 3=0 := rfl
    have hz : chartSign t 4=0 := rfl
    interval_cases a <;> norm_num [sum_Icc_succ_top,hi,h2,h3,hz]
  rcases le_total 4 b with h|h
  · rw [←rail_cut_add _ h,h4 4 (by norm_num) le_rfl]
  rw [h4 b hb h,Ioc_eq_empty_of_le h,sum_empty,add_zero]

theorem rail_inverse_pos (ht : t ∈ chartLabels) (hb : 0 < b) :
    3/5 ≤ railH t b := by
  unfold railH
  simp only [div_eq_mul_inv]
  rw [rail_first_clipped ht (fun j => (j:ℝ)⁻¹) hb]
  by_cases h : 4 ≤ b
  · have hh := damped_chart_cut (fun j => (j:ℝ)⁻¹) h (chart_level_first ht)
      (by positivity) (fun j hj => by
        have : 0 < j := Nat.zero_lt_of_lt hj
        exact inv_anti₀ (by positivity) (by push_cast; linarith))
    norm_num at hh ⊢
    linarith only [(abs_le.mp hh).1]
  rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
  norm_num

theorem weighted_rail_abs (ht : t ∈ chartLabels) (hb : 0 < b) :
    |∑ j ∈ Icc 1 b, (chartSign t j:ℝ)*(Real.log j/j)| ≤ 2 := by
  rw [rail_first_clipped ht _ hb]
  by_cases h : 4 ≤ b
  · have hh := damped_chart_cut (fun j => Real.log j/j) h (chart_level_first ht)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos b))) (by positivity))
      (fun _ => damped_log_step)
    norm_num at hh ⊢
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
  norm_num

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
