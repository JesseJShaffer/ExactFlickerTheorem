import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def reciprocalSum (j : ℕ) := ∑ i ∈ range j, (1:ℝ)/((i:ℝ)+1)

theorem reciprocal_log_step {i : ℕ} (hi : 1 ≤ i) :
    let g := Real.log ((i:ℝ)+1)-Real.log i
    let t := (1:ℝ)/((i:ℝ)+1)
    t ≤ g ∧ g ≤ (1:ℝ)/i := by
  intro g t
  have h0 : (0:ℝ) < i := by exact_mod_cast hi
  have ht : (0:ℝ) < (i:ℝ)+1 := by positivity
  have ha := Real.log_le_sub_one_of_pos (div_pos h0 ht)
  have hb := Real.log_le_sub_one_of_pos (div_pos ht h0)
  rw [Real.log_div h0.ne' ht.ne',show (i:ℝ)/(i+1)-1 = -(1/(i+1)) by field_simp;ring] at ha
  rw [Real.log_div ht.ne' h0.ne',show ((i:ℝ)+1)/i-1 = 1/i by field_simp;ring] at hb
  exact ⟨by unfold g t;linarith only [ha],hb⟩

theorem reciprocal_log_between {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    |(reciprocalSum b - reciprocalSum a) - (Real.log b-Real.log a)| ≤ 1/(a:ℝ) := by
  have h1 (i : ℕ) (hi : i ∈ Ico a b) :=
    reciprocal_log_step (ha.trans (mem_Ico.mp hi).1)
  let g := fun i : ℕ => Real.log (i:ℝ)
  let t := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)
  let f := fun i : ℕ => 1/(i:ℝ)
  have h2 (i : ℕ) : g (i+1)-g i = Real.log ((i:ℝ)+1)-Real.log i := by simp [g]
  have h3 : (∑ i ∈ Ico a b, t i) ≤ g b-g a := by
    rw [←sum_Ico_sub g hb]
    exact sum_le_sum fun i hi => by rw [h2];exact (h1 i hi).1
  have h4 : g b-g a + (f b-f a) ≤ ∑ i ∈ Ico a b, t i := by
    rw [←sum_Ico_sub g hb,←sum_Ico_sub f hb,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [h2,show f (i+1) = t i by simp [f,t]]
    linarith only [show Real.log ((i:ℝ)+1)-Real.log i ≤ f i from (h1 i hi).2]
  rw [sum_Ico_eq_sub t hb] at h3 h4
  change |((∑ i ∈ range b, t i)-(∑ i ∈ range a, t i)) - (g b-g a)| ≤ f a
  have hp (i) : 0 ≤ f i := by unfold f; positivity
  rw [abs_le]
  constructor <;> linarith only [h3,h4,hp a,hp b]

theorem reciprocal_log_scale {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    |(reciprocalSum (d*b)-reciprocalSum b)-Real.log d| ≤ 1/(b:ℝ) := by
  have hh := reciprocal_log_between hb (Nat.le_mul_of_pos_left b hd)
  rwa [Nat.cast_mul,Real.log_mul (by exact_mod_cast (Nat.ne_of_gt hd))
    (by exact_mod_cast (Nat.ne_of_gt hb)),add_sub_cancel_right] at hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
