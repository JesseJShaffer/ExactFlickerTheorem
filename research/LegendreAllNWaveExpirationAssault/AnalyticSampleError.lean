import AnalyticCrestSample
import AnalyticCrestMatch
import AnalyticGridMass
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

noncomputable def sampleError (m p z : ℕ) : ℝ :=
  (m:ℝ)^2*crest30 (z/p) - crestSample m (z/(30*p))

theorem sample_error_shape (m p z : ℕ) :
    |sampleError m p z| ≤ ∑ j ∈ range m,
      |(crest30 (z/p):ℝ) - crest30 (30*j/m)| * gridWeight m j (z/(30*p)) := by
  rw [sampleError,crestSample,←grid_weight_sum m ((z:ℝ)/(30*p)),sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [mul_comm (gridWeight ..),←sub_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ gridWeight m j ((z:ℝ)/(30*p)) from sq_nonneg _)]

theorem crest_distance (a b : ℕ) : |(crest30 a:ℝ) - crest30 b| ≤ 1 := by
  rcases crest_values a with he|he <;> rcases crest_values b with hf|hf <;> norm_num [he,hf]

theorem sample_error_unit (m p z : ℕ) : |sampleError m p z| ≤ (m:ℝ)^2 := by
  apply (sample_error_shape ..).trans
  rw [←grid_weight_sum m ((z:ℝ)/(30*p))]
  exact sum_le_sum fun _ _ => mul_le_of_le_one_left (sq_nonneg _) (crest_distance ..)

theorem sample_error_clear {B m p z : ℕ} (hm : 0 < m) (hp : 0 < p) (hb : 0 < B)
    (hl : p ≤ B*(z%p)) (hu : B*(z%p)+p ≤ B*p) :
    |sampleError m p z| ≤ m*((30:ℝ)*B)^2 := by
  apply (sample_error_shape ..).trans
  have hr : ∑ _j ∈ range m, ((30:ℝ)*B)^2 = m*((30:ℝ)*B)^2 := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [←hr]
  refine sum_le_sum fun j _ => ?_
  by_cases he : crest30 (30*j/m) = crest30 (z/p)
  · rw [he,sub_self,abs_zero,zero_mul]
    exact sq_nonneg _
  exact (mul_le_of_le_one_left (sq_nonneg _) (crest_distance ..)).trans
    (mismatched_sample hm hp hb hl hu j he)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
