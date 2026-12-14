import Mathlib.Data.Rat.Order
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Saito.Run31.Heron

def upperStep (n u : ℚ) : ℚ := (2*n^2+u)/(2*n)
def lowerStep (n u : ℚ) : ℚ := 2*n*(n^2+u)/(2*n^2+u)

theorem first_step_squared {n u : ℚ} (hn : 0 < n) (hu : 0 < u) :
    lowerStep n u ^ 2 < n^2 + u ∧ n^2 + u < upperStep n u ^ 2 := by
  have ha : 0 < 2*n^2+u := by positivity
  have hb : 0 < n^2+u := by positivity
  have h1 : upperStep n u ^ 2 - (n^2+u) = u^2/(4*n^2) := by
    unfold upperStep
    field_simp [ne_of_gt hn]
    <;> ring
  have h2 : (n^2+u) - lowerStep n u ^ 2 =
      (n^2+u)*u^2/(2*n^2+u)^2 := by
    unfold lowerStep
    field_simp [ne_of_gt ha]
    <;> ring
  constructor
  · have hp : 0 < (n^2+u)*u^2/(2*n^2+u)^2 := by positivity
    linarith
  · have hp : 0 < u^2/(4*n^2) := by positivity
    linarith

theorem width_identity {n u : ℚ} (hn : 0 < n) (hu : 0 < u) :
    upperStep n u - lowerStep n u = u^2/(2*n*(2*n^2+u)) := by
  have ha : 0 < 2*n^2+u := by positivity
  unfold upperStep lowerStep
  field_simp [ne_of_gt hn, ne_of_gt ha]
  <;> ring

theorem width_bound {n u : ℚ} (hn : 0 < n) (hu : 0 < u) (hw : u ≤ 2*n) :
    upperStep n u - lowerStep n u ≤ 1/n := by
  rw [width_identity hn hu, div_le_div_iff₀ (by positivity) hn]
  have h := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 2*n+u by positivity)
  have hs : u^2 ≤ 4*n^2 := by nlinarith
  have hsn := mul_le_mul_of_nonneg_right hs hn.le
  nlinarith [mul_pos hn hu]

theorem frustum (n : ℕ) :
    (n+1)^3 = n^3 + n^2+n*(n+1)+(n+1)^2 := by ring

def bookThree (m a b : ℚ) : ℚ := m+(m+1)*a/((m+1)*a+m*b)

theorem book_three_identity {m a b : ℚ} (hn : (m+1)*a+m*b ≠ 0) :
    (bookThree m a b-m)*((m+1)*a+m*b) = (m+1)*a := by
  unfold bookThree
  field_simp [hn]
  <;> ring

theorem halley_residual {r z : ℚ} (h : 2*r^3+z ≠ 0) :
    (r*(r^3+2*z)/(2*r^3+z))^3-z =
      (r^3-z)^3*(r^3+z)/(2*r^3+z)^3 := by
  field_simp [h]
  <;> ring

end Saito.Run31.Heron
