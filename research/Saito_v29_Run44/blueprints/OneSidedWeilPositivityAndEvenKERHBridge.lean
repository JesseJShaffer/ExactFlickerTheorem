module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace ExactFlickerTheorem.Run44.OneSidedWeilPositivityAndEvenKERHBridge
open scoped BigOperators
@[expose] public section

/-- A form-by-form lower cone does not require a bound on the upper cone. -/
theorem one_sided_tail_deduction (D R T : ℚ) (hT : 0 ≤ T) (h : T < D + R) :
    0 < D + R - T ∧ 0 < D + R := by constructor <;> linarith

theorem two_sided_is_stronger (D R : ℚ) (hL : 0 < D+R) (hU : 0 < D-R) :
    0 < D ∧ -D < R ∧ R < D := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem lower_cone_not_upper_cone :
    (0 : ℚ) < 1 + 2 ∧ (1 : ℚ) - 2 < 0 := by norm_num

/-- Exact even-depth probability in the unweighted complete owner period. -/
theorem even_shell_weight_telescope (p : ℚ) (hp : 1 < p) (m : ℕ) :
    (p+1) * (∑ i ∈ Finset.range m, (p-1) * (1/p)^(2*i+2)) = 1-(1/p)^(2*m) := by
  have hp0 : p ≠ 0 := by linarith
  have hlocal : (p+1)*(p-1)*(1/p)^2 = 1-(1/p)^2 := by
    field_simp [hp0] <;> ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show 2*(m+1)=2*m+2 by ring]
    simp only [pow_add]
    calc
      _ = 1-(1/p)^(2*m) + (1/p)^(2*m)*((p+1)*(p-1)*(1/p)^2) := by ring
      _ = _ := by rw [hlocal]; ring

/-- Local parity projection of the ordinary power series and square-removal factor.
    This does not identify the weighted series with the unweighted owner density. -/
theorem local_even_projection_square_removal (a b z : ℚ) :
    ((1-z^2)*a+(1-(-z)^2)*b)/2 = (1-z^2)*((a+b)/2) := by ring

end
end ExactFlickerTheorem.Run44.OneSidedWeilPositivityAndEvenKERHBridge
