module

public import RiemannHypothesis.Research.All10BWeilAllKDilationAndDiscreteAbelERHBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedBooleWeilAndIterErfcContinuousIBPBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.All10BWeilAllKDilationAndDiscreteAbelERHBridge
open scoped BigOperators
@[expose] public section

/-- Exact signed Boole moments on the normalized panel [0,4]. -/
def booleMoment (k : ℕ) : ℚ :=
  (4:ℚ)^(k+1)/((k:ℚ)+1) - (2/45)*(7*0^k+32*1^k+12*2^k+32*3^k+7*4^k)

theorem boole_moment_receipt : booleMoment 0 = 0 ∧ booleMoment 1 = 0 ∧
    booleMoment 2 = 0 ∧ booleMoment 3 = 0 ∧ booleMoment 4 = 0 ∧
    booleMoment 5 = 0 ∧ booleMoment 6 = -128/21 := by norm_num [booleMoment]

theorem boole_kernel_mass :
    (2:ℚ)/10800 * (15/7-28/6-13-50/2-55/3+20/4+85/5-66/6+15/7) = -8/945 := by
  norm_num

theorem cauchy_half_factor : (720:ℚ)*2^6 = 46080 := by norm_num

/-- Polynomial sign on the outer panel. The middle is covered by Bernstein coefficients. -/
theorem outer_peano_nonpositive (u : ℚ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u^5*(15*u-28)/10800 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 _) (by linarith)
  · norm_num

theorem middle_peano_bernstein (u : ℚ) :
    -13-50*u-55*u^2+20*u^3+85*u^4-66*u^5+15*u^6 =
      -13*(1-u)^6-128*u*(1-u)^5-500*u^2*(1-u)^4-
      960*u^3*(1-u)^3-880*u^4*(1-u)^2-384*u^5*(1-u)-64*u^6 := by ring

/-- Conditional accumulation of a certified local error, not an analytic proof. -/
theorem panel_error_accumulation (h M n error : ℚ)
    (herr : error ≤ n*(8*h^7*M/945)) :
    error ≤ 2*(4*n*h)*h^6*M/945 := by
  calc
    _ ≤ n*(8*h^7*M/945) := herr
    _ = _ := by ring

/-- Signed Toeplitz model where row dominance fails but symbol is positive. -/
theorem signed_symbol_square (c : ℚ) :
    13/16-c+(2*c^2-1)/2 = (c-1/2)^2+1/16 := by ring

theorem signed_symbol_lower (c : ℚ) :
    (1:ℚ)/16 ≤ 13/16-c+(2*c^2-1)/2 := by
  rw [signed_symbol_square]
  linarith [sq_nonneg (c-1/2)]

/-- Schur completion without dense matrix inversion. -/
theorem schur_completion (a b d x y : ℚ) (ha : a ≠ 0) :
    a*x^2+2*b*x*y+d*y^2 = a*(x+b*y/a)^2+(d-b^2/a)*y^2 := by
  field_simp [ha]
  <;> ring

/-- Finite discrete seam, directly wired to the installed theorem. -/
theorem native_finite_abel_seam (A : ℕ → ℚ) (z : ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((A (j+1)-A j)*z^(j+1))) =
      A N*z^N-A 0+(1-z)*(∑ j ∈ Finset.range N, (A j*z^j)) :=
  finite_abel A z N

/-- Receiver for lower spectral floor minus tail. -/
theorem strict_tail_receiver (floor tail error : ℚ)
    (h : tail+error < floor) : 0 < floor-tail-error := by linarith

end
end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedBooleWeilAndIterErfcContinuousIBPBridge
