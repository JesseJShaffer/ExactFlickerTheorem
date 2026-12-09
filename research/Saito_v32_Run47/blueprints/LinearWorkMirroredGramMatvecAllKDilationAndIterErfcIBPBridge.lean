module
public import Goldbach.Research.PairedContinuation.TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace SaitoV32.LinearWorkMirroredGramMatvecAllKDilationAndIterErfcIBPBridge
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge
@[expose] public section

-- Scalar form of the low-rank high-depth row. The prefix input is computed once.
theorem tail_row_factored (S : Finset ℕ) (delta : ℤ) (a x : ℕ → ℤ) :
    (∑ j ∈ S, (delta*a j*x j)) = delta * ∑ j ∈ S, (a j*x j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

-- Split low row into lower prefix, diagonal, locked suffix, and outer tail.
-- The partition and six-branch identification are supplied by the native #169 interface.
theorem locked_row_prefix_suffix (P Q R : Finset ℕ) (p L diag ak xk : ℤ)
    (a x : ℕ → ℤ) :
    (∑ j ∈ P, ((p-1)*L*x j)) + diag*xk +
      (∑ j ∈ Q, ((p-1)*a j*x j)) + (∑ j ∈ R, (ak*a j*x j)) =
      (p-1)*L*(∑ j ∈ P, x j) + diag*xk +
      (p-1)*(∑ j ∈ Q, (a j*x j)) + ak*(∑ j ∈ R, (a j*x j)) := by
  rw [Finset.mul_sum]
  have hQ : (∑ j ∈ Q, ((p-1)*a j*x j)) = (p-1)*(∑ j ∈ Q, (a j*x j)) := tail_row_factored Q (p-1) a x
  have hR : (∑ j ∈ R, (ak*a j*x j)) = ak*(∑ j ∈ R, (a j*x j)) := tail_row_factored R ak a x
  rw [hQ,hR]

theorem allK_dilation_receiver {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℚ)
    (hw : w 1 = 1 ∧ ∀ a b : ℕ, w (a*b) = w a * w b) (X : ℕ) :
    dilationF w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t^k ≤ X), (w (t^k)*dilationGk k w (X/t^k)) :=
  allK_signed_dilation_forward_eq hk w hw X

theorem allK_mobius_receiver {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℚ)
    (hw : w 1 = 1 ∧ ∀ a b : ℕ, w (a*b) = w a * w b) (X : ℕ) :
    dilationGk k w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t^k ≤ X),
      (((ArithmeticFunction.moebius t : ℤ) : ℚ)*w (t^k)*dilationF w (X/t^k)) :=
  allK_signed_dilation_mobius_inverse hk w hw X

theorem strip_tangent_cleared (a q m : ℚ) :
    a*m*m - a*(2*m-q)*q = a*(q-m)^2 := by ring

theorem strip_secant_cleared (U l q h : ℚ) :
    U*(l+h-q)*q-U*l*h = U*(q-l)*(h-q) := by ring

theorem strip_discriminant (b c q u : ℤ) :
    (c*q+b*u)^2-4*b*c*(q*u)=(c*q-b*u)^2 := by ring

-- Finite Abel identity with cumulative coefficient A(j). No analytic tail is assumed.
theorem finite_abel (A : ℕ → ℚ) (z : ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((A (j+1)-A j)*z^(j+1))) =
      A N*z^N - A 0 + (1-z)*(∑ j ∈ Finset.range N, (A j*z^j)) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]; ring

-- Exact finite convolution transport: tail and integral remain separate analytic receipts.
theorem square_convolution_receiver (U : ℕ) (P g : ℕ → ℚ) :
    (∑ n ∈ Finset.Icc 1 U, (sqDivConv P n * g n)) =
      ∑ m ∈ Finset.Icc 1 U, (P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m*(d*d) ≤ U), g (m*(d*d)))) :=
  discrete_OD_sq_conv_rearrangement U P g
end
end SaitoV32.LinearWorkMirroredGramMatvecAllKDilationAndIterErfcIBPBridge
