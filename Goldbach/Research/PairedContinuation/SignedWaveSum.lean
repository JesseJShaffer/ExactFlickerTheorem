import Topologies.PureBaseN
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-! Integer continuation of the square-onset sum from `SquareOnsetWaveSumBridge_v1`.
The native endpoint-indexed reader takes natural coordinates. Subtract its two
zero-based readings to integrate the same unit pulses on an oriented integer interval. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Topologies.PureBaseN (trapezoidWaveSum diff_sq_eq_endpoints_add_two_mul_interiorGapSum)

/-- Signed square-onset wave between two integer coordinates, in traversal order. -/
def signedWave (a b : ℤ) : ℤ :=
  (trapezoidWaveSum 0 b.natAbs : ℤ) - (trapezoidWaveSum 0 a.natAbs : ℤ)

private theorem wave_from_zero (n : ℕ) : trapezoidWaveSum 0 n = n * n := by
  cases n with
  | zero => simp [trapezoidWaveSum]
  | succ n =>
    simpa using (diff_sq_eq_endpoints_add_two_mul_interiorGapSum (Nat.zero_lt_succ n)).2.symm

theorem signedWave_eq (a b : ℤ) : signedWave a b = b * b - a * a := by
  simp only [signedWave, wave_from_zero, Int.natAbs_mul_self]

theorem signedWave_join (a b c : ℤ) : signedWave a b + signedWave b c = signedWave a c := by
  simp only [signedWave]
  abel

/-- On the original positive orientation the signed reader returns the native interval sum. -/
theorem signedWave_nat {p r : ℕ} (h : p ≤ r) :
    signedWave p r = (trapezoidWaveSum p r : ℤ) := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · rw [signedWave_eq, ← (diff_sq_eq_endpoints_add_two_mul_interiorGapSum hlt).2,
        Nat.cast_sub (Nat.mul_le_mul h h), Nat.cast_mul, Nat.cast_mul]
  · simp [signedWave, trapezoidWaveSum]

theorem signedWave_eq_gap_mul_sum (a b : ℤ) : signedWave a b = (b - a) * (b + a) := by
  rw [signedWave_eq, ← sq, ← sq, sq_sub_sq, mul_comm]

/-- The linear unit pulse also holds to the left of zero. -/
theorem signedWave_unit (a : ℤ) : signedWave a (a + 1) = 2 * a + 1 := by
  rw [signedWave_eq_gap_mul_sum, add_sub_cancel_left, one_mul, two_mul]
  abel

/-- The sum of actual unit pulses when starting anywhere in integer space. -/
theorem signedWave_eq_pulse_sum (a : ℤ) (n : ℕ) :
    signedWave a (a + n) = ∑ j ∈ Finset.range n, (2 * (a + (j : ℤ)) + 1) := by
  induction n with
  | zero => simp [signedWave]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← signedWave_join a (a + n) (a + n + 1),
        signedWave_unit, ih, Finset.sum_range_succ]

/-- Recover the sum from a nonzero gap, and the gap from a nonzero sum. -/
theorem signedWave_recover (a b : ℤ) :
    (b ≠ a → signedWave a b / (b - a) = b + a) ∧
    (b ≠ -a → signedWave a b / (b + a) = b - a) := by
  rw [signedWave_eq_gap_mul_sum]
  constructor
  · intro hn
    exact Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr hn)
  · intro hn
    rw [mul_comm]
    exact Int.mul_ediv_cancel_left _ (fun h => hn (eq_neg_of_add_eq_zero_left h))

/-- Reflection exchanges the sum and gap of positive factors. The zero-gap row
still has the signed interval length `p + p`. -/
theorem reflected_factor_wave (p r : ℕ) :
    signedWave (-(p : ℤ)) r = signedWave p r ∧
    (r : ℤ) - (-(p : ℤ)) = (r : ℤ) + p ∧
    (p ≠ r → signedWave (-(p : ℤ)) r / ((r : ℤ) - p) = (r : ℤ) + p) := by
  have heq : signedWave (-(p : ℤ)) r = signedWave p r := by simp [signedWave_eq]
  refine ⟨heq, sub_neg_eq_add .., ?_⟩
  intro hn
  rw [heq]
  exact (signedWave_recover p r).1 (fun h => hn (Nat.cast_injective h.symm))

/-- The inclusive sum recovers both endpoints' sum even at a zero gap.
The inclusive sum here runs over their signed integer coordinates. -/
theorem sum_from_inclusive_pulses (a : ℤ) (n : ℕ) :
    2 * (∑ j ∈ Finset.range (n + 1), (a + (j : ℤ))) - signedWave a (a + n) =
      a + (a + n) := by
  rw [signedWave_eq_pulse_sum, Finset.sum_range_succ, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, two_mul]
  abel

/-- The endpoint sum using just the native interior reader for a positive gap. -/
theorem endpoint_sum_from_interior {p r : ℕ} (h : p < r) :
    (p : ℤ) + r = signedWave p r - 2 * (Topologies.PureBaseN.interiorGapSum p r : ℤ) := by
  rw [signedWave_nat h.le, trapezoidWaveSum, ite_eq_left h]
  push_cast
  abel

/-- Continue the inclusive interval from -p through r to recover the
prime-difference coordinate. The formula remains valid for equal endpoints. -/
theorem reflected_gap_from_inclusive (p r : ℕ) :
    (r : ℤ) - p = 2 * (∑ j ∈ Finset.range (p + r + 1), (-(p : ℤ) + (j : ℤ))) -
      signedWave p r := by
  have h := sum_from_inclusive_pulses (-(p : ℤ)) (p + r)
  have endpoint : -(p : ℤ) + ((p + r : ℕ) : ℤ) = (r : ℤ) := by simp
  rw [endpoint, (reflected_factor_wave p r).1] at h
  rw [h]
  abel

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
