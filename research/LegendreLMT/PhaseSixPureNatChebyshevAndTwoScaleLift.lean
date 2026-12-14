module

public import PhaseFiveFTDMDecoderAndBandReversibility

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The upper rational Wallis pincer after clearing its denominator. -/
theorem phaseSix_wallis_upper (n : ℕ) :
    n.centralBinom ^ 2 * (3*n+1) ≤ 16^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have hp : 0 < (n+1)^2 := by positivity
    have polynomial :
        (2*n+1)^2*(3*(n+1)+1) ≤ 4*(n+1)^2*(3*n+1) := by
      nlinarith
    have scaled :
        (n+1)^2*((n+1).centralBinom^2*(3*(n+1)+1)) ≤
          (n+1)^2*(16^(n+1)) := by
      calc
        _ = ((n+1)*(n+1).centralBinom)^2*(3*(n+1)+1) := by ring
        _ = (4*n.centralBinom^2)*((2*n+1)^2*(3*(n+1)+1)) := by
          rw [hrec]; ring
        _ ≤ (4*n.centralBinom^2)*(4*(n+1)^2*(3*n+1)) :=
          Nat.mul_le_mul_left _ polynomial
        _ = (16*(n+1)^2)*(n.centralBinom^2*(3*n+1)) := by ring
        _ ≤ (16*(n+1)^2)*(16^n) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
    by_contra! bad
    exact (not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_left bad hp)

/-- The lower rational Wallis pincer. The starting index is one. -/
theorem phaseSix_wallis_lower (n : ℕ) (hn : 1 ≤ n) :
    16^n ≤ n.centralBinom^2*(4*n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom]
  | succ n hn ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have hp : 0 < (n+1)^2 := by positivity
    have polynomial :
        4*n*(n+1) ≤ (2*n+1)^2 := by nlinarith
    have scaled :
        (n+1)^2*(16^(n+1)) ≤
          (n+1)^2*((n+1).centralBinom^2*(4*(n+1))) := by
      calc
        _ = (16*(n+1)^2)*(16^n) := by rw [pow_succ]; ring
        _ ≤ (16*(n+1)^2)*(n.centralBinom^2*(4*n)) :=
          Nat.mul_le_mul_left _ ih
        _ ≤ 16*n.centralBinom^2*((2*n+1)^2*(n+1)) := by
          nlinarith [Nat.mul_le_mul_left (16*n.centralBinom^2) polynomial]
        _ = ((n+1)*(n+1).centralBinom)^2*(4*(n+1)) := by
          rw [hrec]; ring
        _ = _ := by ring
    by_contra! bad
    exact (not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_left bad hp)

theorem phaseSix_wallis_pincer (n : ℕ) (hn : 1 ≤ n) :
    n.centralBinom^2*(3*n+1) ≤ 16^n ∧
      16^n ≤ n.centralBinom^2*(4*n) :=
  ⟨phaseSix_wallis_upper n, phaseSix_wallis_lower n hn⟩

/-- Two binary exponent brackets combine without a floating-point ruler. -/
theorem phaseSix_binary_tick_product (x y v w k : ℕ)
    (hxlo : 2^v ≤ x^(2^k)) (hxhi : x^(2^k) < 2^(v+1))
    (hylo : 2^w ≤ y^(2^k)) (hyhi : y^(2^k) < 2^(w+1)) :
    2^(v+w) ≤ (x*y)^(2^k) ∧ (x*y)^(2^k) < 2^(v+w+2) := by
  constructor
  · rw [mul_pow, pow_add]
    exact Nat.mul_le_mul hxlo hylo
  · rw [mul_pow, show v+w+2=(v+1)+(w+1) by ring, pow_add]
    calc
      x^(2^k)*y^(2^k) ≤ 2^(v+1)*y^(2^k) :=
        Nat.mul_le_mul_right _ hxhi.le
      _ < 2^(v+1)*2^(w+1) :=
        Nat.mul_lt_mul_of_pos_left hyhi (by positivity)

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
