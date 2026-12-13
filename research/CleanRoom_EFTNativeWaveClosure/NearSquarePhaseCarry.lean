module

public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

@[expose] public section

/-- Recenter the lower shell quotient at a source `p` with `N=p+s`.
The remaining address is the square residue of `s` modulo `p`. -/
theorem near_square_lower_quotient (p s : ℕ) (hp : 0 < p) :
    (p + s) ^ 2 / p = p + 2 * s + s ^ 2 / p := by
  have hid : (p + s) ^ 2 = s ^ 2 + (p + 2 * s) * p := by ring
  rw [hid, Nat.add_mul_div_right _ _ hp]
  ring

/-- The open shell upper endpoint has the same quotient base and an
additional square-phase carry. -/
theorem near_square_upper_quotient (p s : ℕ) (hp : 0 < p) :
    ((p + s) ^ 2 + 2 * (p + s)) / p =
      p + 2 * s + 2 + (s ^ 2 + 2 * s) / p := by
  have hid : (p + s) ^ 2 + 2 * (p + s) =
      (s ^ 2 + 2 * s) + (p + 2 * s + 2) * p := by ring
  rw [hid, Nat.add_mul_div_right _ _ hp]
  ring

/-- Quotient shear takes the square remainder before adding the shell
width. It never needs a floating approximation to the square root. -/
theorem near_square_rem_carry (p s : ℕ) (hp : 0 < p) :
    (s ^ 2 + 2 * s) / p = s ^ 2 / p + (s ^ 2 % p + 2 * s) / p := by
  have hdm := Nat.mod_add_div (s ^ 2) p
  have hid : s ^ 2 + 2 * s =
      (s ^ 2 % p + 2 * s) + (s ^ 2 / p) * p := by
    nlinarith
  rw [hid, Nat.add_mul_div_right _ _ hp]
  ring

/-- On the near-source band `s<p`, the square-phase carry has only
three possible values, independently of the primality of `p`. -/
theorem near_square_rem_carry_le_two (p s : ℕ) (hp : 0 < p)
    (hs : s < p) :
    (s ^ 2 % p + 2 * s) / p ≤ 2 := by
  have hr : s ^ 2 % p < p := Nat.mod_lt _ hp
  have hlt : s ^ 2 % p + 2 * s < 3 * p := by nlinarith
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr hlt)

/-- Exact two-to-four-slot near cofactor window, with its quadratic
residue phase retained as an integer coordinate. -/
theorem near_square_window_width (p s : ℕ) (hp : 0 < p) :
    ((p + s) ^ 2 + 2 * (p + s)) / p =
      (p + s) ^ 2 / p + 2 + (s ^ 2 % p + 2 * s) / p := by
  rw [near_square_lower_quotient p s hp,
      near_square_upper_quotient p s hp,
      near_square_rem_carry p s hp]
  ring

/-- The exact signed quotient error is the difference of two physical
remainders. This retains their phase instead of assigning independent
one-unit errors to the two endpoints. -/
theorem quotient_window_signed_phase (L H p : ℕ) :
    (p : ℤ) * (((L + H) / p : ℕ) : ℤ) -
        (p : ℤ) * ((L / p : ℕ) : ℤ) - (H : ℤ) =
      ((L % p : ℕ) : ℤ) - (((L + H) % p : ℕ) : ℤ) := by
  have hL := Nat.mod_add_div L p
  have hU := Nat.mod_add_div (L + H) p
  have hLz : ((L % p : ℕ) : ℤ) +
      (p : ℤ) * ((L / p : ℕ) : ℤ) = (L : ℤ) := by
    exact_mod_cast hL
  have hUz : (((L + H) % p : ℕ) : ℤ) +
      (p : ℤ) * (((L + H) / p : ℕ) : ℤ) = ((L + H : ℕ) : ℤ) := by
    exact_mod_cast hU
  simp only [Nat.cast_add] at hUz
  nlinarith

/-- Each source's centered phase discrepancy is strictly smaller than
one source period. Any summed bound must still use the coupled placements. -/
theorem quotient_window_signed_phase_lt_period (L H p : ℕ) (hp : 0 < p) :
    -(p : ℤ) <
        (p : ℤ) * (((L + H) / p : ℕ) : ℤ) -
          (p : ℤ) * ((L / p : ℕ) : ℤ) - (H : ℤ) ∧
    (p : ℤ) * (((L + H) / p : ℕ) : ℤ) -
          (p : ℤ) * ((L / p : ℕ) : ℤ) - (H : ℤ) < (p : ℤ) := by
  rw [quotient_window_signed_phase]
  have hL : L % p < p := Nat.mod_lt _ hp
  have hU : (L + H) % p < p := Nat.mod_lt _ hp
  have hLz : ((L % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hL
  have hUz : (((L + H) % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hU
  have hL0 : 0 ≤ ((L % p : ℕ) : ℤ) := by exact_mod_cast (Nat.zero_le (L % p))
  have hU0 : 0 ≤ (((L + H) % p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.zero_le ((L + H) % p))
  constructor <;> nlinarith

/-- The two-to-four-slot near-source cell and each bank strike retain
the same physical `p*d` quotient-shear coordinate. -/
theorem near_square_coupled_strike_profile (p s d : ℕ)
    (hp : 0 < p) (hd : 0 < d) :
    ((Finset.Ioc ((p + s) ^ 2 / p)
      (((p + s) ^ 2 + 2 * (p + s)) / p)).filter (fun u => d ∣ u)).card =
        ((p + s) ^ 2 + 2 * (p + s)) / (p * d) -
          (p + s) ^ 2 / (p * d) ∧
    ((p + s) ^ 2 + 2 * (p + s)) / p =
      (p + s) ^ 2 / p + 2 + (s ^ 2 % p + 2 * s) / p := by
  constructor
  · have hq : (p + s) ^ 2 / p ≤
        ((p + s) ^ 2 + 2 * (p + s)) / p :=
        Nat.div_le_div_right (Nat.le_add_right _ _)
    rw [divisible_Ioc_card_eq _ _ _ hq hd]
    have hU := lifted_quotient_eq
      ((p + s) ^ 2 + 2 * (p + s)) p d hp hd
    have hL := lifted_quotient_eq ((p + s) ^ 2) p d hp hd
    simpa only [Nat.mul_comm] using congrArg₂ (· - ·) hU.symm hL.symm
  · exact near_square_window_width p s hp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
