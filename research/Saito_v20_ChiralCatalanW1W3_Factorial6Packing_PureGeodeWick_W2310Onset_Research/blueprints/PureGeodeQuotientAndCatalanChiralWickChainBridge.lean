import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Saito.Run37.CatalanGeodeW3

-- Batch19 chiralCatSum specialized to a singleton with unit numerator.
private def laneWeight (a n : ℕ) : ℚ :=
  if n % 4 = a then 1 / (n : ℚ)^2 else 0

-- The physical owner preserves or swaps the cofactor lane by its residue.
theorem legendre_flicker_binary_species_and_chiral_catalan_factorization
    (N z p q U : ℕ) (hp : z + 1 ≤ p) (hpq : p ≤ q)
    (hl : N*N < p*q) (hu : p*q ≤ U)
    (hs : U < (N+1)*(N+1)) (hc : U < (z+1)^3) :
    (p ≤ N ∧ N < q ∧ q < (z+1)^2) ∧
    (∀ a b c : ℕ, z+1 ≤ a → z+1 ≤ b → z+1 ≤ c → U < a*b*c) ∧
    (∀ u : ℤ, ((N:ℤ)+1)^2 + (u-(2*N+1)) = (N:ℤ)^2+u) ∧
    (∀ t : ℚ, t / ((p:ℚ)*(q:ℚ))^2 =
      (1 / (p:ℚ)^2) * (t / (q:ℚ)^2)) ∧
    ((p % 4 = 1 ∨ p % 4 = 3) → (q % 4 = 1 ∨ q % 4 = 3) →
      ((p*q) % 4 = 1 ↔ p % 4 = q % 4) ∧
      ((p*q) % 4 = 3 ↔ p % 4 ≠ q % 4) ∧
      laneWeight 1 (p*q) = (1 / (p:ℚ)^2) *
        (if p % 4 = 1 then laneWeight 1 q else laneWeight 3 q) ∧
      laneWeight 3 (p*q) = (1 / (p:ℚ)^2) *
        (if p % 4 = 1 then laneWeight 3 q else laneWeight 1 q)) := by
  have hpN : p ≤ N := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (le_trans h hpq))) (lt_of_le_of_lt hu hs)
  have hNq : N < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul (le_trans hpq h) h)) hl
  have hzq : q < (z+1)^2 := by
    by_contra! h
    have h' := Nat.mul_le_mul hp h
    rw [show (z+1)^3 = (z+1)*(z+1)^2 by ring] at hc
    exact (not_lt_of_ge (le_trans h' hu)) hc
  refine ⟨⟨hpN,hNq,hzq⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hcc
    calc U < (z+1)^3 := hc
         _ = (z+1)*(z+1)*(z+1) := by ring
         _ ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hcc
  · intro u
    push_cast
    ring
  · intro t
    simp [mul_pow, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

  · intro hp4 hq4
    have hprod : (p*q) % 4 = ((p%4)*(q%4)) % 4 := Nat.mul_mod p q 4
    rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;>
      norm_num [laneWeight, hprod, hp4, hq4, mul_pow, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm]

-- Twice the closed-form numerator on every positive rank; endpoint rank zero is one.
theorem universal_even_triangular_geode_upper_valid (r d : ℕ) :
    (0:ℤ) ≤ (Nat.choose (r-1) (d-2):ℤ) *
      ((r:ℤ)-d) * ((r:ℤ)-d-1) := by
  have hc : (0:ℤ) ≤ (Nat.choose (r-1) (d-2):ℤ) := by positivity
  rw [mul_assoc]
  apply mul_nonneg hc
  by_cases h : (r:ℤ) ≤ d
  · apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  · have h' : (d:ℤ)+1 ≤ r := Int.add_one_le_iff.mpr (lt_of_not_ge h)
    apply mul_nonneg <;> linarith

theorem geode_wick_catalan_surplus_forces_distinct_primes
    (L U P C peak count : ℚ) (hL : L ≤ P+C) (hU : C ≤ U)
    (hP : P ≤ peak*count) (hgap : U < L) :
    0 < P ∧ L-U ≤ peak*count := by
  constructor <;> linarith

theorem strict_lane_horizon_halving_bound (d H : ℕ) (h : 4*d ≤ H) :
    2*(2*d) ≤ H ∧ 2*d ≤ H := by
  constructor
  · simpa [← Nat.mul_assoc] using h
  · exact le_trans (Nat.mul_le_mul_right d (by norm_num : 2 ≤ 4)) h

end Saito.Run37.CatalanGeodeW3
