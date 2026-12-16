import Goldbach.Research.CubicRSC.OddReturn
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Lemniscate Ouroboros: Rational Compass Power Folding & Exact Squarefree-Scale Parity Law

Pure discrete (`ℕ` / `ℤ` / `ℚ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room
companion formalizing the algebraic engine behind Jesse Shaffer & Astra's Chapter 06
*Lemniscate Ouroboros* and the Newton-Shadow reciprocal scale fold (`x = D · T²`):

1. **Lemniscate Ouroboros Rational Compass (`ouroborosT`, `ouroborosCircleX`, `ouroborosCircleY`):**
   - `ouroborosT d u := (u - d) / (u + d)` over `ℚ` (`d, u : ℕ`).
   - Horizontal reciprocal sign-flip (`ouroborosT_swap`): `t(u, d) = -t(d, u)`.
   - Radial scale invariance (`ouroborosT_scale`): `t(c * d, c * u) = t(d, u)` for `0 < c`.
   - Vertical all-`k` rational power-tower folding (`ouroborosT_pow_all_k`):
     `t(d^k, u^k) = ((1 + t)^k - (1 - t)^k) / ((1 + t)^k + (1 - t)^k)` for every `k : ℕ`,
     with explicit closed forms at `k = 2, 3, 5` coupling directly into the `2 / 3 / 5` ladder.
   - Unit-circle `#085` Crescent projection (`ouroboros_unit_circle`, `ouroborosCircleY_eq_ratio`):
     `(2t / (1 + t²))² + ((1 - t²) / (1 + t²))² = 1` and `(1 - t²) / (1 + t²) = 2du / (d² + u²)`.
   - Exact bridge to promoted `Goldbach.Research.CubicRSC.OddReturn` (`ouroborosT_eq_oddReturn_ratio`):
     for `(d, u) ∈ factorPairs 2 N` with `encode N (d, u) = (δ, y)`, `t(d, u) = y / (N + δ)`.

2. **Exact Squarefree-Scale Ouroboros Parity Law (`ouroborosSqfParitySum`):**
   - For every non-square `x = D · T²` (`Squarefree D`, `2 ≤ D`, `1 ≤ T`), define the short-pair
     count `halfDivisors m := m.divisors.card / 2` and squarefree-scale fold
     `ouroborosSqfParitySum D T := ∑ e ∈ T.divisors.filter Squarefree, halfDivisors (D * (T / e)^2)`.
   - **Multi-prime squarefree kernel vanishes identically at every scale (`halfDivisors_even_of_two_primes`):**
     if `2 ≤ D.primeFactors.card`, then `halfDivisors (D * s^2) % 2 = 0` for all `s ≥ 1`, hence
     `ouroborosSqfParitySum D T % 2 = 0`.
   - **Prime kernel exact parity (`halfDivisors_prime_mul_sq_mod_two`):**
     for `p.Prime` and `s ≥ 1`, `halfDivisors (p * s^2) % 2 = (s.factorization p + 1) % 2`.
   - **Exact Squarefree-Scale Annihilation (`ouroboros_sqf_parity_iff_odd_prime_power`):**
     `ouroborosSqfParitySum D T % 2 = 1 ↔ ∃ p a, p.Prime ∧ D = p ∧ T = p ^ a`
     (kills EVERY composite with two distinct prime factors, including `p * a^4`, leaving ONLY
     odd prime powers `p^(2a+1)`, with `ouroborosSqfParitySum p 1 = 1` for every prime `p`).
   - **Shell Cutoff Uniqueness (`ouroboros_prime_kernel_unique_in_shell`):**
     each prime kernel `p` occurs at most once as `p * a^2` inside `(N^2, N^2 + 2*N)`, and any
     unfolded residue `a > c` forces `p * (c + 1)^2 ≤ N^2 + 2*N`.
-/

namespace ExactFlickerTheorem.Research.LemniscateOuroboros

open Finset CubicRSCTrapezoidGrammar
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

-- ============================================================================
-- Section 1: Lemniscate Ouroboros Rational Compass & All-k Power Folding
-- ============================================================================

/-- Signed rational Ouroboros compass reading `t(d, u) = (u - d) / (u + d)`. -/
def ouroborosT (d u : ℕ) : ℚ :=
  ((u : ℚ) - (d : ℚ)) / ((u : ℚ) + (d : ℚ))

/-- Horizontal unit-circle coordinate `X(t) = 2t / (1 + t²)`. -/
def ouroborosCircleX (t : ℚ) : ℚ :=
  (2 * t) / (1 + t ^ 2)

/-- Vertical unit-circle coordinate `Y(t) = (1 - t²) / (1 + t²)`. -/
def ouroborosCircleY (t : ℚ) : ℚ :=
  (1 - t ^ 2) / (1 + t ^ 2)

/-- Horizontal reciprocal exchange `d ↔ u` flips the sign of `t`. -/
theorem ouroborosT_swap (d u : ℕ) :
    ouroborosT u d = -ouroborosT d u := by
  unfold ouroborosT
  ring

/-- Radial scale invariance: multiplying both factors by any positive `c` preserves `t`. -/
theorem ouroborosT_scale {c d u : ℕ} (hc : 0 < c) :
    ouroborosT (c * d) (c * u) = ouroborosT d u := by
  unfold ouroborosT
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)
  push_cast
  by_cases hdu : (u : ℚ) + (d : ℚ) = 0
  · have hmul : (c : ℚ) * (u : ℚ) + (c : ℚ) * (d : ℚ) = 0 := by
      calc (c : ℚ) * (u : ℚ) + (c : ℚ) * (d : ℚ)
          = (c : ℚ) * ((u : ℚ) + (d : ℚ)) := by ring
        _ = 0 := by rw [hdu, mul_zero]
    rw [hdu, hmul, div_zero, div_zero]
  · field_simp [hcq, hdu]

/-- Auxiliary: `1 + t = 2u / (u + d)` and `1 - t = 2d / (u + d)` when `0 < d + u`. -/
theorem one_add_sub_ouroborosT {d u : ℕ} (hdu : 0 < d + u) :
    1 + ouroborosT d u = (2 * (u : ℚ)) / ((u : ℚ) + (d : ℚ)) ∧
    1 - ouroborosT d u = (2 * (d : ℚ)) / ((u : ℚ) + (d : ℚ)) := by
  unfold ouroborosT
  have hne : (u : ℚ) + (d : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (d : ℚ) + (u : ℚ) := by exact_mod_cast hdu
    linarith
  constructor
  · field_simp [hne]; ring
  · field_simp [hne]; ring

/-- Vertical power-tower folding for EVERY `k : ℕ`:
    `t(d^k, u^k) = ((1 + t)^k - (1 - t)^k) / ((1 + t)^k + (1 - t)^k)`. -/
theorem ouroborosT_pow_all_k {d u : ℕ} (hdu : 0 < d + u) (k : ℕ) :
    ouroborosT (d ^ k) (u ^ k) =
      ((1 + ouroborosT d u) ^ k - (1 - ouroborosT d u) ^ k) /
      ((1 + ouroborosT d u) ^ k + (1 - ouroborosT d u) ^ k) := by
  obtain ⟨hadd, hsub⟩ := one_add_sub_ouroborosT hdu
  rw [hadd, hsub]
  unfold ouroborosT
  set s : ℚ := (u : ℚ) + (d : ℚ)
  have hs : s ≠ 0 := by
    have : (0 : ℚ) < (d : ℚ) + (u : ℚ) := by exact_mod_cast hdu
    linarith
  have hsk : s ^ k ≠ 0 := pow_ne_zero k hs
  have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [div_pow, div_pow, mul_pow, mul_pow]
  have hnum :
      (2 : ℚ) ^ k * (u : ℚ) ^ k / s ^ k - (2 : ℚ) ^ k * (d : ℚ) ^ k / s ^ k =
      ((2 : ℚ) ^ k / s ^ k) * ((u : ℚ) ^ k - (d : ℚ) ^ k) := by ring
  have hden :
      (2 : ℚ) ^ k * (u : ℚ) ^ k / s ^ k + (2 : ℚ) ^ k * (d : ℚ) ^ k / s ^ k =
      ((2 : ℚ) ^ k / s ^ k) * ((u : ℚ) ^ k + (d : ℚ) ^ k) := by ring
  rw [hnum, hden]
  have hfac : (2 : ℚ) ^ k / s ^ k ≠ 0 := div_ne_zero h2k hsk
  push_cast
  rw [mul_div_mul_left _ _ hfac]

/-- Explicit closed forms on the `2 / 3 / 5` ladder (`k = 2, 3, 5`). -/
theorem ouroborosT_pow_two_three_five {d u : ℕ} (hdu : 0 < d + u) :
    let t := ouroborosT d u
    ouroborosT (d ^ 2) (u ^ 2) = ouroborosCircleX t ∧
    ouroborosT (d ^ 3) (u ^ 3) = (3 * t + t ^ 3) / (1 + 3 * t ^ 2) ∧
    ouroborosT (d ^ 5) (u ^ 5) =
      (5 * t + 10 * t ^ 3 + t ^ 5) / (1 + 10 * t ^ 2 + 5 * t ^ 4) := by
  dsimp only
  set t := ouroborosT d u
  have h2 := ouroborosT_pow_all_k hdu 2
  have h3 := ouroborosT_pow_all_k hdu 3
  have h5 := ouroborosT_pow_all_k hdu 5
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]; unfold ouroborosCircleX
    have hnum : (1 + t) ^ 2 - (1 - t) ^ 2 = 2 * (2 * t) := by ring
    have hden : (1 + t) ^ 2 + (1 - t) ^ 2 = 2 * (1 + t ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  · rw [h3]
    have hnum : (1 + t) ^ 3 - (1 - t) ^ 3 = 2 * (3 * t + t ^ 3) := by ring
    have hden : (1 + t) ^ 3 + (1 - t) ^ 3 = 2 * (1 + 3 * t ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  · rw [h5]
    have hnum : (1 + t) ^ 5 - (1 - t) ^ 5 = 2 * (5 * t + 10 * t ^ 3 + t ^ 5) := by ring
    have hden : (1 + t) ^ 5 + (1 - t) ^ 5 = 2 * (1 + 10 * t ^ 2 + 5 * t ^ 4) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]

/-- Rational unit-circle identity (`#085` Crescent / Hilbert-90): `X(t)² + Y(t)² = 1`. -/
theorem ouroboros_unit_circle (t : ℚ) :
    ouroborosCircleX t ^ 2 + ouroborosCircleY t ^ 2 = 1 := by
  unfold ouroborosCircleX ouroborosCircleY
  have hne : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- The vertical unit-circle coordinate equals the exact reciprocal ratio `2du / (d² + u²)`. -/
theorem ouroborosCircleY_eq_ratio {d u : ℕ} (hdu : 0 < d + u) :
    ouroborosCircleY (ouroborosT d u) =
      (2 * (d : ℚ) * (u : ℚ)) / ((d : ℚ) ^ 2 + (u : ℚ) ^ 2) := by
  unfold ouroborosCircleY ouroborosT
  have hs : (u : ℚ) + (d : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (d : ℚ) + (u : ℚ) := by exact_mod_cast hdu
    linarith
  have hsq : (d : ℚ) ^ 2 + (u : ℚ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℚ) < (d : ℚ) + (u : ℚ) := by exact_mod_cast hdu
    nlinarith [sq_nonneg ((d : ℚ) - (u : ℚ))]
  field_simp [hs, hsq]
  ring

/-- Exact bridge to promoted `Goldbach.Research.CubicRSC.OddReturn`:
    for `(d, u) ∈ factorPairs 2 N` with `encode N (d, u) = (δ, y)`, `t(d, u) = y / (N + δ)`. -/
theorem ouroborosT_eq_oddReturn_ratio {N d u δ y : ℕ}
    (ha : (d, u) ∈ factorPairs 2 N) (he : encode N (d, u) = (δ, y)) :
    ouroborosT d u = (y : ℚ) / ((N : ℚ) + (δ : ℚ)) := by
  obtain ⟨hδ, hdy, hu, _⟩ := return_sides ha he
  unfold ouroborosT
  have hNd : (N : ℚ) + (δ : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ (δ : ℚ) := by exact_mod_cast hδ
    have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
    linarith
  have hsub : (u : ℚ) - (d : ℚ) = 2 * (y : ℚ) := by
    have h1 : (d : ℚ) + (y : ℚ) = (N : ℚ) + (δ : ℚ) := by exact_mod_cast hdy
    have h2 : (u : ℚ) = (N : ℚ) + (δ : ℚ) + (y : ℚ) := by exact_mod_cast hu
    linarith
  have hadd : (u : ℚ) + (d : ℚ) = 2 * ((N : ℚ) + (δ : ℚ)) := by
    have h1 : (d : ℚ) + (y : ℚ) = (N : ℚ) + (δ : ℚ) := by exact_mod_cast hdy
    have h2 : (u : ℚ) = (N : ℚ) + (δ : ℚ) + (y : ℚ) := by exact_mod_cast hu
    linarith
  rw [hsub, hadd, mul_div_mul_left _ _ (by norm_num)]

-- ============================================================================
-- Section 2: Exact Squarefree-Scale Ouroboros Parity Law (`x = D · T²`)
-- ============================================================================

/-- Half the divisor count (for any non-square `m`, exact count of short factor pairs). -/
def halfDivisors (m : ℕ) : ℕ :=
  m.divisors.card / 2

/-- Squarefree-scale Ouroboros parity sum over `e ∣ T` with `Squarefree e`. -/
def ouroborosSqfParitySum (D T : ℕ) : ℕ :=
  ∑ e ∈ T.divisors.filter Squarefree, halfDivisors (D * (T / e) ^ 2)

/-- Helper: for a squarefree `D` and `r ∈ D.primeFactors`, `D.factorization r = 1`. -/
private lemma squarefree_factorization_eq_one {D r : ℕ}
    (hD : Squarefree D) (hr : r ∈ D.primeFactors) : D.factorization r = 1 := by
  have hD0 : D ≠ 0 := hD.ne_zero
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hpos : 1 ≤ D.factorization r :=
    Nat.Prime.factorization_pos_of_dvd hrp hD0 (Nat.dvd_of_mem_primeFactors hr)
  have hle : D.factorization r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsq : r * r ∣ D := by
      rw [← sq]
      exact (hrp.pow_dvd_iff_le_factorization hD0).mpr hgt
    exact hrp.ne_one (Nat.isUnit_iff.mp (hD r hsq))
  exact le_antisymm hle hpos

/-- Helper: factorization of `D * s^2` at any prime `r` is `D.factorization r + 2 * s.factorization r`. -/
private lemma factorization_mul_sq {D s : ℕ} (hD0 : D ≠ 0) (hs0 : s ≠ 0) (r : ℕ) :
    (D * s ^ 2).factorization r = D.factorization r + 2 * s.factorization r := by
  rw [Nat.factorization_mul hD0 (pow_ne_zero 2 hs0), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- Every non-square `D * s^2` (`Squarefree D`, `2 ≤ D`, `1 ≤ s`) has even divisor count. -/
theorem two_dvd_card_divisors_sqfree_mul_sq {D s : ℕ}
    (hD : Squarefree D) (hD2 : 2 ≤ D) (hs : 1 ≤ s) :
    2 ∣ (D * s ^ 2).divisors.card := by
  have hD0 : D ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  have hm0 : D * s ^ 2 ≠ 0 := mul_ne_zero hD0 (pow_ne_zero 2 hs0)
  rw [Nat.card_divisors hm0]
  obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by linarith)
  have hp_mem : p ∈ (D * s ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpD (s ^ 2), hm0⟩
  have hpD_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hD0⟩
  have hfac : (D * s ^ 2).factorization p + 1 = 2 * (s.factorization p + 1) := by
    rw [factorization_mul_sq hD0 hs0 p, squarefree_factorization_eq_one hD hpD_mem]
    ring
  exact dvd_trans ⟨s.factorization p + 1, hfac⟩ (Finset.dvd_prod_of_mem _ hp_mem)

/-- Multi-prime squarefree kernel (`∃ p ≠ q` prime dividing `D`):
    `4 ∣ #(D * s^2).divisors`, so `halfDivisors (D * s^2)` is EVEN at EVERY scale `s ≥ 1`! -/
theorem halfDivisors_even_of_two_primes {D s p q : ℕ}
    (hD : Squarefree D) (hs : 1 ≤ s)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpD : p ∣ D) (hqD : q ∣ D) :
    halfDivisors (D * s ^ 2) % 2 = 0 := by
  have hD0 : D ≠ 0 := hD.ne_zero
  have hs0 : s ≠ 0 := by linarith
  have hm0 : D * s ^ 2 ≠ 0 := mul_ne_zero hD0 (pow_ne_zero 2 hs0)
  have h4 : 4 ∣ (D * s ^ 2).divisors.card := by
    rw [Nat.card_divisors hm0]
    have hp_mem : p ∈ (D * s ^ 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpD (s ^ 2), hm0⟩
    have hq_mem : q ∈ (D * s ^ 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left hqD (s ^ 2), hm0⟩
    have hpD_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hD0⟩
    have hqD_mem : q ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqD, hD0⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ (D * s ^ 2).primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hp_mem
      · rw [Finset.mem_singleton.mp hx']; exact hq_mem
    have hprod_dvd :
        (∏ r ∈ ({p, q} : Finset ℕ), ((D * s ^ 2).factorization r + 1)) ∣
        (∏ r ∈ (D * s ^ 2).primeFactors, ((D * s ^ 2).factorization r + 1)) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_pair hpq] at hprod_dvd
    have hfp : (D * s ^ 2).factorization p + 1 = 2 * (s.factorization p + 1) := by
      rw [factorization_mul_sq hD0 hs0 p, squarefree_factorization_eq_one hD hpD_mem]; ring
    have hfq : (D * s ^ 2).factorization q + 1 = 2 * (s.factorization q + 1) := by
      rw [factorization_mul_sq hD0 hs0 q, squarefree_factorization_eq_one hD hqD_mem]; ring
    have h4pair : 4 ∣ ((D * s ^ 2).factorization p + 1) * ((D * s ^ 2).factorization q + 1) := by
      rw [hfp, hfq]
      exact ⟨(s.factorization p + 1) * (s.factorization q + 1), by ring⟩
    exact dvd_trans h4pair hprod_dvd
  rcases h4 with ⟨k, hk⟩
  unfold halfDivisors
  rw [hk]
  have hdiv : 4 * k / 2 = 2 * k := by
    have : 4 * k = 2 * (2 * k) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [hdiv]
  exact Nat.mul_mod_right 2 k

/-- Corollary: for any multi-prime squarefree kernel `D`, the entire Ouroboros squarefree-scale
    parity sum vanishes identically mod 2 for EVERY `T ≥ 1`. -/
theorem ouroborosSqfParitySum_even_of_two_primes {D T p q : ℕ}
    (hD : Squarefree D) (hT : 1 ≤ T)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpD : p ∣ D) (hqD : q ∣ D) :
    ouroborosSqfParitySum D T % 2 = 0 := by
  unfold ouroborosSqfParitySum
  have hall : ∀ e ∈ T.divisors.filter Squarefree, halfDivisors (D * (T / e) ^ 2) % 2 = 0 := by
    intro e he
    have he_dvd : e ∣ T := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have hT0 : T ≠ 0 := by linarith
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (by linarith)
    have hle : e ≤ T := Nat.le_of_dvd (by linarith) he_dvd
    have hquot : 1 ≤ T / e := Nat.div_pos hle he_pos
    exact halfDivisors_even_of_two_primes hD hquot hp hq hpq hpD hqD
  have hsum : (∑ e ∈ T.divisors.filter Squarefree, halfDivisors (D * (T / e) ^ 2)) % 2 =
      (∑ e ∈ T.divisors.filter Squarefree, halfDivisors (D * (T / e) ^ 2) % 2) % 2 := by
    rw [Finset.sum_nat_mod]
  rw [hsum, Finset.sum_eq_zero hall]
  rfl

/-- Helper: a product of odd natural numbers is odd. -/
private lemma prod_mod_two_eq_one {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ r ∈ S, f r % 2 = 1) : (∏ r ∈ S, f r) % 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert r S hr ih =>
    rw [Finset.prod_insert hr, Nat.mul_mod,
        hf r (Finset.mem_insert_self r S),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-- Prime kernel exact parity: for `p.Prime` and `s ≥ 1`,
    `halfDivisors (p * s^2) % 2 = (s.factorization p + 1) % 2`. -/
theorem halfDivisors_prime_mul_sq_mod_two {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    halfDivisors (p * s ^ 2) % 2 = (s.factorization p + 1) % 2 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hs0 : s ≠ 0 := by linarith
  have hm0 : p * s ^ 2 ≠ 0 := mul_ne_zero hp0 (pow_ne_zero 2 hs0)
  have hp_mem : p ∈ (p * s ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p (s ^ 2), hm0⟩
  have hcard : (p * s ^ 2).divisors.card =
      2 * ((s.factorization p + 1) *
        ∏ r ∈ (p * s ^ 2).primeFactors.erase p, ((p * s ^ 2).factorization r + 1)) := by
    rw [Nat.card_divisors hm0, ← Finset.mul_prod_erase _ _ hp_mem]
    have hfp : (p * s ^ 2).factorization p + 1 = 2 * (s.factorization p + 1) := by
      rw [factorization_mul_sq hp0 hs0 p, hp.factorization_self]; ring
    rw [hfp]; ring
  unfold halfDivisors
  rw [hcard, Nat.mul_div_right _ (by norm_num), Nat.mul_mod]
  have hodd :
      (∏ r ∈ (p * s ^ 2).primeFactors.erase p, ((p * s ^ 2).factorization r + 1)) % 2 = 1 := by
    apply prod_mod_two_eq_one
    intro r hr
    have hrne : r ≠ p := (Finset.mem_erase.mp hr).1
    rw [factorization_mul_sq hp0 hs0 r, hp.factorization, Finsupp.single_eq_of_ne hrne, zero_add]
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add]
  rw [hodd, mul_one, Nat.mod_mod]

/-- If `T` has ANY prime factor `q ≠ p`, pairing `e ↔ q * e` on `T.divisors.filter Squarefree`
    cancels every term mod 2 (including `x = p * a^4`, `p^3 * q^2`, etc.)! -/
theorem ouroborosSqfParitySum_even_of_other_prime {p T q : ℕ}
    (hp : p.Prime) (hT : 1 ≤ T) (hq : q.Prime) (hqp : q ≠ p) (hqT : q ∣ T) :
    ouroborosSqfParitySum p T % 2 = 0 := by
  have hT0 : T ≠ 0 := by linarith
  set S := T.divisors.filter Squarefree
  set S0 := S.filter (fun e => ¬ q ∣ e)
  set S1 := S.filter (fun e => q ∣ e)
  have hsplit : ∑ e ∈ S, halfDivisors (p * (T / e) ^ 2) =
      (∑ e ∈ S1, halfDivisors (p * (T / e) ^ 2)) +
      (∑ e ∈ S0, halfDivisors (p * (T / e) ^ 2)) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun e => q ∣ e) _).symm
  -- Bijection `e ↦ q * e` from `S0` onto `S1`, preserving `(T / e).factorization p`!
  have hbij : ∑ e ∈ S1, (halfDivisors (p * (T / e) ^ 2) % 2) =
      ∑ e ∈ S0, (halfDivisors (p * (T / e) ^ 2) % 2) := by
    symm
    refine Finset.sum_nbij (fun e => q * e) ?_ ?_ ?_ ?_
    · intro e he
      have heS := (Finset.mem_filter.mp he).1
      have hnq : ¬ q ∣ e := (Finset.mem_filter.mp he).2
      have heT : e ∣ T := (Nat.mem_divisors.mp (Finset.mem_filter.mp heS).1).1
      have heSqf : Squarefree e := (Finset.mem_filter.mp heS).2
      have hcop : q.Coprime e := hq.coprime_iff_not_dvd.mpr hnq
      have hqeT : q * e ∣ T := hcop.mul_dvd_of_dvd_of_dvd hqT heT
      have hqeSqf : Squarefree (q * e) :=
        (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, heSqf⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqeT, hT0⟩, hqeSqf⟩, dvd_mul_right q e⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hq.pos hab
    · intro y hy
      have hyS := (Finset.mem_filter.mp hy).1
      have hqy : q ∣ y := (Finset.mem_filter.mp hy).2
      have hyT : y ∣ T := (Nat.mem_divisors.mp (Finset.mem_filter.mp hyS).1).1
      have hySqf : Squarefree y := (Finset.mem_filter.mp hyS).2
      rcases hqy with ⟨e, rfl⟩
      have hnq : ¬ q ∣ e := by
        intro hqe
        rcases hqe with ⟨m, rfl⟩
        have hqq : q * q ∣ q * (q * m) := ⟨m, by ring⟩
        exact hq.ne_one (Nat.isUnit_iff.mp (hySqf q hqq))
      have heT : e ∣ T := dvd_trans (dvd_mul_left e q) hyT
      have heSqf : Squarefree e := hySqf.squarefree_of_dvd (dvd_mul_left e q)
      refine ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨heT, hT0⟩, heSqf⟩, hnq⟩, rfl⟩
    · intro e he
      have heS := (Finset.mem_filter.mp he).1
      have hnq : ¬ q ∣ e := (Finset.mem_filter.mp he).2
      have heT : e ∣ T := (Nat.mem_divisors.mp (Finset.mem_filter.mp heS).1).1
      have hcop : q.Coprime e := hq.coprime_iff_not_dvd.mpr hnq
      have hqeT : q * e ∣ T := hcop.mul_dvd_of_dvd_of_dvd hqT heT
      have hq1 : 1 ≤ T / e := Nat.div_pos (Nat.le_of_dvd (by linarith) heT) (Nat.pos_of_dvd_of_pos heT (by linarith))
      have hq2 : 1 ≤ T / (q * e) :=
        Nat.div_pos (Nat.le_of_dvd (by linarith) hqeT) (Nat.pos_of_dvd_of_pos hqeT (by linarith))
      rw [halfDivisors_prime_mul_sq_mod_two hp hq1, halfDivisors_prime_mul_sq_mod_two hp hq2]
      have hfac_eq : (T / e).factorization p = (T / (q * e)).factorization p := by
        have hm : T / e = q * (T / (q * e)) := by
          have h1 := Nat.mul_div_cancel' heT
          have h2 := Nat.mul_div_cancel' hqeT
          have h3 : e * (T / e) = e * (q * (T / (q * e))) := by
            calc e * (T / e) = T := h1
              _ = q * e * (T / (q * e)) := h2.symm
              _ = e * (q * (T / (q * e))) := by ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos heT (by linarith)) h3
        rw [hm, Nat.factorization_mul hq.ne_zero (by linarith), Finsupp.add_apply,
            hq.factorization, Finsupp.single_eq_of_ne hqp.symm, zero_add]
      rw [hfac_eq]
  unfold ouroborosSqfParitySum
  have hmod1 : (∑ e ∈ S1, halfDivisors (p * (T / e) ^ 2)) % 2 =
      (∑ e ∈ S1, halfDivisors (p * (T / e) ^ 2) % 2) % 2 := Finset.sum_nat_mod _ _ _
  have hmod0 : (∑ e ∈ S0, halfDivisors (p * (T / e) ^ 2)) % 2 =
      (∑ e ∈ S0, halfDivisors (p * (T / e) ^ 2) % 2) % 2 := Finset.sum_nat_mod _ _ _
  rw [hsplit, Nat.add_mod, hmod1, hmod0, hbij]
  set A := ∑ e ∈ S0, halfDivisors (p * (T / e) ^ 2) % 2
  have h2A : A % 2 + A % 2 = 2 * (A % 2) := by ring
  rw [h2A, Nat.mul_mod_right]

/-- For any odd prime power `x = p * (p^a)^2 = p^(2a + 1)` (`p.Prime`),
    the Ouroboros squarefree-scale parity sum is ALWAYS odd (`% 2 = 1`).
    In particular, at `a = 0` (`x = p` prime), `ouroborosSqfParitySum p 1 = 1`. -/
theorem ouroborosSqfParitySum_prime_pow_odd {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ouroborosSqfParitySum p (p ^ a) % 2 = 1 := by
  unfold ouroborosSqfParitySum
  cases a with
  | zero =>
    have hfilt : (1 : ℕ).divisors.filter Squarefree = {1} := by
      ext e
      simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ squarefree_one⟩⟩
    rw [pow_zero, hfilt, Finset.sum_singleton, Nat.div_one, one_pow, mul_one]
    have hcard : p.divisors.card = 2 := by
      rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    unfold halfDivisors
    rw [hcard]
  | succ k =>
    have hfilt : (p ^ (k + 1)).divisors.filter Squarefree = {1, p} := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨he_dvd, _⟩, he_sqf⟩
        rw [Nat.dvd_prime_pow hp] at he_dvd
        rcases he_dvd with ⟨j, _, rfl⟩
        cases j with
        | zero => exact Or.inl (pow_zero p)
        | succ j' =>
          cases j' with
          | zero => exact Or.inr (pow_one p)
          | succ j'' =>
            exfalso
            have hsq : p * p ∣ p ^ (j'' + 2) := by
              rw [← sq]; exact pow_dvd_pow p (by linarith)
            exact hp.ne_one (Nat.isUnit_iff.mp (he_sqf p hsq))
      · intro he
        rcases he with rfl | he
        · exact ⟨⟨one_dvd _, pow_ne_zero _ hp.ne_zero⟩, squarefree_one⟩
        · rw [he]
          exact ⟨⟨dvd_pow_self p (Nat.succ_ne_zero k), pow_ne_zero _ hp.ne_zero⟩, hp.squarefree⟩
    rw [hfilt, Finset.sum_pair hp.ne_one.symm, Nat.add_mod]
    have h1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    have hdiv1 : p ^ (k + 1) / 1 = p ^ (k + 1) := Nat.div_one _
    have hdivp : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv1, hdivp,
        halfDivisors_prime_mul_sq_mod_two hp h1,
        halfDivisors_prime_mul_sq_mod_two hp h2,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
    have hsum : ((k + 1 + 1) % 2 + (k + 1) % 2) % 2 = ((k + 1 + 1) + (k + 1)) % 2 :=
      (Nat.add_mod (k + 1 + 1) (k + 1) 2).symm
    rw [hsum]
    have hodd : k + 1 + 1 + (k + 1) = 2 * (k + 1) + 1 := by ring
    rw [hodd, Nat.mul_add_mod]

/-- Master Exact Squarefree-Scale Ouroboros Parity Classification:
    For EVERY squarefree `D ≥ 2` and EVERY `T ≥ 1` (covering EVERY non-square `x = D * T^2`),
    the squarefree-scale fold is odd iff `x = p^(2a + 1)` is an odd prime power! -/
theorem ouroboros_sqf_parity_iff_odd_prime_power {D T : ℕ}
    (hD : Squarefree D) (hD2 : 2 ≤ D) (hT : 1 ≤ T) :
    ouroborosSqfParitySum D T % 2 = 1 ↔ ∃ p a : ℕ, p.Prime ∧ D = p ∧ T = p ^ a := by
  constructor
  · intro hodd
    obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by linarith)
    -- Step 1: `D` must equal `p` (otherwise a second prime divides `D` -> sum is even!).
    have hDp : D = p := by
      rcases hpD with ⟨m, hm⟩
      have hm1 : m = 1 := by
        by_contra hm_ne
        have hm0 : m ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hm; linarith
        obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm_ne
        have hqD : q ∣ D := hm ▸ dvd_mul_of_dvd_right hqm p
        have hqp : p ≠ q := by
          intro heq
          subst heq
          have hsq : p * p ∣ D := by
            rcases hqm with ⟨r, rfl⟩
            exact ⟨r, by rw [hm]; ring⟩
          exact hp.ne_one (Nat.isUnit_iff.mp (hD p hsq))
        have heven := ouroborosSqfParitySum_even_of_two_primes hD hT hp hq hqp (hm ▸ dvd_mul_right p m) hqD
        linarith
      rw [hm, hm1, mul_one]
    subst D
    -- Step 2: Every prime dividing `T` must equal `p` (otherwise sum is even!), so `T = p ^ a`.
    have hall_p : ∀ q, q.Prime → q ∣ T → q = p := by
      intro q hq hqT
      by_contra hqp
      have heven := ouroborosSqfParitySum_even_of_other_prime hp hT hq hqp hqT
      linarith
    have hTpow : T = p ^ (T.factorization p) := by
      have hT0 : T ≠ 0 := by linarith
      have hprod := Nat.prod_factorization_pow_eq_self hT0
      rw [Finsupp.prod] at hprod
      have hsub : T.factorization.support ⊆ {p} := by
        intro q hq
        rw [Nat.support_factorization] at hq
        exact Finset.mem_singleton.mpr (hall_p q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
      rcases Finset.subset_singleton_iff.mp hsub with hempty | hsing
      · rw [hempty, Finset.prod_empty] at hprod
        rw [← hprod, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero]
      · rw [hsing, Finset.prod_singleton] at hprod
        exact hprod.symm
    exact ⟨p, T.factorization p, hp, rfl, hTpow⟩
  · rintro ⟨p, a, hp, rfl, rfl⟩
    exact ouroborosSqfParitySum_prime_pow_odd hp a

/-- Shell Cutoff Uniqueness (`N^2 < p * a^2 ≤ N^2 + 2*N`):
    1. Each prime kernel `p` occurs at most ONCE inside `(N^2, N^2 + 2*N)`.
    2. Any remaining unfolded residue `a > c` forces `p * (c + 1)^2 ≤ N^2 + 2*N`. -/
theorem ouroboros_prime_kernel_unique_in_shell {N p a₁ a₂ : ℕ}
    (hp : 1 ≤ p)
    (h1l : N * N < p * a₁ ^ 2) (h1u : p * a₁ ^ 2 ≤ N * N + 2 * N)
    (h2l : N * N < p * a₂ ^ 2) (h2u : p * a₂ ^ 2 ≤ N * N + 2 * N) :
    a₁ = a₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : a₁ + 1 ≤ a₂ := hlt
    have ha1_pos : 1 ≤ a₁ := by
      by_contra hz
      have ha0 : a₁ = 0 := by linarith
      rw [ha0, zero_pow (by norm_num), mul_zero] at h1l
      exact Nat.not_lt_zero _ h1l
    have hgap : p * (a₁ + 1) ^ 2 ≤ p * a₂ ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hsucc 2)
    have hpa1 : N < p * a₁ := by
      by_contra hle
      push Not at hle
      have hsq : (p * a₁) ^ 2 ≤ N * N := by rw [sq]; exact Nat.mul_le_mul hle hle
      have hpm : p * a₁ ^ 2 ≤ (p * a₁) ^ 2 := by
        calc p * a₁ ^ 2 = p * 1 * a₁ ^ 2 := by ring
          _ ≤ p * p * a₁ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hp)
          _ = (p * a₁) ^ 2 := by ring
      linarith
    have hdiff : p * (a₁ + 1) ^ 2 = p * a₁ ^ 2 + 2 * (p * a₁) + p := by ring
    nlinarith
  · have hsucc : a₂ + 1 ≤ a₁ := hgt
    have hgap : p * (a₂ + 1) ^ 2 ≤ p * a₁ ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hsucc 2)
    have hpa2 : N < p * a₂ := by
      by_contra hle
      push Not at hle
      have hsq : (p * a₂) ^ 2 ≤ N * N := by rw [sq]; exact Nat.mul_le_mul hle hle
      have hpm : p * a₂ ^ 2 ≤ (p * a₂) ^ 2 := by
        calc p * a₂ ^ 2 = p * 1 * a₂ ^ 2 := by ring
          _ ≤ p * p * a₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hp)
          _ = (p * a₂) ^ 2 := by ring
      linarith
    have hdiff : p * (a₂ + 1) ^ 2 = p * a₂ ^ 2 + 2 * (p * a₂) + p := by ring
    nlinarith

theorem ouroboros_cutoff_kernel_bound {N p a c : ℕ}
    (hu : p * a ^ 2 ≤ N * N + 2 * N) (hac : c < a) :
    p * (c + 1) ^ 2 ≤ N * N + 2 * N := by
  exact le_trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hac 2)) hu

end ExactFlickerTheorem.Research.LemniscateOuroboros

