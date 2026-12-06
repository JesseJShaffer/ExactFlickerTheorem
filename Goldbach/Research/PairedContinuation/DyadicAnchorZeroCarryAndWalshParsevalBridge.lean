module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DyadicAnchorZeroCarryAndWalshParsevalBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-!
# `30-M2a` — Dyadic Anchor Zero-Carry, Product-Uniqueness Separation & Walsh–Parseval Bridge
Pure discrete (`ℕ / ℤ / ℚ`, `LAW-4` / `LAW-5`) promotion of `Saito v13` `W1` (`DYADIC.md`):
(1) `octave_bounds`, `dyadic_octave_log`, `dyadic_zero_carry_two_valuation`, `odd_dyadic_shell_choose`,
`binomial_two_valuation`, `square_clock`, `odd_slot_phase_clock`; (2) `V`/`plus`/`minus`/`energy`/`walsh`,
`parallelogram`, `walsh_parseval`; (3) universal `N ≥ 10` `(U/(L+1))^(2N) < L+1` & unique count decoding;
(4) `k = 5..15` receipts (`44,114`, `T = 47,229`, `[3,115, 3,115]`); (5) **`LMT-GUARD-20`** (`#410`). -/

-- SECTION 1: DYADIC OCTAVE BOUNDS, ZERO-CARRY 2-VALUATION & BINARY PHASE CLOCK
private theorem dyadic_gap {k : ℕ} (hk : 2 ≤ k) : (2 : ℕ) ^ (k + 1) < 2 ^ (2 * k) :=
  Nat.pow_lt_pow_right (by norm_num) (by linarith)
/-- Every dyadic shell address `m ∈ (2^(2k), 2^(2k) + 2^(k+1)]` (`k ≥ 2`) lies inside octave `2k`. -/
theorem octave_bounds {k m : ℕ} (hk : 2 ≤ k) (hl : 2 ^ (2 * k) < m) (hu : m ≤ 2 ^ (2 * k) + 2 ^ (k + 1)) :
    2 ^ (2 * k) ≤ m ∧ m < 2 ^ (2 * k + 1) := by
  refine ⟨Nat.le_of_lt hl, ?_⟩; have hgap : (2 : ℕ) ^ (k + 1) < 2 ^ (2 * k) := dyadic_gap hk
  rw [pow_succ, mul_two]; linarith
/-- Constant binary logarithm `Nat.log 2 m = 2 * k` across the dyadic shell (`k ≥ 2`). -/
theorem dyadic_octave_log {k m : ℕ} (hk : 2 ≤ k) (hl : 2 ^ (2 * k) < m) (hu : m ≤ 2 ^ (2 * k) + 2 ^ (k + 1)) :
    Nat.log 2 m = 2 * k :=
  let hb := octave_bounds hk hl hu; Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2
/-- Zero binary carry on `1 ≤ u ≤ 2^(k+1)` (`k ≥ 2`): `ν₂(2^(2k) + u) = ν₂(u)`. -/
theorem dyadic_zero_carry_two_valuation {k u : ℕ} (hk : 2 ≤ k) (hu1 : 1 ≤ u)
    (hu2 : u ≤ 2 ^ (k + 1)) : (2 ^ (2 * k) + u).factorization 2 = u.factorization 2 := by
  have hu0 : u ≠ 0 := Nat.ne_of_gt (by linarith : 0 < u)
  have hsum0 : 2 ^ (2 * k) + u ≠ 0 := Nat.ne_of_gt (by linarith [Nat.zero_le (2 ^ (2 * k))] : 0 < 2 ^ (2 * k) + u)
  have hdiv : 2 ^ (u.factorization 2) ∣ u := (Nat.prime_two.pow_dvd_iff_le_factorization hu0).mpr le_rfl
  have hpow_le : 2 ^ (u.factorization 2) ≤ u := Nat.le_of_dvd (by linarith : 0 < u) hdiv
  have hlt : u.factorization 2 < 2 * k := by
    by_contra hge
    have h1 : (2 : ℕ) ^ (2 * k) ≤ 2 ^ (u.factorization 2) := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_of_not_gt hge)
    linarith [dyadic_gap hk]
  have hle : u.factorization 2 ≤ (2 ^ (2 * k) + u).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hsum0).mp (dvd_add (Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)) hdiv)
  have hge : (2 ^ (2 * k) + u).factorization 2 ≤ u.factorization 2 := by
    by_contra hgt
    have hdvd_sum : 2 ^ (u.factorization 2 + 1) ∣ 2 ^ (2 * k) + u :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hsum0).mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
    exact Nat.not_succ_le_self (u.factorization 2) ((Nat.prime_two.pow_dvd_iff_le_factorization hu0).mp
      ((Nat.dvd_add_right (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hlt))).mp hdvd_sum))
  exact le_antisymm hge hle
/-- Oddness of the dyadic shell binomial `C(2^(2k) + 2^(k+1), 2^(k+1))` (`k ≥ 2`). -/
theorem odd_dyadic_shell_choose {k : ℕ} (hk : 2 ≤ k) :
    Odd ((2 ^ (2 * k) + 2 ^ (k + 1)).choose (2 ^ (k + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : 2 ^ (2 * (m + 2)) + 2 ^ (m + 2 + 1) = 2 ^ (m + 3) * (2 ^ (m + 1) + 1) := by
    rw [show 2 * (m + 2) = (m + 3) + (m + 1) by ring, show m + 2 + 1 = m + 3 by ring, pow_add 2 (m + 3) (m + 1)]; ring
  have hmod : Nat.choose (2 ^ (2 * (m + 2)) + 2 ^ (m + 2 + 1)) (2 ^ (m + 2 + 1)) ≡
      Nat.choose (2 ^ (m + 1) + 1) 1 [MOD 2] := by
    have h0 : Nat.choose (2 ^ (m + 3) * (2 ^ (m + 1) + 1)) (2 ^ (m + 3) * 1) ≡
        Nat.choose (2 ^ (m + 1) + 1) 1 [MOD 2] := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    rw [← htop, mul_one] at h0; exact h0
  rw [Nat.choose_one_right, Nat.ModEq] at hmod; rw [Nat.odd_iff, hmod, pow_succ', Nat.mul_add_mod]
/-- Blueprint `binomial_two_valuation`: zero 2-adic valuation of the dyadic shell binomial. -/
theorem binomial_two_valuation {k : ℕ} (hk : 2 ≤ k) :
    ((2 ^ (2 * k) + 2 ^ (k + 1)).choose (2 ^ (k + 1))).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (odd_dyadic_shell_choose hk).not_two_dvd_nat
/-- Blueprint `square_clock`: doubling the scale quadruples the square residue mod `q`. -/
theorem square_clock (a q : ℕ) : ((2 * a) ^ 2) % q = (4 * (a ^ 2 % q)) % q := by
  have h : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
  rw [h, Nat.mul_mod 4 (a ^ 2) q, Nat.mul_mod 4 (a ^ 2 % q) q, Nat.mod_mod (a ^ 2) q]
/-- Exact parent-to-child odd-slot phase clock `2 * j_new ≡ 8 * j_old + 3 [MOD q]`. -/
theorem odd_slot_phase_clock {a j_old j_new q : ℕ}
    (h_old : q ∣ a ^ 2 + 2 * j_old + 1) (h_new : q ∣ (2 * a) ^ 2 + 2 * j_new + 1) :
    2 * j_new ≡ 8 * j_old + 3 [MOD q] := by
  have h1 : ((2 * a) ^ 2 + 1) + 2 * j_new ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr
    (by rw [show ((2 * a) ^ 2 + 1) + 2 * j_new = (2 * a) ^ 2 + 2 * j_new + 1 by ring]; exact h_new)
  have h2 : ((2 * a) ^ 2 + 1) + (8 * j_old + 3) ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr
    (by rw [show ((2 * a) ^ 2 + 1) + (8 * j_old + 3) = 4 * (a ^ 2 + 2 * j_old + 1) by ring]
        exact dvd_mul_of_dvd_right h_old 4)
  exact Nat.ModEq.add_left_cancel' ((2 * a) ^ 2 + 1) (h1.trans h2.symm)

-- SECTION 2: DYADIC WALSH–HADAMARD BUTTERFLY, PARALLELOGRAM & PARSEVAL
abbrev V : ℕ → Type | 0 => ℤ | n + 1 => V n × V n
def plus : (n : ℕ) → V n → V n → V n | 0, a, b => a + b | n + 1, a, b => (plus n a.1 b.1, plus n a.2 b.2)
def minus : (n : ℕ) → V n → V n → V n | 0, a, b => a - b | n + 1, a, b => (minus n a.1 b.1, minus n a.2 b.2)
def energy : (n : ℕ) → V n → ℤ | 0, a => a * a | n + 1, a => energy n a.1 + energy n a.2
def walsh : (n : ℕ) → V n → V n
  | 0, a => a | n + 1, a => (plus n (walsh n a.1) (walsh n a.2), minus n (walsh n a.1) (walsh n a.2))
/-- Blueprint `parallelogram`: exact integer parallelogram law on `V n`. -/
theorem parallelogram (n : ℕ) (a b : V n) :
    energy n (plus n a b) + energy n (minus n a b) = 2 * (energy n a + energy n b) := by
  induction n with
  | zero => change (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b); ring
  | succ n ih =>
    change (energy n (plus n a.1 b.1) + energy n (plus n a.2 b.2)) +
      (energy n (minus n a.1 b.1) + energy n (minus n a.2 b.2)) =
      2 * ((energy n a.1 + energy n a.2) + (energy n b.1 + energy n b.2))
    linarith [ih a.1 b.1, ih a.2 b.2]
/-- Blueprint `walsh_parseval`: exact Walsh–Parseval identity `∑ W_i^2 = 2^n ∑ a_j^2`. -/
theorem walsh_parseval (n : ℕ) (a : V n) : energy n (walsh n a) = 2 ^ n * energy n a := by
  induction n with
  | zero => change a * a = 2 ^ 0 * (a * a); ring
  | succ n ih =>
    change energy n (plus n (walsh n a.1) (walsh n a.2)) +
      energy n (minus n (walsh n a.1) (walsh n a.2)) = 2 ^ (n + 1) * (energy n a.1 + energy n a.2)
    rw [parallelogram, ih, ih, pow_succ]; ring

-- SECTION 3: UNIVERSAL `N ≥ 10` PRODUCT-UNIQUENESS SEPARATION `(U / (L + 1))^(2N) < L + 1`
private theorem choose_mul_factorial_le_pow (n j : ℕ) : n.choose j * j.factorial ≤ n ^ j := by
  induction j with
  | zero => rw [Nat.choose_zero_right, Nat.factorial_zero, pow_zero]; exact Nat.le_refl 1
  | succ j ih =>
    calc n.choose (j + 1) * (j + 1).factorial
        = (n.choose (j + 1) * (j + 1)) * j.factorial := by rw [Nat.factorial_succ]; ring
      _ = (n.choose j * j.factorial) * (n - j) := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ n ^ j * n := Nat.mul_le_mul ih (Nat.sub_le n j)
      _ = n ^ (j + 1) := (pow_succ n j).symm
private theorem choose_mul_pair_le_pow (n m : ℕ) : n.choose (m + 2) * ((m + 2) * (m + 1)) ≤ n ^ (m + 2) := by
  have hfac : (m + 2) * (m + 1) ≤ (m + 2).factorial :=
    calc (m + 2) * (m + 1) = (m + 2) * (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 2) * (m + 1) * m.factorial := Nat.mul_le_mul_left _ (Nat.factorial_pos m)
      _ = (m + 2).factorial := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  exact (Nat.mul_le_mul_left _ hfac).trans (choose_mul_factorial_le_pow n (m + 2))
private theorem sum_range_recip_telescope (r : ℕ) :
    (∑ m ∈ Finset.range r, (1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 2))) = 1 - 1 / ((r : ℚ) + 1) := by
  induction r with
  | zero => rw [Finset.sum_range_zero, Nat.cast_zero]; norm_num
  | succ r ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, show (r : ℚ) + 1 + 1 = (r : ℚ) + 2 by ring]; ring
private theorem rat_pow_lt_pow_left {a b : ℚ} {n : ℕ} (hab : a < b) (ha : 0 ≤ a) (hn : 0 < n) : a ^ n < b ^ n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    induction m with
    | zero => rw [pow_one, pow_one]; exact hab
    | succ m ih =>
      rw [pow_succ a (m + 1), pow_succ b (m + 1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (pow_nonneg ha (m + 1)))
        (mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) (lt_of_le_of_lt ha hab))
/-- Elementary pure-`ℚ` Euler bound `(1 + 1 / n)^n < 3` (`n ≥ 1`) via telescoping reciprocals. -/
theorem one_add_inv_pow_lt_three {n : ℕ} (hn : 1 ≤ n) : (1 + 1 / (n : ℚ)) ^ n < 3 := by
  rcases n with _ | _ | k
  · exact False.elim (Nat.not_succ_le_zero 0 hn)
  · rw [Nat.cast_one]; norm_num
  · set N : ℕ := k + 2
    have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos (k + 1))
    have hbinom : (1 + 1 / (N : ℚ)) ^ N = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℚ) / (N : ℚ) ^ j := by
      rw [add_comm (1 : ℚ) (1 / (N : ℚ)), add_pow]
      exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, div_pow, one_pow]; ring
    have hsplit : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℚ) / (N : ℚ) ^ j) =
        (∑ m ∈ Finset.range (k + 1), (N.choose (m + 2) : ℚ) / (N : ℚ) ^ (m + 2)) + 2 := by
      have hlen : N + 1 = (k + 1) + 1 + 1 := rfl
      rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
      have hsum_eq : (∑ j ∈ Finset.range (k + 1), (N.choose (j + 1 + 1) : ℚ) / (N : ℚ) ^ (j + 1 + 1)) =
          ∑ m ∈ Finset.range (k + 1), (N.choose (m + 2) : ℚ) / (N : ℚ) ^ (m + 2) := rfl
      have h0 : (N.choose 0 : ℚ) / (N : ℚ) ^ 0 = 1 := by rw [Nat.choose_zero_right, pow_zero, Nat.cast_one, div_one]
      have h1 : (N.choose 1 : ℚ) / (N : ℚ) ^ 1 = 1 := by rw [Nat.choose_one_right, pow_one, div_self (ne_of_gt hNpos)]
      rw [hsum_eq, Nat.zero_add, h0, h1]; ring
    have hterm : ∀ m ∈ Finset.range (k + 1),
        (N.choose (m + 2) : ℚ) / (N : ℚ) ^ (m + 2) ≤ 1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 2) := by
      intro m _; have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hm1 : (0 : ℚ) < (m : ℚ) + 1 := by linarith
      have hm2 : (0 : ℚ) < (m : ℚ) + 2 := by linarith
      have hdiff : 1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 2) = 1 / (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
        rw [div_sub_div 1 1 (ne_of_gt hm1) (ne_of_gt hm2)]; congr 1 <;> ring
      rw [hdiff, div_le_div_iff₀ (pow_pos hNpos (m + 2)) (mul_pos hm2 hm1), one_mul]
      have hq : ((N.choose (m + 2) * ((m + 2) * (m + 1)) : ℕ) : ℚ) ≤ ((N ^ (m + 2) : ℕ) : ℚ) :=
        Nat.cast_le.mpr (choose_mul_pair_le_pow N m)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hq
    have hsum_le : (∑ m ∈ Finset.range (k + 1), (N.choose (m + 2) : ℚ) / (N : ℚ) ^ (m + 2)) ≤
        1 - 1 / (((k + 1 : ℕ) : ℚ) + 1) := (Finset.sum_le_sum hterm).trans_eq (sum_range_recip_telescope (k + 1))
    have hk0 : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := Nat.cast_nonneg (k + 1)
    have htail_pos : (0 : ℚ) < 1 / (((k + 1 : ℕ) : ℚ) + 1) := div_pos (by norm_num) (by linarith)
    rw [hbinom, hsplit]; linarith [hsum_le, htail_pos]
/-- Universal `N ≥ 10` rational product separation `(U / (L + 1))^(2 * N) < L + 1` (`L = N^2`, `U = N^2 + 2N`). -/
theorem dyadic_product_uniqueness_separation_rat {N : ℕ} (hN : 10 ≤ N) :
    (((N : ℚ) ^ 2 + 2 * (N : ℚ)) / ((N : ℚ) ^ 2 + 1)) ^ (2 * N) < (N : ℚ) ^ 2 + 1 := by
  have hN10 : (10 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hNpos : (0 : ℚ) < (N : ℚ) := by linarith
  have hden_pos : (0 : ℚ) < (N : ℚ) ^ 2 + 1 := by linarith [sq_nonneg (N : ℚ)]
  have hfrac_nn : (0 : ℚ) ≤ ((N : ℚ) ^ 2 + 2 * (N : ℚ)) / ((N : ℚ) ^ 2 + 1) :=
    div_nonneg (by linarith [sq_nonneg (N : ℚ)]) hden_pos.le
  have hstep1 : ((N : ℚ) ^ 2 + 2 * (N : ℚ)) / ((N : ℚ) ^ 2 + 1) < 1 + 2 / (N : ℚ) := by
    rw [div_lt_iff₀ hden_pos]
    have hmul : (2 / (N : ℚ)) * (N : ℚ) ^ 2 = 2 * (N : ℚ) := by rw [sq, ← mul_assoc, div_mul_cancel₀ 2 (ne_of_gt hNpos)]
    linarith [div_pos (by norm_num : (0 : ℚ) < 2) hNpos, hmul,
      show (1 + 2 / (N : ℚ)) * ((N : ℚ) ^ 2 + 1) = (N : ℚ) ^ 2 + (2 / (N : ℚ)) * (N : ℚ) ^ 2 + 1 + 2 / (N : ℚ) by ring]
  have hstep2 : 1 + 2 / (N : ℚ) < (1 + 1 / (N : ℚ)) ^ 2 := by
    linarith [pow_pos (div_pos (by norm_num : (0 : ℚ) < 1) hNpos) 2,
      show (1 + 1 / (N : ℚ)) ^ 2 = 1 + 2 / (N : ℚ) + (1 / (N : ℚ)) ^ 2 by ring]
  have hexp : ((1 + 1 / (N : ℚ)) ^ 2) ^ (2 * N) = ((1 + 1 / (N : ℚ)) ^ N) ^ 4 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have he_nn : (0 : ℚ) ≤ (1 + 1 / (N : ℚ)) ^ N := pow_nonneg (by linarith [div_pos (by norm_num : (0 : ℚ) < 1) hNpos]) N
  have h81 : (3 : ℚ) ^ 4 < (N : ℚ) ^ 2 + 1 := by
    linarith [sq_nonneg ((N : ℚ) - 10), show (N : ℚ) ^ 2 + 1 - (3 : ℚ) ^ 4 = ((N : ℚ) - 10) ^ 2 + 20 * ((N : ℚ) - 10) + 20 by ring]
  calc (((N : ℚ) ^ 2 + 2 * (N : ℚ)) / ((N : ℚ) ^ 2 + 1)) ^ (2 * N)
      < ((1 + 1 / (N : ℚ)) ^ 2) ^ (2 * N) := rat_pow_lt_pow_left (lt_trans hstep1 hstep2) hfrac_nn (by linarith : 0 < 2 * N)
    _ = ((1 + 1 / (N : ℚ)) ^ N) ^ 4 := hexp
    _ < (3 : ℚ) ^ 4 := rat_pow_lt_pow_left (one_add_inv_pow_lt_three (by linarith)) he_nn (by norm_num)
    _ < (N : ℚ) ^ 2 + 1 := h81
/-- Universal `N ≥ 10` pure-`ℕ` inequality `(N^2 + 2N)^(2N) < (N^2 + 1)^(2N + 1)`. -/
theorem dyadic_product_sep_nat {N : ℕ} (hN : 10 ≤ N) : (N ^ 2 + 2 * N) ^ (2 * N) < (N ^ 2 + 1) ^ (2 * N + 1) := by
  have hrat := dyadic_product_uniqueness_separation_rat hN
  have hden_pos : (0 : ℚ) < (N : ℚ) ^ 2 + 1 := by linarith [sq_nonneg (N : ℚ)]
  rw [div_pow, div_lt_iff₀ (pow_pos hden_pos (2 * N)), ← pow_succ'] at hrat
  have hq : (((N ^ 2 + 2 * N) ^ (2 * N) : ℕ) : ℚ) < (((N ^ 2 + 1) ^ (2 * N + 1) : ℕ) : ℚ) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hrat
  exact Nat.cast_lt.mp hq
/-- Product-interval separation `(N^2 + 2N)^s < (N^2 + 1)^(s + 1)` for all `N ≥ 10` and `s ≤ 2N`. -/
theorem dyadic_product_sep_le_two_mul {N s : ℕ} (hN : 10 ≤ N) (hs : s ≤ 2 * N) :
    (N ^ 2 + 2 * N) ^ s < (N ^ 2 + 1) ^ (s + 1) := by
  have hmul : (N ^ 2 + 2 * N) ^ s * (N ^ 2 + 1) ^ (2 * N - s) < (N ^ 2 + 1) ^ (s + 1) * (N ^ 2 + 1) ^ (2 * N - s) :=
    calc (N ^ 2 + 2 * N) ^ s * (N ^ 2 + 1) ^ (2 * N - s)
        ≤ (N ^ 2 + 2 * N) ^ s * (N ^ 2 + 2 * N) ^ (2 * N - s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith) (2 * N - s))
      _ = (N ^ 2 + 2 * N) ^ (2 * N) := by rw [← pow_add, Nat.add_sub_of_le hs]
      _ < (N ^ 2 + 1) ^ (2 * N + 1) := dyadic_product_sep_nat hN
      _ = (N ^ 2 + 1) ^ (s + 1) * (N ^ 2 + 1) ^ (2 * N - s) := by
          rw [← pow_add, show s + 1 + (2 * N - s) = (s + (2 * N - s)) + 1 by ring, Nat.add_sub_of_le hs]
  exact Nat.lt_of_mul_lt_mul_right hmul
/-- Unique count decoding: `(L + 1)^s ≤ H ≤ U^s` (`s ≤ 2N`, `N ≥ 10`) uniquely determines `s`. -/
theorem dyadic_product_count_unique {N s₁ s₂ H : ℕ} (hN : 10 ≤ N) (hs₁ : s₁ ≤ 2 * N) (hs₂ : s₂ ≤ 2 * N)
    (hlo₁ : (N ^ 2 + 1) ^ s₁ ≤ H) (hhi₁ : H ≤ (N ^ 2 + 2 * N) ^ s₁)
    (hlo₂ : (N ^ 2 + 1) ^ s₂ ≤ H) (hhi₂ : H ≤ (N ^ 2 + 2 * N) ^ s₂) : s₁ = s₂ := by
  have hle : ∀ a b : ℕ, a ≤ 2 * N → (N ^ 2 + 1) ^ b ≤ H → H ≤ (N ^ 2 + 2 * N) ^ a → b ≤ a := by
    intro a b ha hlob hhia; by_contra hgt
    have hpow : (N ^ 2 + 1) ^ (a + 1) ≤ (N ^ 2 + 1) ^ b :=
      Nat.pow_le_pow_right (Nat.succ_pos (N ^ 2)) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
    linarith [dyadic_product_sep_le_two_mul hN ha]
  exact le_antisymm (hle s₂ s₁ hs₂ hlo₁ hhi₂) (hle s₁ s₂ hs₁ hlo₂ hhi₁)

-- SECTION 4: CERTIFIED `k = 5..15` RECEIPT CONSTANTS (`DYADIC.md` & `product_check.json`)
structure DyadicShellReceiptRow where
  k : ℕ
  scaleN : ℕ
  mixedCount : ℕ
  totalNonsmooth : ℕ
  primeLower : ℕ
  primeUpper : ℕ
  tick32Lower : ℕ
def dyadicShellReceiptRows : List DyadicShellReceiptRow :=
  [ ⟨5, 32, 37, 46, 9, 9, 9⟩, ⟨6, 64, 81, 95, 14, 14, 14⟩, ⟨7, 128, 167, 191, 24, 24, 24⟩,
    ⟨8, 256, 322, 375, 53, 53, 52⟩, ⟨9, 512, 664, 743, 79, 79, 77⟩,
    ⟨10, 1024, 1345, 1494, 149, 149, 145⟩, ⟨11, 2048, 2712, 2977, 265, 265, 258⟩,
    ⟨12, 4096, 5459, 5950, 491, 491, 477⟩, ⟨13, 8192, 10963, 11832, 869, 869, 842⟩,
    ⟨14, 16384, 21929, 23634, 1705, 1705, 1654⟩, ⟨15, 32768, 44114, 47229, 3115, 3115, 3018⟩ ]
def dyadicReceiptRowValid (r : DyadicShellReceiptRow) : Prop :=
  2 ≤ r.k ∧ 10 ≤ r.scaleN ∧ r.scaleN = 2 ^ r.k ∧ r.primeLower = r.primeUpper ∧
  r.totalNonsmooth = r.mixedCount + r.primeLower ∧ r.totalNonsmooth ≤ 2 * r.scaleN ∧ r.tick32Lower ≤ r.primeLower
def DyadicK5ToK15CertifiedReceipts : Prop :=
  dyadicShellReceiptRows.length = 11 ∧
  (∀ r ∈ dyadicShellReceiptRows, dyadicReceiptRowValid r ∧
    (r.scaleN ^ 2 + 2 * r.scaleN) ^ r.totalNonsmooth < (r.scaleN ^ 2 + 1) ^ (r.totalNonsmooth + 1)) ∧
  ((32768 : ℕ) = 2 ^ 15 ∧ 47229 = 44114 + 3115 ∧ 47229 - 44114 = 3115 ∧
    3018 ≤ 3115 ∧ 47229 ≤ 2 * 32768 ∧ (32768 ^ 2 + 2 * 32768) ^ 47229 < (32768 ^ 2 + 1) ^ 47230)
/-- Exact `k = 5..15` receipts & terminal `k = 15` (`44,114` mixed, `T = 47,229`, `[3,115, 3,115]`). -/
theorem dyadic_k5_to_k15_certified_receipts : DyadicK5ToK15CertifiedReceipts := by
  have hall : ∀ r ∈ dyadicShellReceiptRows, dyadicReceiptRowValid r := by
    intro r hr; simp only [dyadicShellReceiptRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [dyadicReceiptRowValid]; exact ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, by norm_num⟩)
  refine ⟨rfl, fun r hr => ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simpa only [show (47229 : ℕ) + 1 = 47230 by norm_num] using
      dyadic_product_sep_le_two_mul (N := 32768) (s := 47229) (by norm_num) (by norm_num)⟩⟩
  obtain ⟨_, hN10, _, _, _, hTle, _⟩ := hall r hr
  exact ⟨hall r hr, dyadic_product_sep_le_two_mul hN10 hTle⟩

-- SECTION 5: `LMT-GUARD-20` (`#410`) CAUCHY–SCHWARZ FLOOR & AUTOCORRELATION GUARDRAIL
/-- Exact finite variance-floor identity `2 * (|s| * ∑ p_j^2 - (∑ p_j)^2) = ∑_i ∑_j (p_i - p_j)^2`. -/
theorem finite_cauchy_schwarz_variance_identity {ι : Type*} (s : Finset ι) (p : ι → ℚ) :
    2 * ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - (∑ j ∈ s, p j) ^ 2) = ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 := by
  have hrow : ∀ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 =
      (s.card : ℚ) * p i ^ 2 - 2 * p i * (∑ j ∈ s, p j) + ∑ j ∈ s, p j ^ 2 := fun i _ => by
    have hexp : (∑ j ∈ s, (p i - p j) ^ 2) = ∑ j ∈ s, (p i ^ 2 - 2 * p i * p j + p j ^ 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum2 : (∑ i ∈ s, 2 * p i) = 2 * ∑ i ∈ s, p i := by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hsum2]; ring
/-- Finite Cauchy–Schwarz floor `|s| * ∑ p_j^2 ≥ (∑ p_j)^2` (sharp at `box`, strict off-box,
    `1 / |s|` normalized floor, and vanishing floor on zero-mean centered/Wick functionals). -/
theorem finite_cauchy_schwarz_concentration_floor {ι : Type*} (s : Finset ι) (p : ι → ℚ) :
    (∑ j ∈ s, p j) ^ 2 ≤ (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) ∧
    (∀ c : ℚ, (∀ j ∈ s, p j = c) → (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) = (∑ j ∈ s, p j) ^ 2) ∧
    ((∃ i ∈ s, ∃ j ∈ s, p i ≠ p j) → (∑ j ∈ s, p j) ^ 2 < (s.card : ℚ) * (∑ j ∈ s, p j ^ 2)) ∧
    (0 < s.card → (∑ j ∈ s, p j) = 1 → 1 / (s.card : ℚ) ≤ ∑ j ∈ s, p j ^ 2) ∧
    ((∑ j ∈ s, p j) = 0 → (∑ j ∈ s, p j) ^ 2 = 0) := by
  have hid := finite_cauchy_schwarz_variance_identity s p
  have hnn : (0 : ℚ) ≤ ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfloor : (∑ j ∈ s, p j) ^ 2 ≤ (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) := by linarith
  refine ⟨hfloor, ?_, ?_, ?_, fun h0 => by rw [h0, zero_pow (by norm_num : 2 ≠ 0)]⟩
  · intro c hconst
    have hzero : (∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2) = 0 := Finset.sum_eq_zero fun i hi =>
      Finset.sum_eq_zero fun j hj => by rw [hconst i hi, hconst j hj, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    linarith
  · rintro ⟨i₀, hi₀, j₀, hj₀, hne⟩
    have hpos : (0 : ℚ) < (p i₀ - p j₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hin : (p i₀ - p j₀) ^ 2 ≤ ∑ j ∈ s, (p i₀ - p j) ^ 2 :=
      Finset.single_le_sum (s := s) (f := fun j => (p i₀ - p j) ^ 2) (fun _ _ => sq_nonneg _) hj₀
    have hout : (∑ j ∈ s, (p i₀ - p j) ^ 2) ≤ ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 :=
      Finset.single_le_sum (s := s) (f := fun i => ∑ j ∈ s, (p i - p j) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi₀
    linarith
  · intro hcard hsum1; rw [div_le_iff₀ (Nat.cast_pos.mpr hcard), mul_comm]; rw [hsum1, one_pow] at hfloor; exact hfloor
structure DyadicAutocorrelationAuditRecord where
  scalesTested : ℕ
  xorG3VNonImprove : ℕ
  xorG5VNonImprove : ℕ
  cycG3VNonImprove : ℕ
  cycG5VNonImprove : ℕ
  cycG5VImprove : ℕ
  g3TermsAtK15 : ℕ
  g5TermsAtK15 : ℕ
def saitoV13W1AutocorrelationAudit : DyadicAutocorrelationAuditRecord := ⟨11, 11, 11, 11, 9, 2, 14, 3913⟩
/-- **Formal Guardrail `LMT-GUARD-20` (`#410`):** finite Cauchy–Schwarz concentration floor (`box` sharp,
    strict excess off-box) with zero-mean contrast (does NOT claim impossibility of centered/Wick
    improvements) and the certified `11/11` v13 `W1` single-hit (`D > 2N`) `V` non-improvement ledger. -/
def LMTGuard20DyadicAutocorrelationAndCauchySchwarzFloor : Prop :=
  (∀ (s : Finset ℕ) (p : ℕ → ℚ),
    (∑ j ∈ s, p j) ^ 2 ≤ (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) ∧
    (∀ c : ℚ, (∀ j ∈ s, p j = c) → (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) = (∑ j ∈ s, p j) ^ 2) ∧
    ((∃ i ∈ s, ∃ j ∈ s, p i ≠ p j) → (∑ j ∈ s, p j) ^ 2 < (s.card : ℚ) * (∑ j ∈ s, p j ^ 2)) ∧
    (0 < s.card → (∑ j ∈ s, p j) = 1 → 1 / (s.card : ℚ) ≤ ∑ j ∈ s, p j ^ 2) ∧
    ((∑ j ∈ s, p j) = 0 → (∑ j ∈ s, p j) ^ 2 = 0)) ∧
  (∀ N : ℕ, 0 < N → (∑ _ ∈ Finset.range N, (1 / (N : ℚ))) = 1 ∧
    (∑ _ ∈ Finset.range N, (1 / (N : ℚ)) ^ 2) = 1 / (N : ℚ) ∧
    (N : ℚ) * (∑ _ ∈ Finset.range N, (1 / (N : ℚ)) ^ 2) = (∑ _ ∈ Finset.range N, (1 / (N : ℚ))) ^ 2) ∧
  (saitoV13W1AutocorrelationAudit.scalesTested = dyadicShellReceiptRows.length ∧
    saitoV13W1AutocorrelationAudit.xorG3VNonImprove = 11 ∧ saitoV13W1AutocorrelationAudit.xorG5VNonImprove = 11 ∧
    saitoV13W1AutocorrelationAudit.cycG3VNonImprove = 11 ∧
    saitoV13W1AutocorrelationAudit.cycG5VNonImprove + saitoV13W1AutocorrelationAudit.cycG5VImprove = 11 ∧
    saitoV13W1AutocorrelationAudit.g3TermsAtK15 = 14 ∧ saitoV13W1AutocorrelationAudit.g5TermsAtK15 = 3913)
theorem lmt_guard_20_dyadic_autocorrelation_and_cauchy_schwarz_floor :
    LMTGuard20DyadicAutocorrelationAndCauchySchwarzFloor := by
  refine ⟨fun s p => finite_cauchy_schwarz_concentration_floor s p, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  intro N hN; have hNne : (N : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have hmul1 : (N : ℚ) * (1 / (N : ℚ)) = 1 := by rw [mul_comm, div_mul_cancel₀ 1 hNne]
  have hs1 : (∑ _ ∈ Finset.range N, (1 / (N : ℚ))) = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmul1]
  have hs2 : (∑ _ ∈ Finset.range N, (1 / (N : ℚ)) ^ 2) = 1 / (N : ℚ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, ← mul_assoc, hmul1, one_mul]
  exact ⟨hs1, hs2, by rw [hs1, hs2, one_pow, hmul1]⟩

-- SECTION 6: COMPACT MASTER EXPORT BUNDLE (`def`, NOT `abbrev`, ZERO UNIVERSE PARAMS)
def DyadicAnchorWalshParsevalBundle : Prop :=
  (∀ k m : ℕ, 2 ≤ k → 2 ^ (2 * k) < m → m ≤ 2 ^ (2 * k) + 2 ^ (k + 1) → 2 ^ (2 * k) ≤ m ∧ m < 2 ^ (2 * k + 1)) ∧
  (∀ k m : ℕ, 2 ≤ k → 2 ^ (2 * k) < m → m ≤ 2 ^ (2 * k) + 2 ^ (k + 1) → Nat.log 2 m = 2 * k) ∧
  (∀ k u : ℕ, 2 ≤ k → 1 ≤ u → u ≤ 2 ^ (k + 1) → (2 ^ (2 * k) + u).factorization 2 = u.factorization 2) ∧
  (∀ k : ℕ, 2 ≤ k → ((2 ^ (2 * k) + 2 ^ (k + 1)).choose (2 ^ (k + 1))).factorization 2 = 0) ∧
  (∀ a q : ℕ, ((2 * a) ^ 2) % q = (4 * (a ^ 2 % q)) % q) ∧
  (∀ a j_old j_new q : ℕ, q ∣ a ^ 2 + 2 * j_old + 1 → q ∣ (2 * a) ^ 2 + 2 * j_new + 1 → 2 * j_new ≡ 8 * j_old + 3 [MOD q]) ∧
  (∀ (n : ℕ) (a b : V n), energy n (plus n a b) + energy n (minus n a b) = 2 * (energy n a + energy n b)) ∧
  (∀ (n : ℕ) (a : V n), energy n (walsh n a) = 2 ^ n * energy n a) ∧
  (∀ n : ℕ, 1 ≤ n → (1 + 1 / (n : ℚ)) ^ n < 3) ∧
  (∀ N : ℕ, 10 ≤ N → (((N : ℚ) ^ 2 + 2 * (N : ℚ)) / ((N : ℚ) ^ 2 + 1)) ^ (2 * N) < (N : ℚ) ^ 2 + 1) ∧
  (∀ N : ℕ, 10 ≤ N → (N ^ 2 + 2 * N) ^ (2 * N) < (N ^ 2 + 1) ^ (2 * N + 1)) ∧
  (∀ N s : ℕ, 10 ≤ N → s ≤ 2 * N → (N ^ 2 + 2 * N) ^ s < (N ^ 2 + 1) ^ (s + 1)) ∧
  (∀ N s₁ s₂ H : ℕ, 10 ≤ N → s₁ ≤ 2 * N → s₂ ≤ 2 * N → (N ^ 2 + 1) ^ s₁ ≤ H → H ≤ (N ^ 2 + 2 * N) ^ s₁ →
    (N ^ 2 + 1) ^ s₂ ≤ H → H ≤ (N ^ 2 + 2 * N) ^ s₂ → s₁ = s₂) ∧
  DyadicK5ToK15CertifiedReceipts ∧ LMTGuard20DyadicAutocorrelationAndCauchySchwarzFloor
theorem dyadic_anchor_walsh_parseval_bundle : DyadicAnchorWalshParsevalBundle :=
  ⟨@octave_bounds, @dyadic_octave_log, @dyadic_zero_carry_two_valuation, @binomial_two_valuation,
   square_clock, @odd_slot_phase_clock, parallelogram, walsh_parseval,
   @one_add_inv_pow_lt_three, @dyadic_product_uniqueness_separation_rat, @dyadic_product_sep_nat,
   @dyadic_product_sep_le_two_mul, @dyadic_product_count_unique,
   dyadic_k5_to_k15_certified_receipts, lmt_guard_20_dyadic_autocorrelation_and_cauchy_schwarz_floor⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DyadicAnchorZeroCarryAndWalshParsevalBridge
