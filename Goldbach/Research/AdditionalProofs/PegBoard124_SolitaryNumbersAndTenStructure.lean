import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #124 — Solitary Numbers & The `10` Problem: Coprime Criterion, `IsSolitary 18` & Structural Obstructions on Friends of `10`

Upstream open target: `FormalConjectures/Wikipedia/SolitaryNumber.lean`
(Solitary Number Conjectures, **OPEN**: is `10` solitary, and does any infinite friendly club exist?).

Pure discrete (`ℕ` / `ArithmeticFunction.sigma`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization matching the exact upstream definitions `Friendly` and `IsSolitary`, proving:

1. **Equivalence Relation & Strict Divisor-Sum Scaling (`friendly_refl`, `friendly_symm`, `friendly_trans`, `sigma_mul_gt_of_two_le`)**:
   `Friendly` is an equivalence relation on positive integers, and `k * σ 1 n < σ 1 (k * n)` for
   all `0 < n` and `2 ≤ k` (strict monotonicity of the abundancy index under proper multiples).
2. **Universal Coprime Solitarity Criterion & Infinite Families
   (`isSolitary_of_coprime_sigma`, `isSolitary_one`, `isSolitary_prime_pow`, `isSolitary_prime`, `isSolitary_of_quasiperfect`, `isSolitary_of_almostPerfect`)**:
   every `n > 0` with `Nat.Coprime n (σ 1 n)` is solitary — immediately certifying `1`, EVERY
   prime `p`, EVERY prime power `p ^ k`, every quasiperfect number, and every almost perfect number.
3. **Non-Coprime Solitarity Certificate (`isSolitary_18`)**:
   proves `IsSolitary 18` unconditionally even though `Nat.gcd 18 (σ 1 18) = 3 > 1`.
4. **Master Structural Obstructions on `IsSolitary 10`
   (`friend_of_ten_five_dvd`, `friend_of_ten_odd`, `friend_of_ten_odd_square`,
    `friend_of_ten_twentyfive_dvd`, `friend_of_ten_has_prime_mod3_eq_one`,
    `friend_of_ten_card_primeFactors_ge_three`)**:
   proves that EVERY nontrivial friend `m ≠ 10` of `10` MUST satisfy:
   - `Odd m` (eliminating ALL even integers `m ≠ 10`),
   - `∃ k, Odd k ∧ m = k ^ 2` (MUST be an odd perfect square),
   - `25 ∣ m` (`5 ^ 2 ∣ m`),
   - `∃ p ∈ m.primeFactors, p % 3 = 1` (forced by `9 ∣ σ 1 m` since `σ 1 (q ^ (2b)) ≡ 1 (mod 3)` for `q = 3` and `q % 3 = 2`),
   - `3 ≤ m.primeFactors.card` (at least `3` distinct odd prime factors).
5. **Certified Friendly Clubs (`friendly_6_28`, `friendly_30_140`, `friendly_80_200`, `not_isSolitary_6`, `not_isSolitary_30`, `not_isSolitary_80`)**.

**Status:** Whether `10` is solitary (`is_ten_solitary`) and whether any infinite friendly club
exists (`infinite_club_exists`) remain **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard124

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ## Section 1: Exact Upstream Predicates, Equivalence Relation & Strict Multiple Growth -/

/-- Exact upstream definition: `m` and `n` are friendly iff `0 < m`, `0 < n`, and
`σ 1 m * n = σ 1 n * m`. -/
def Friendly (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ σ 1 m * n = σ 1 n * m

/-- Exact upstream definition: `n` is solitary iff `0 < n` and its only friend is itself. -/
def IsSolitary (n : ℕ) : Prop :=
  0 < n ∧ ∀ m, Friendly m n → m = n

theorem friendly_refl {n : ℕ} (hn : 0 < n) : Friendly n n := ⟨hn, hn, rfl⟩

theorem friendly_symm {m n : ℕ} (h : Friendly m n) : Friendly n m :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem friendly_trans {a b c : ℕ} (h1 : Friendly a b) (h2 : Friendly b c) : Friendly a c := by
  refine ⟨h1.1, h2.2.1, ?_⟩
  have hmul : (σ 1 a * c) * b = (σ 1 c * a) * b := by
    calc (σ 1 a * c) * b = (σ 1 a * b) * c := by ring
      _ = (σ 1 b * a) * c := by rw [h1.2.2]
      _ = (σ 1 b * c) * a := by ring
      _ = (σ 1 c * b) * a := by rw [h2.2.2]
      _ = (σ 1 c * a) * b := by ring
  exact Nat.eq_of_mul_eq_mul_right h1.2.1 hmul

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e)

/-- **Strict Abundancy Growth on Proper Multiples:**
For every `0 < n` and `2 ≤ k`, `k * σ 1 n < σ 1 (k * n)`. -/
theorem sigma_mul_gt_of_two_le {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    k * σ 1 n < σ 1 (k * n) := by
  have hkn_pos : 0 < k * n := by positivity
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  let img := n.divisors.image (fun d => k * d)
  have hsub : insert 1 img ⊆ (k * n).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | himg
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hkn_pos⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp himg
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k hdn, Nat.ne_of_gt hkn_pos⟩
  have h1_notMem : 1 ∉ img := by
    intro hmem
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hmem
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    nlinarith
  have hsum_img : ∑ x ∈ img, x = k * ∑ d ∈ n.divisors, d := by
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by linarith) hab),
      ← Finset.mul_sum]
  have hle : ∑ x ∈ insert 1 img, x ≤ ∑ x ∈ (k * n).divisors, x :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert h1_notMem, hsum_img] at hle
  linarith

/-- No positive integer is friendly with a proper multiple of itself (`2 ≤ k`). -/
theorem not_friendly_mul_of_two_le {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    ¬ Friendly (k * n) n := by
  intro hf
  have hgt := sigma_mul_gt_of_two_le hn hk
  have heq : σ 1 (k * n) * n = (k * σ 1 n) * n := by linarith [hf.2.2]
  have : σ 1 (k * n) = k * σ 1 n := Nat.eq_of_mul_eq_mul_right hn heq
  linarith

/-! ## Section 2: Universal Coprime Solitarity Criterion & Infinite Families -/

/-- **Universal Coprime Solitarity Criterion:**
Every positive integer `n` satisfying `Nat.Coprime n (σ 1 n)` is solitary (`IsSolitary n`). -/
theorem isSolitary_of_coprime_sigma {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n (σ 1 n)) :
    IsSolitary n := by
  refine ⟨hn, fun m hf => ?_⟩
  have hndvd : n ∣ σ 1 n * m := ⟨σ 1 m, by linarith [hf.2.2]⟩
  have hnm : n ∣ m := hcop.dvd_of_dvd_mul_left hndvd
  obtain ⟨k, rfl⟩ := hnm
  have hk_pos : 1 ≤ k := by
    by_contra h0; have : k = 0 := by linarith
    subst this; exact Nat.not_lt_zero 0 (by simpa using hf.1)
  rcases lt_or_eq_of_le hk_pos with hk2 | hk1
  · exfalso
    have hf' : Friendly (k * n) n := by simpa only [mul_comm] using hf
    exact not_friendly_mul_of_two_le hn hk2 hf'
  · rw [← hk1, mul_one]

/-- `1` is solitary. -/
theorem isSolitary_one : IsSolitary 1 :=
  isSolitary_of_coprime_sigma (by norm_num) (by simp)

/-- **Infinite Family — ALL Prime Powers Are Solitary:**
For every prime `p` and exponent `k : ℕ`, `IsSolitary (p ^ k)`. -/
theorem isSolitary_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : IsSolitary (p ^ k) := by
  refine isSolitary_of_coprime_sigma (pow_pos hp.pos k) ?_
  rw [sigma_one_prime_pow hp k]
  refine Nat.Coprime.pow_left k ?_
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hmod1 : (∑ i ∈ range (k + 1), p ^ i) % p = 1 := by
    rw [sum_range_succ']
    have hmul : ∑ j ∈ range k, p ^ (j + 1) = p * ∑ j ∈ range k, p ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => pow_succ' p j
    rw [hmul, pow_zero, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
  have hmod0 : (∑ i ∈ range (k + 1), p ^ i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  linarith

/-- Every prime `p` is solitary. -/
theorem isSolitary_prime {p : ℕ} (hp : p.Prime) : IsSolitary p := by
  simpa using isSolitary_prime_pow hp 1

/-- Every quasiperfect number (`σ 1 n = 2 * n + 1`) is solitary. -/
theorem isSolitary_of_quasiperfect {n : ℕ} (hn : 0 < n) (h : σ 1 n = 2 * n + 1) :
    IsSolitary n := by
  refine isSolitary_of_coprime_sigma hn ?_
  rw [h, mul_comm 2 n]; unfold Nat.Coprime
  rw [Nat.gcd_mul_left_add_right, Nat.gcd_one_right]

/-- Every positive almost perfect number (`1 + σ 1 n = 2 * n`) is solitary. -/
theorem isSolitary_of_almostPerfect {n : ℕ} (hn : 0 < n) (h : 1 + σ 1 n = 2 * n) :
    IsSolitary n := by
  refine isSolitary_of_coprime_sigma hn ?_
  have hcop : Nat.Coprime (σ 1 n) n := by
    have h1 : σ 1 n + 1 = 2 * n := by linarith
    refine Nat.coprime_of_dvd fun p hp hps hpn => ?_
    have hp2n : p ∣ 2 * n := dvd_mul_of_dvd_right hpn 2
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hps).mp (h1.symm ▸ hp2n)
    exact absurd (Nat.le_of_dvd (by norm_num) hp1) (not_le.mpr hp.one_lt)
  exact hcop.symm

/-! ## Section 3: Non-Coprime Solitarity Certificate (`IsSolitary 18`) -/

private lemma sigma_prime_pow_mono_ratio {p : ℕ} (hp : p.Prime) {a b : ℕ} (hab : a ≤ b) :
    σ 1 (p ^ a) * p ^ b ≤ σ 1 (p ^ b) * p ^ a := by
  rw [sigma_one_prime_pow hp a, sigma_one_prime_pow hp b]
  have hdiff : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  have hsub : range (a + 1) ⊆ range (b + 1) := Finset.range_mono (by linarith)
  -- `p^(b-a) * ∑_{i ≤ a} p^i = ∑_{i ≤ a} p^(i + b - a) ≤ ∑_{j ≤ b} p^j`
  have hshift : p ^ (b - a) * (∑ i ∈ range (a + 1), p ^ i) ≤ ∑ j ∈ range (b + 1), p ^ j := by
    rw [mul_sum]
    have hinj : ∀ x ∈ range (a + 1), ∀ y ∈ range (a + 1), x + (b - a) = y + (b - a) → x = y :=
      fun x _ y _ hxy => by linarith
    have himg : (range (a + 1)).image (fun i => i + (b - a)) ⊆ range (b + 1) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by linarith)
    calc ∑ i ∈ range (a + 1), p ^ (b - a) * p ^ i
        = ∑ i ∈ range (a + 1), p ^ (i + (b - a)) := by
            refine sum_congr rfl fun i _ => by rw [← pow_add, add_comm]
      _ = ∑ j ∈ (range (a + 1)).image (fun i => i + (b - a)), p ^ j :=
            (Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)).symm
      _ ≤ ∑ j ∈ range (b + 1), p ^ j := Finset.sum_le_sum_of_subset himg
  have hpow : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
  calc (∑ i ∈ range (a + 1), p ^ i) * p ^ b
      = p ^ a * (p ^ (b - a) * ∑ i ∈ range (a + 1), p ^ i) := by rw [hpow]; ring
    _ ≤ p ^ a * (∑ j ∈ range (b + 1), p ^ j) := Nat.mul_le_mul_left _ hshift
    _ = (∑ j ∈ range (b + 1), p ^ j) * p ^ a := by ring

private lemma sigma_ge_self {n : ℕ} (hn : 0 < n) : n ≤ σ 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, Nat.ne_of_gt hn⟩
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem

private lemma sigma_eq_self_iff_one {n : ℕ} (hn : 0 < n) : σ 1 n = n ↔ n = 1 := by
  constructor
  · intro heq
    by_contra hne1
    have h2 : 2 ≤ n := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hlt | h1
      · exact hlt
      · exact absurd h1.symm hne1
    have hgt := sigma_mul_gt_of_two_le (n := 1) (by norm_num) h2
    simp at hgt; linarith
  · rintro rfl; simp

private lemma sigma_18 : σ 1 18 = 39 := by
  have h : σ 1 (2 ^ 1 * 3 ^ 2) = σ 1 (2 ^ 1) * σ 1 (3 ^ 2) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 18 = 2 ^ 1 * 3 ^ 2 by norm_num, h, sigma_one_prime_pow Nat.prime_two 1,
    sigma_one_prime_pow Nat.prime_three 2, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero]
  norm_num

/-- **Non-Coprime Solitarity Certificate (`IsSolitary 18`):**
Even though `Nat.gcd 18 (σ 1 18) = 3 > 1`, the integer `18` is solitary. -/
theorem isSolitary_18 : IsSolitary 18 := by
  refine ⟨by norm_num, fun m hf => ?_⟩
  have hm_pos : 0 < m := hf.1
  have hrel : 6 * σ 1 m = 13 * m := by
    have h1 := hf.2.2
    rw [sigma_18] at h1
    linarith
  have h6m : 6 ∣ m :=
    (by unfold Nat.Coprime; norm_num : Nat.Coprime 6 13).dvd_of_dvd_mul_left ⟨σ 1 m, by linarith⟩
  have h2m : 2 ∣ m := dvd_trans (by norm_num : 2 ∣ 6) h6m
  have h3m : 3 ∣ m := dvd_trans (by norm_num : 3 ∣ 6) h6m
  set a := m.factorization 2
  set m1 := m / 2 ^ a
  have hsplit1 : 2 ^ a * m1 = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hcop1 : Nat.Coprime (2 ^ a) m1 := (Nat.coprime_ordCompl Nat.prime_two (Nat.ne_of_gt hm_pos)).pow_left _
  have hm1_pos : 0 < m1 := by
    by_contra h0; have : m1 = 0 := by linarith
    rw [this, mul_zero] at hsplit1; linarith
  have ha1 : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hm_pos)).mp h2m
  set b := m1.factorization 3
  set r := m1 / 3 ^ b
  have hsplit2 : 3 ^ b * r = m1 := Nat.ordProj_mul_ordCompl_eq_self m1 3
  have hcop2 : Nat.Coprime (3 ^ b) r := (Nat.coprime_ordCompl Nat.prime_three (Nat.ne_of_gt hm1_pos)).pow_left _
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by linarith
    rw [this, mul_zero] at hsplit2; linarith
  have h3m1 : 3 ∣ m1 := by
    have hcop23 : Nat.Coprime (2 ^ a) 3 := (by unfold Nat.Coprime; norm_num : Nat.Coprime 2 3).pow_left a
    exact hcop23.symm.dvd_of_dvd_mul_left (hsplit1.symm ▸ h3m)
  have hb1 : 1 ≤ b := (Nat.prime_three.dvd_iff_one_le_factorization (Nat.ne_of_gt hm1_pos)).mp h3m1
  have hm_eq : m = 2 ^ a * 3 ^ b * r := by rw [← hsplit1, ← hsplit2]; ring
  have hsig_m : σ 1 m = σ 1 (2 ^ a) * σ 1 (3 ^ b) * σ 1 r := by
    have h1 : σ 1 m = σ 1 (2 ^ a) * σ 1 m1 := by
      conv_lhs => rw [← hsplit1]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1
    have h2 : σ 1 m1 = σ 1 (3 ^ b) * σ 1 r := by
      conv_lhs => rw [← hsplit2]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2
    rw [h1, h2]; ring
  have hsig_r_ge : r ≤ σ 1 r := sigma_ge_self hr_pos
  -- Rule out `2 ≤ a`: `σ(4)/4 * σ(3)/3 = 7/3 = 14/6 > 13/6`
  have ha_eq : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by
      rcases lt_or_eq_of_le ha1 with hlt | heq
      · exact hlt
      · exact absurd heq.symm hne
    have h2bd := sigma_prime_pow_mono_ratio Nat.prime_two ha2
    have h3bd := sigma_prime_pow_mono_ratio Nat.prime_three hb1
    have hs2 : σ 1 (2 ^ 2) = 7 := by
      rw [sigma_one_prime_pow Nat.prime_two 2, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_zero]; norm_num
    have hs3 : σ 1 (3 ^ 1) = 4 := by
      rw [sigma_one_prime_pow Nat.prime_three 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    rw [hs2] at h2bd; rw [hs3] at h3bd
    have hprod : (7 * 2 ^ a) * (4 * 3 ^ b) * r ≤ (σ 1 (2 ^ a) * 2 ^ 2) * (σ 1 (3 ^ b) * 3 ^ 1) * σ 1 r :=
      Nat.mul_le_mul (Nat.mul_le_mul h2bd h3bd) hsig_r_ge
    have h14 : 14 * m ≤ 6 * σ 1 m := by
      have : 2 * (14 * m) ≤ 2 * (6 * σ 1 m) := by rw [hsig_m, hm_eq]; linarith
      linarith
    linarith
  -- Rule out `3 ≤ b`: `σ(2)/2 * σ(27)/27 = 20/9 > 13/6`
  have hb_le2 : b ≤ 2 := by
    by_contra hgt
    have hb3 : 3 ≤ b := by linarith
    have h3bd := sigma_prime_pow_mono_ratio Nat.prime_three hb3
    have hs3 : σ 1 (3 ^ 3) = 40 := by
      rw [sigma_one_prime_pow Nat.prime_three 3, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_zero]; norm_num
    have hs2 : σ 1 (2 ^ 1) = 3 := by
      rw [sigma_one_prime_pow Nat.prime_two 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    rw [hs3] at h3bd
    rw [ha_eq, hs2] at hsig_m
    rw [ha_eq] at hm_eq
    have h1 : (40 * 3 ^ b) * r ≤ (σ 1 (3 ^ b) * 3 ^ 3) * σ 1 r := Nat.mul_le_mul h3bd hsig_r_ge
    have h40 : 40 * m ≤ 18 * σ 1 m := by
      have : 2 * (40 * m) ≤ 2 * (18 * σ 1 m) := by
        calc 2 * (40 * m) = 4 * ((40 * 3 ^ b) * r) := by rw [hm_eq]; ring
          _ ≤ 4 * ((σ 1 (3 ^ b) * 3 ^ 3) * σ 1 r) := Nat.mul_le_mul_left 4 h1
          _ = 2 * (18 * σ 1 m) := by rw [hsig_m]; ring
      linarith
    linarith
  -- Case split `b = 1` vs `b = 2`
  interval_cases b
  · -- `b = 1`: `m = 6 * r` with `gcd(r, 6) = 1`, forcing `12 ∣ r`, contradiction!
    have hs2 : σ 1 (2 ^ 1) = 3 := by
      rw [sigma_one_prime_pow Nat.prime_two 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    have hs3 : σ 1 (3 ^ 1) = 4 := by
      rw [sigma_one_prime_pow Nat.prime_three 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    rw [ha_eq, hs2, hs3] at hsig_m
    rw [ha_eq] at hm_eq
    have h12 : 12 * σ 1 r = 13 * r := by linarith
    have h3r : 3 ∣ r :=
      dvd_trans (by norm_num : 3 ∣ 12)
        ((by unfold Nat.Coprime; norm_num : Nat.Coprime 12 13).dvd_of_dvd_mul_left ⟨σ 1 r, by linarith⟩)
    exact absurd h3r (Nat.not_dvd_ordCompl Nat.prime_three (Nat.ne_of_gt hm1_pos))
  · -- `b = 2`: `m = 18 * r`, `σ 1 r = r` ⇒ `r = 1` ⇒ `m = 18`!
    have hs2 : σ 1 (2 ^ 1) = 3 := by
      rw [sigma_one_prime_pow Nat.prime_two 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    have hs3 : σ 1 (3 ^ 2) = 13 := by
      rw [sigma_one_prime_pow Nat.prime_three 2, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_zero]; norm_num
    rw [ha_eq, hs2, hs3] at hsig_m
    rw [ha_eq] at hm_eq
    have hr_eq : σ 1 r = r := by linarith
    have hr1 : r = 1 := (sigma_eq_self_iff_one hr_pos).mp hr_eq
    rw [hm_eq, hr1]; norm_num

/-! ## Section 4: Master Structural Obstructions on Friends of `10` -/

private lemma sigma_10 : σ 1 10 = 18 := by
  have h : σ 1 (2 ^ 1 * 5 ^ 1) = σ 1 (2 ^ 1) * σ 1 (5 ^ 1) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 10 = 2 ^ 1 * 5 ^ 1 by norm_num, h, sigma_one_prime_pow Nat.prime_two 1,
    sigma_one_prime_pow (by norm_num : Nat.Prime 5) 1, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num

/-- Every friend `m` of `10` satisfies `5 * σ 1 m = 9 * m` and `5 ∣ m`. -/
theorem friend_of_ten_five_dvd {m : ℕ} (hf : Friendly m 10) :
    5 * σ 1 m = 9 * m ∧ 5 ∣ m := by
  have hrel : 5 * σ 1 m = 9 * m := by
    have h1 := hf.2.2; rw [sigma_10] at h1; linarith
  have h5m : 5 ∣ m := (by unfold Nat.Coprime; norm_num : Nat.Coprime 5 9).dvd_of_dvd_mul_left ⟨σ 1 m, by linarith⟩
  exact ⟨hrel, h5m⟩

/-- **Complete Elimination of ALL Even Friends `m ≠ 10` of `10`:**
Every friend `m ≠ 10` of `10` MUST be odd (`Odd m`). -/
theorem friend_of_ten_odd {m : ℕ} (hf : Friendly m 10) (hne : m ≠ 10) : Odd m := by
  obtain ⟨hrel, h5m⟩ := friend_of_ten_five_dvd hf
  have hm_pos : 0 < m := hf.1
  rcases Nat.even_or_odd m with hev | hodd
  · exfalso
    have h2m : 2 ∣ m := even_iff_two_dvd.mp hev
    set a := m.factorization 2
    set m1 := m / 2 ^ a
    have hsplit1 : 2 ^ a * m1 = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have hcop1 : Nat.Coprime (2 ^ a) m1 := (Nat.coprime_ordCompl Nat.prime_two (Nat.ne_of_gt hm_pos)).pow_left _
    have hm1_pos : 0 < m1 := by
      by_contra h0; have : m1 = 0 := by linarith
      rw [this, mul_zero] at hsplit1; linarith
    have ha1 : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hm_pos)).mp h2m
    have hp5 : Nat.Prime 5 := by norm_num
    have h5m1 : 5 ∣ m1 :=
      ((by unfold Nat.Coprime; norm_num : Nat.Coprime 2 5).pow_left a).symm.dvd_of_dvd_mul_left (hsplit1.symm ▸ h5m)
    set b := m1.factorization 5
    set r := m1 / 5 ^ b
    have hsplit2 : 5 ^ b * r = m1 := Nat.ordProj_mul_ordCompl_eq_self m1 5
    have hcop2 : Nat.Coprime (5 ^ b) r := (Nat.coprime_ordCompl hp5 (Nat.ne_of_gt hm1_pos)).pow_left _
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by linarith
      rw [this, mul_zero] at hsplit2; linarith
    have hb1 : 1 ≤ b := (hp5.dvd_iff_one_le_factorization (Nat.ne_of_gt hm1_pos)).mp h5m1
    have hm_eq : m = 2 ^ a * 5 ^ b * r := by rw [← hsplit1, ← hsplit2]; ring
    have hsig_m : σ 1 m = σ 1 (2 ^ a) * σ 1 (5 ^ b) * σ 1 r := by
      have h1 : σ 1 m = σ 1 (2 ^ a) * σ 1 m1 := by
        conv_lhs => rw [← hsplit1]
        exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1
      have h2 : σ 1 m1 = σ 1 (5 ^ b) * σ 1 r := by
        conv_lhs => rw [← hsplit2]
        exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2
      rw [h1, h2]; ring
    have hsig_r_ge : r ≤ σ 1 r := sigma_ge_self hr_pos
    -- Rule out `2 ≤ a`: `σ(4)/4 * σ(5)/5 = 21/10 > 9/5`
    have ha_eq : a = 1 := by
      by_contra hne1
      have ha2 : 2 ≤ a := by
        rcases lt_or_eq_of_le ha1 with hlt | heq
        · exact hlt
        · exact absurd heq.symm hne1
      have h2bd := sigma_prime_pow_mono_ratio Nat.prime_two ha2
      have h5bd := sigma_prime_pow_mono_ratio hp5 hb1
      have hs2 : σ 1 (2 ^ 2) = 7 := by
        rw [sigma_one_prime_pow Nat.prime_two 2, sum_range_succ, sum_range_succ, sum_range_succ,
          sum_range_zero]; norm_num
      have hs5 : σ 1 (5 ^ 1) = 6 := by
        rw [sigma_one_prime_pow hp5 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
      rw [hs2] at h2bd; rw [hs5] at h5bd
      have hprod : (7 * 2 ^ a) * (6 * 5 ^ b) * r ≤ (σ 1 (2 ^ a) * 2 ^ 2) * (σ 1 (5 ^ b) * 5 ^ 1) * σ 1 r :=
        Nat.mul_le_mul (Nat.mul_le_mul h2bd h5bd) hsig_r_ge
      have h21 : 21 * m ≤ 10 * σ 1 m := by
        have : 2 * (21 * m) ≤ 2 * (10 * σ 1 m) := by rw [hsig_m, hm_eq]; linarith
        linarith
      linarith
    -- Rule out `2 ≤ b`: `σ(2)/2 * σ(25)/25 = 93/50 > 9/5`
    have hb_eq : b = 1 := by
      by_contra hne1
      have hb2 : 2 ≤ b := by
        rcases lt_or_eq_of_le hb1 with hlt | heq
        · exact hlt
        · exact absurd heq.symm hne1
      have h5bd := sigma_prime_pow_mono_ratio hp5 hb2
      have hs2 : σ 1 (2 ^ 1) = 3 := by
        rw [sigma_one_prime_pow Nat.prime_two 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
      have hs5 : σ 1 (5 ^ 2) = 31 := by
        rw [sigma_one_prime_pow hp5 2, sum_range_succ, sum_range_succ, sum_range_succ,
          sum_range_zero]; norm_num
      rw [hs5] at h5bd
      rw [ha_eq, hs2] at hsig_m
      rw [ha_eq] at hm_eq
      have hprod : (31 * 5 ^ b) * r ≤ (σ 1 (5 ^ b) * 5 ^ 2) * σ 1 r := Nat.mul_le_mul h5bd hsig_r_ge
      have h93 : 93 * m ≤ 50 * σ 1 m := by
        have h2 : 2 * (3 * (31 * 5 ^ b * r)) ≤ 2 * (3 * (σ 1 (5 ^ b) * 5 ^ 2 * σ 1 r)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 hprod)
        have hL : 2 * (3 * (31 * 5 ^ b * r)) = 93 * m := by rw [hm_eq]; ring
        have hR : 2 * (3 * (σ 1 (5 ^ b) * 5 ^ 2 * σ 1 r)) = 50 * σ 1 m := by rw [hsig_m]; ring
        linarith
      linarith
    -- `a = 1, b = 1` ⇒ `m = 10 * r`, `σ 1 r = r` ⇒ `r = 1` ⇒ `m = 10`, contradicting `m ≠ 10`!
    have hs2 : σ 1 (2 ^ 1) = 3 := by
      rw [sigma_one_prime_pow Nat.prime_two 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    have hs5 : σ 1 (5 ^ 1) = 6 := by
      rw [sigma_one_prime_pow hp5 1, sum_range_succ, sum_range_succ, sum_range_zero]; norm_num
    rw [ha_eq, hb_eq, hs2, hs5] at hsig_m
    rw [ha_eq, hb_eq] at hm_eq
    have hr_eq : σ 1 r = r := by linarith
    have hr1 : r = 1 := (sigma_eq_self_iff_one hr_pos).mp hr_eq
    exact hne (by rw [hm_eq, hr1]; norm_num)
  · exact hodd

private lemma odd_sum_odd_pow_iff {p : ℕ} (hp : Odd p) :
    ∀ e : ℕ, Odd (∑ i ∈ range (e + 1), p ^ i) ↔ Even e
  | 0 => by simp
  | e + 1 => by
    rw [sum_range_succ]
    have hpow_odd : Odd (p ^ (e + 1)) := hp.pow
    have ih := odd_sum_odd_pow_iff hp e
    constructor
    · intro hodd
      have hsum_even : Even (∑ i ∈ range (e + 1), p ^ i) := by
        rcases Nat.even_or_odd (∑ i ∈ range (e + 1), p ^ i) with hev | hod
        · exact hev
        · exfalso
          exact (Nat.not_even_iff_odd.mpr hodd) (hod.add_odd hpow_odd)
      exact (Nat.not_even_iff_odd.mp fun he => (Nat.not_even_iff_odd.mpr (ih.mpr he)) hsum_even).add_one
    · intro hev
      have hodd_e : Odd e := by
        rcases Nat.even_or_odd e with he | ho
        · exact absurd he.add_one (Nat.not_odd_iff_even.mpr hev)
        · exact ho
      have hsum_even : Even (∑ i ∈ range (e + 1), p ^ i) := by
        rcases Nat.even_or_odd (∑ i ∈ range (e + 1), p ^ i) with he | ho
        · exact he
        · exact absurd (ih.mp ho) (Nat.not_even_iff_odd.mpr hodd_e)
      exact hsum_even.add_odd hpow_odd

private lemma prod_primeFactors_pow_eq_self :
    ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set e := n.factorization p
      set m := n / p ^ e
      have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have he_pos : 0 < e := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp (Nat.minFac_dvd n)
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by linarith
        rw [this, mul_zero] at hsplit; linarith
      have hm_lt : m < n := by
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt he_pos) p)
        nlinarith
      have hpf_pe : (p ^ e).primeFactors = {p} := Nat.primeFactors_pow p (Nat.ne_of_gt he_pos) ▸ hp.primeFactors
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hsplit, Nat.primeFactors_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          hpf_pe, Finset.singleton_union]
      have hp_notMem : p ∉ m.primeFactors := fun hmem =>
        Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn) (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.prod_insert hp_notMem]
      have hcongr : ∏ q ∈ m.primeFactors, q ^ n.factorization q =
          ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqne : q ≠ p := fun heq => hp_notMem (heq ▸ hq)
        have hfac_eq : n.factorization q = m.factorization q := by
          rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization]
          have h0 : (Finsupp.single p 1 : ℕ →₀ ℕ) q = 0 := Finsupp.single_eq_of_ne hqne
          simp [h0]
        rw [hfac_eq]
      rw [hcongr, ih m hm_lt hm_pos, hsplit]

/-- **Odd-Square & `25 ∣ m` Obstruction for Friends of `10`:**
Every friend `m ≠ 10` of `10` is an odd square `m = k ^ 2` divisible by `25`. -/
theorem friend_of_ten_odd_square {m : ℕ} (hf : Friendly m 10) (hne : m ≠ 10) :
    (∃ k : ℕ, Odd k ∧ m = k ^ 2) ∧ 25 ∣ m := by
  obtain ⟨hrel, h5m⟩ := friend_of_ten_five_dvd hf
  have hm_odd := friend_of_ten_odd hf hne
  have hm_pos : 0 < m := hf.1
  have hsig_odd : Odd (σ 1 m) := by
    have h9m : Odd (9 * m) := (by exact ⟨4, by norm_num⟩ : Odd 9).mul hm_odd
    rw [← hrel] at h9m
    exact (Nat.odd_mul.mp h9m).2
  have heven_fac : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with hev | ho
      · exfalso
        have h2m : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp hev) hpm.2.1
        exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
      · exact ho
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop := (Nat.coprime_ordCompl hpm.1 (Nat.ne_of_gt hm_pos)).pow_left (m.factorization p)
    have hmul : σ 1 m = σ 1 (p ^ m.factorization p) * σ 1 (m / p ^ m.factorization p) := by
      conv_lhs => rw [← hsplit]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hmul] at hsig_odd
    have hpow := (Nat.odd_mul.mp hsig_odd).1
    rw [sigma_one_prime_pow hpm.1] at hpow
    exact (odd_sum_odd_pow_iff hp_odd (m.factorization p)).mp hpow
  let k := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hk_sq : k ^ 2 = m := by
    dsimp only [k]; rw [← Finset.prod_pow]
    have hcongr : ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul]
      obtain ⟨t, ht⟩ := heven_fac p hp
      have hdiv : m.factorization p / 2 * 2 = m.factorization p := by
        rw [ht, show t + t = 2 * t by ring, Nat.mul_div_cancel_left _ (by norm_num)]; ring
      rw [hdiv]
    rw [hcongr]
    exact prod_primeFactors_pow_eq_self m hm_pos
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | ho
    · exfalso
      have h2m : 2 ∣ m := hk_sq ▸ dvd_trans (even_iff_two_dvd.mp hev) (dvd_pow_self k (by norm_num))
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
    · exact ho
  have h5k : 5 ∣ k := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow (hk_sq.symm ▸ h5m)
  obtain ⟨t, ht⟩ := h5k
  have h25 : 25 ∣ m := ⟨t ^ 2, by rw [← hk_sq, ht]; ring⟩
  exact ⟨⟨k, hk_odd, hk_sq.symm⟩, h25⟩

private lemma sigma_eq_prod_primeFactors :
    ∀ n : ℕ, 0 < n → σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set e := n.factorization p
      set m := n / p ^ e
      have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left _
      have he_pos : 0 < e := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp (Nat.minFac_dvd n)
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by linarith
        rw [this, mul_zero] at hsplit; linarith
      have hm_lt : m < n := by
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt he_pos) p)
        nlinarith
      have hpf_pe : (p ^ e).primeFactors = {p} := Nat.primeFactors_pow p (Nat.ne_of_gt he_pos) ▸ hp.primeFactors
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hsplit, Nat.primeFactors_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          hpf_pe, Finset.singleton_union]
      have hp_notMem : p ∉ m.primeFactors := fun hmem =>
        Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn) (Nat.dvd_of_mem_primeFactors hmem)
      have hsig_mul : σ 1 n = σ 1 (p ^ e) * σ 1 m := by
        conv_lhs => rw [← hsplit]
        exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
      rw [hsig_mul, ih m hm_lt hm_pos, hpf_eq, Finset.prod_insert hp_notMem]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqne : q ≠ p := fun heq => hp_notMem (heq ▸ hq)
      have hfac_eq : m.factorization q = n.factorization q := by
        rw [← hsplit, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos e)) (Nat.ne_of_gt hm_pos),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization]
        have h0 : (Finsupp.single p 1 : ℕ →₀ ℕ) q = 0 := Finsupp.single_eq_of_ne hqne
        simp [h0]
      rw [hfac_eq]

private lemma sum_even_pow_mod3_of_mod3_ne_one {p : ℕ} (hp : p % 3 = 0 ∨ p % 3 = 2) :
    ∀ b : ℕ, (∑ i ∈ range (2 * b + 1), p ^ i) % 3 = 1 := by
  intro b
  induction b with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, sum_range_succ, sum_range_succ,
      Nat.add_mod, Nat.add_mod (∑ i ∈ range (2 * k + 1), p ^ i), ih]
    rcases hp with hp0 | hp2
    · have h1 : p ^ (2 * k + 1) % 3 = 0 := by rw [Nat.pow_mod, hp0, zero_pow (by norm_num)]; norm_num
      have h2 : p ^ (2 * k + 2) % 3 = 0 := by rw [Nat.pow_mod, hp0, zero_pow (by norm_num)]; norm_num
      rw [h1, h2]
    · have h1 : p ^ (2 * k + 1) % 3 = 2 := by
        rw [Nat.pow_mod, hp2, pow_succ, pow_mul, show 2 ^ 2 = 4 by norm_num, Nat.mul_mod,
          Nat.pow_mod 4]; norm_num
      have h2 : p ^ (2 * k + 2) % 3 = 1 := by
        rw [Nat.pow_mod, hp2, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul,
          show 2 ^ 2 = 4 by norm_num, Nat.pow_mod 4]; norm_num
      rw [h1, h2]

/-- **Mod-3 Prime-Factor Obstruction for Friends of `10`:**
Every friend `m ≠ 10` of `10` MUST have a prime divisor `p` satisfying `p % 3 = 1` (hence `7 ≤ p`). -/
theorem friend_of_ten_has_prime_mod3_eq_one {m : ℕ} (hf : Friendly m 10) (hne : m ≠ 10) :
    ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ 7 ≤ p := by
  obtain ⟨hrel, _⟩ := friend_of_ten_five_dvd hf
  obtain ⟨⟨k, hk_odd, hm_sq⟩, _⟩ := friend_of_ten_odd_square hf hne
  have hm_pos : 0 < m := hf.1
  have h3sig : 3 ∣ σ 1 m :=
    dvd_trans (by norm_num : 3 ∣ 9)
      ((by unfold Nat.Coprime; norm_num : Nat.Coprime 9 5).dvd_of_dvd_mul_left ⟨m, by linarith⟩)
  by_contra hnot
  push Not at hnot
  have hall_one : ∀ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) % 3 = 1 := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hp_mod3 : p % 3 = 0 ∨ p % 3 = 2 := by
      have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
      have hp_ne1 : p % 3 ≠ 1 := by
        intro h1
        have hge7 : 7 ≤ p := by
          have hp2 : p ≠ 2 := fun h2 => by subst h2; norm_num at h1
          have hge2 := hpm.1.two_le
          by_contra hc
          interval_cases p <;> first | (norm_num at h1; done) | (exact (by norm_num : ¬ Nat.Prime 4) hpm.1)
        exact absurd hge7 (not_le.mpr (hnot p hp h1))
      interval_cases h3 : p % 3 <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hp_ne1
    have he_eq : m.factorization p = 2 * k.factorization p := by
      rw [hm_sq, Nat.factorization_pow, Finsupp.smul_apply]; ring
    rw [he_eq, sigma_one_prime_pow hpm.1]
    exact sum_even_pow_mod3_of_mod3_ne_one hp_mod3 _
  have hprod_one : ∀ s : Finset ℕ, (∀ p ∈ s, σ 1 (p ^ m.factorization p) % 3 = 1) →
      (∏ p ∈ s, σ 1 (p ^ m.factorization p)) % 3 = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hall
      rw [Finset.prod_insert ha, Nat.mul_mod, hall a (Finset.mem_insert_self a s),
        ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
  have h1 := hprod_one m.primeFactors hall_one
  rw [← sigma_eq_prod_primeFactors m hm_pos] at h1
  have h0 := Nat.mod_eq_zero_of_dvd h3sig
  linarith

private lemma geom_sum_mul_pred_lt {p e : ℕ} (hp : 2 ≤ p) :
    (p - 1) * (∑ i ∈ range (e + 1), p ^ i) < p * p ^ e := by
  have hgeom : (∑ i ∈ range (e + 1), p ^ i) * (p - 1) = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ p ^ (k + 1) := one_le_pow₀ (by linarith)
      have h2 : p ^ (k + 1) ≤ p ^ (k + 2) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by linarith)
      have hmul : p ^ (k + 1) * (p - 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← _root_.pow_succ]
      rw [hmul]
      have ha := Nat.sub_add_cancel h1
      have hb := Nat.sub_add_cancel h2
      have hc := Nat.sub_add_cancel (le_trans h1 h2)
      linarith
  have h1 : 1 ≤ p ^ (e + 1) := one_le_pow₀ (by linarith)
  have hsub := Nat.sub_add_cancel h1
  have hpow : p * p ^ e = p ^ (e + 1) := (_root_.pow_succ' p e).symm
  rw [mul_comm, hgeom, hpow]
  linarith

/-- **Distinct-Prime-Factor Floor for Friends of `10` (`3 ≤ m.primeFactors.card`):**
Every friend `m ≠ 10` of `10` has at least `3` distinct odd prime factors (including `5` and a
prime `p ≥ 7` with `p % 3 = 1`). -/
theorem friend_of_ten_card_primeFactors_ge_three {m : ℕ} (hf : Friendly m 10) (hne : m ≠ 10) :
    3 ≤ m.primeFactors.card := by
  obtain ⟨hrel, h5m⟩ := friend_of_ten_five_dvd hf
  obtain ⟨p, hp_mem, hp_mod3, hp7⟩ := friend_of_ten_has_prime_mod3_eq_one hf hne
  have hm_pos : 0 < m := hf.1
  have hp5 : Nat.Prime 5 := by norm_num
  have h5_mem : 5 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp5, h5m, Nat.ne_of_gt hm_pos⟩
  have hp_ne5 : p ≠ 5 := by linarith
  have hsub : ({5, p} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h5_mem
    · exact hp_mem
  have h2le : 2 ≤ m.primeFactors.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hp_ne5.symm] at this
    exact this
  by_contra hlt
  have hcard2 : m.primeFactors.card = 2 := by linarith
  have hpf_eq : m.primeFactors = {5, p} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hp_ne5.symm, hcard2])).symm
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hm_prod : m = 5 ^ m.factorization 5 * p ^ m.factorization p := by
    have h := prod_primeFactors_pow_eq_self m hm_pos
    rw [hpf_eq, Finset.prod_pair hp_ne5.symm] at h
    exact h.symm
  have hsig_prod : σ 1 m = σ 1 (5 ^ m.factorization 5) * σ 1 (p ^ m.factorization p) := by
    have h := sigma_eq_prod_primeFactors m hm_pos
    rw [hpf_eq, Finset.prod_pair hp_ne5.symm] at h
    exact h
  have h5bd : 4 * σ 1 (5 ^ m.factorization 5) < 5 * 5 ^ m.factorization 5 := by
    rw [sigma_one_prime_pow hp5]
    exact geom_sum_mul_pred_lt (p := 5) (by norm_num)
  have hpbd : (p - 1) * σ 1 (p ^ m.factorization p) < p * p ^ m.factorization p := by
    rw [sigma_one_prime_pow hp_prime]
    exact geom_sum_mul_pred_lt hp_prime.two_le
  have hmul_lt : (4 * (p - 1)) * σ 1 m < (5 * p) * m := by
    have hpos_sig : 0 < (p - 1) * σ 1 (p ^ m.factorization p) := by
      refine mul_pos (Nat.sub_pos_of_lt hp_prime.one_lt) ?_
      exact lt_of_lt_of_le (pow_pos hp_prime.pos _) (sigma_ge_self (pow_pos hp_prime.pos _))
    have h1 := Nat.mul_lt_mul_of_lt_of_le' h5bd (le_of_lt hpbd) hpos_sig
    have hL : (4 * (p - 1)) * σ 1 m = (4 * σ 1 (5 ^ m.factorization 5)) * ((p - 1) * σ 1 (p ^ m.factorization p)) := by
      conv_lhs => rw [hsig_prod]
      ring
    have hR : (5 * p) * m = (5 * 5 ^ m.factorization 5) * (p * p ^ m.factorization p) := by
      conv_lhs => rw [hm_prod]
      ring
    linarith
  -- Since `7 ≤ p`, `5 * p / (4 * (p - 1)) ≤ 35 / 24 < 9 / 5` (`5 * (5 * p) < 9 * (4 * (p - 1))`!)
  have hsubp := Nat.sub_add_cancel (by linarith : 1 ≤ p)
  have hineq : 5 * (5 * p) < 9 * (4 * (p - 1)) := by linarith
  have hL : (4 * (p - 1)) * (9 * m) < 5 * ((5 * p) * m) := by
    calc (4 * (p - 1)) * (9 * m) = (4 * (p - 1)) * (5 * σ 1 m) := by rw [← hrel]
      _ = 5 * ((4 * (p - 1)) * σ 1 m) := by ring
      _ < 5 * ((5 * p) * m) := Nat.mul_lt_mul_of_pos_left hmul_lt (by norm_num)
  have hR : 5 * ((5 * p) * m) < (4 * (p - 1)) * (9 * m) := by
    calc 5 * ((5 * p) * m) = (5 * (5 * p)) * m := by ring
      _ < (9 * (4 * (p - 1))) * m := Nat.mul_lt_mul_of_pos_right hineq hm_pos
      _ = (4 * (p - 1)) * (9 * m) := by ring
  linarith

/-! ## Section 5: Certified Non-Trivial Friendly Clubs -/

private lemma sigma_6 : σ 1 6 = 12 := by
  have h : σ 1 (2 ^ 1 * 3 ^ 1) = σ 1 (2 ^ 1) * σ 1 (3 ^ 1) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 6 = 2 ^ 1 * 3 ^ 1 by norm_num, h, sigma_one_prime_pow Nat.prime_two 1,
    sigma_one_prime_pow Nat.prime_three 1, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num

private lemma sigma_28 : σ 1 28 = 56 := by
  have h : σ 1 (2 ^ 2 * 7 ^ 1) = σ 1 (2 ^ 2) * σ 1 (7 ^ 1) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 28 = 2 ^ 2 * 7 ^ 1 by norm_num, h, sigma_one_prime_pow Nat.prime_two 2,
    sigma_one_prime_pow (by norm_num : Nat.Prime 7) 1, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_zero]
  norm_num

private lemma sigma_30 : σ 1 30 = 72 := by
  have h1 : σ 1 (6 * 5 ^ 1) = σ 1 6 * σ 1 (5 ^ 1) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 30 = 6 * 5 ^ 1 by norm_num, h1, sigma_6,
    sigma_one_prime_pow (by norm_num : Nat.Prime 5) 1, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num

private lemma sigma_140 : σ 1 140 = 336 := by
  have h1 : σ 1 (28 * 5 ^ 1) = σ 1 28 * σ 1 (5 ^ 1) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 140 = 28 * 5 ^ 1 by norm_num, h1, sigma_28,
    sigma_one_prime_pow (by norm_num : Nat.Prime 5) 1, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num

private lemma sigma_80 : σ 1 80 = 186 := by
  have h : σ 1 (2 ^ 4 * 5 ^ 1) = σ 1 (2 ^ 4) * σ 1 (5 ^ 1) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 80 = 2 ^ 4 * 5 ^ 1 by norm_num, h, sigma_one_prime_pow Nat.prime_two 4,
    sigma_one_prime_pow (by norm_num : Nat.Prime 5) 1, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num

private lemma sigma_200 : σ 1 200 = 465 := by
  have h : σ 1 (2 ^ 3 * 5 ^ 2) = σ 1 (2 ^ 3) * σ 1 (5 ^ 2) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)
  rw [show 200 = 2 ^ 3 * 5 ^ 2 by norm_num, h, sigma_one_prime_pow Nat.prime_two 3,
    sigma_one_prime_pow (by norm_num : Nat.Prime 5) 2,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num

/-- `(6, 28)` is a friendly pair (abundancy index `2`), hence `6` is not solitary. -/
theorem friendly_6_28 : Friendly 6 28 := ⟨by norm_num, by norm_num, by rw [sigma_6, sigma_28]⟩

/-- `(30, 140)` is a friendly pair (abundancy index `12/5`), hence `30` is not solitary. -/
theorem friendly_30_140 : Friendly 30 140 := ⟨by norm_num, by norm_num, by rw [sigma_30, sigma_140]⟩

/-- `(80, 200)` is a friendly pair (abundancy index `93/40`), hence `80` is not solitary. -/
theorem friendly_80_200 : Friendly 80 200 := ⟨by norm_num, by norm_num, by rw [sigma_80, sigma_200]⟩

theorem not_isSolitary_6 : ¬ IsSolitary 6 := fun h => by
  have := h.2 28 (friendly_symm friendly_6_28); norm_num at this

theorem not_isSolitary_30 : ¬ IsSolitary 30 := fun h => by
  have := h.2 140 (friendly_symm friendly_30_140); norm_num at this

theorem not_isSolitary_80 : ¬ IsSolitary 80 := fun h => by
  have := h.2 200 (friendly_symm friendly_80_200); norm_num at this

end ExactFlickerTheorem.Research.PegBoard124
