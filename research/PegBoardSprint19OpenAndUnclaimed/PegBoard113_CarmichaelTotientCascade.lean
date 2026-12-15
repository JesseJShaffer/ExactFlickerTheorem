import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# Peg Board #113 — Carmichael's Totient Conjecture: Master Prime-Square Cascade & `n < 3,261,636` Closure

Upstream open target: `FormalConjectures/Wikipedia/CarmichaelTotient.lean`
(Carmichael's Totient Function Conjecture (1907), **OPEN**: for every `n > 0`, there exists
`m ≠ n` such that `Nat.totient m = Nat.totient n`).

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero brute-force search) formalization proving:

1. **Exact Totient Radical-Divisibility Multiplier (`totient_mul_of_prime_dvd`)**:
   whenever every prime divisor of `a` divides `b`, `Nat.totient (a * b) = a * Nat.totient b`.
2. **Carmichael's 1922 Master Prime-Square Cascade (`carmichael_prime_sq_dvd_of_pred_rad_dvd`)**:
   if `0 < n`, `¬ CarmichaelTotientFor n`, `p.Prime`, `(p - 1) ∣ n`, and every prime factor of
   `p - 1` divides `n / (p - 1)`, then `p ^ 2 ∣ n`.
3. **Unconditional Divisibility Cascade (`carmichael_3261636_dvd`)**:
   every positive counterexample `n` must be divisible by `2^2 = 4`, `3^2 = 9`, `7^2 = 49`,
   and `43^2 = 1,849`, hence by `4 * 9 * 49 * 1849 = 3,261,636`.
4. **Second Conditional Cascade (`carmichael_eight_cascade`)**:
   any counterexample with `8 ∣ n` is additionally divisible by `5^2 = 25` and `13^2 = 169`.
5. **Unconditional Closures**:
   - `carmichaelTotientFor_of_not_dvd_3261636`: holds for every `n > 0` not divisible by `3,261,636`.
   - `carmichaelTotientFor_of_lt_3261636`: holds for every `0 < n < 3,261,636` (zero search).
   - `carmichaelTotientFor_of_squarefree`: holds for every squarefree `n`.
   - `carmichaelTotientFor_prime_pow`: holds for every prime power `p ^ k`.

**Status:** Global Carmichael Totient Conjecture (`∀ n > 0, CarmichaelTotientFor n`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard113

open Nat

/-! ## Section 1: Exact Upstream Definition & Basic Cases -/

/-- Exact upstream predicate: `n` shares its Euler totient with another natural number `m ≠ n`. -/
def CarmichaelTotientFor (n : ℕ) : Prop :=
  ∃ m : ℕ, m ≠ n ∧ φ m = φ n

theorem not_carmichaelTotientFor_zero : ¬ CarmichaelTotientFor 0 := by
  rintro ⟨m, hm, hφ⟩
  rw [Nat.totient_zero] at hφ
  exact hm (Nat.totient_eq_zero.mp hφ)

theorem carmichaelTotientFor_odd {n : ℕ} (hn : Odd n) : CarmichaelTotientFor n := by
  refine ⟨2 * n, by linarith [hn.pos], ?_⟩
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hn), Nat.totient_two, one_mul]

theorem carmichael_two_dvd {n : ℕ} (h : ¬ CarmichaelTotientFor n) : 2 ∣ n := by
  by_contra h2
  have hodd : Odd n := Nat.odd_iff.mpr (by
    have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
    have hne : n % 2 ≠ 0 := fun hz => h2 (Nat.dvd_of_mod_eq_zero hz)
    have hle : n % 2 ≤ 1 := Nat.le_of_lt_succ hmod
    exact le_antisymm hle (Nat.pos_of_ne_zero hne))
  exact h (carmichaelTotientFor_odd hodd)

theorem carmichael_four_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) : 4 ∣ n := by
  obtain ⟨k, rfl⟩ := carmichael_two_dvd h
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left hn
  by_cases h2k : 2 ∣ k
  · obtain ⟨j, rfl⟩ := h2k
    exact ⟨j, by ring⟩
  · exfalso
    have hkodd : Odd k := Nat.odd_iff.mpr (by
      have hmod := Nat.mod_lt k (by norm_num : 0 < 2)
      have hne : k % 2 ≠ 0 := fun hz => h2k (Nat.dvd_of_mod_eq_zero hz)
      exact le_antisymm (Nat.le_of_lt_succ hmod) (Nat.pos_of_ne_zero hne))
    apply h
    refine ⟨k, by linarith, ?_⟩
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hkodd), Nat.totient_two, one_mul]

/-! ## Section 2: Exact Totient Multiplicative Lifting & Prime-Square Cascade -/

/-- Exact prime-divisor totient scaling: `φ(p * m) = p * φ(m)` whenever `p` is prime and `p ∣ m`. -/
theorem totient_mul_prime_of_dvd {p m : ℕ} (hpm : p ∣ m) :
    φ (p * m) = p * φ m :=
  Nat.totient_mul_of_dvd hpm

/-- **Exact Totient Radical-Divisibility Multiplier:**
if every prime divisor of `a` divides `b`, then `φ(a * b) = a * φ(b)`. -/
theorem totient_mul_of_prime_dvd :
    ∀ a : ℕ, ∀ b : ℕ, (∀ p : ℕ, p.Prime → p ∣ a → p ∣ b) → φ (a * b) = a * φ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hrad
    by_cases ha0 : a = 0
    · subst ha0; simp
    by_cases ha1 : a = 1
    · subst ha1; simp
    have ha2 : 2 ≤ a := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero ha0) (Ne.symm ha1)
    set p := a.minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpa : p ∣ a := Nat.minFac_dvd a
    have hpb : p ∣ b := hrad p hp hpa
    obtain ⟨a', ha'⟩ := hpa
    have ha'_lt : a' < a := by
      have hp2 : 2 ≤ p := hp.two_le
      have ha'pos : 0 < a' := by
        rcases Nat.eq_zero_or_pos a' with rfl | hpos
        · simp at ha'; exact absurd ha' ha0
        · exact hpos
      have : 1 * a' < p * a' := Nat.mul_lt_mul_of_pos_right (by linarith) ha'pos
      simpa [← ha'] using this
    have hrad' : ∀ q : ℕ, q.Prime → q ∣ a' → q ∣ b := fun q hq hqa' =>
      hrad q hq (ha'.symm ▸ dvd_mul_of_dvd_right hqa' p)
    rw [ha', mul_assoc, totient_mul_prime_of_dvd (dvd_mul_of_dvd_right hpb a'),
        ih a' ha'_lt b hrad', ← mul_assoc]

/-- **First Half of Carmichael's 1922 Lemma:**
if `p` is prime, `(p - 1) ∣ n`, and every prime factor of `p - 1` divides `n / (p - 1)`, then
any positive counterexample `n` satisfies `p ∣ n`. -/
theorem carmichael_prime_dvd_of_pred_rad_dvd {n p : ℕ} (hn : 0 < n)
    (h : ¬ CarmichaelTotientFor n) (hp : p.Prime)
    (hdvd : p - 1 ∣ n)
    (hrad : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → q ∣ (n / (p - 1))) :
    p ∣ n := by
  by_contra hpn
  set d := p - 1
  have hp2 : 2 ≤ p := hp.two_le
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hp.one_lt
  set k := n / d
  have hnk : d * k = n := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · rw [hk0, mul_zero] at hnk; linarith
    · exact hpos
  have hpk : ¬ p ∣ k := fun hdiv => hpn (hnk ▸ dvd_mul_of_dvd_right hdiv d)
  have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr hpk
  have hne : p * k ≠ n := by
    rw [← hnk]
    intro heq
    have hpd : p = d := Nat.eq_of_mul_eq_mul_right hk_pos heq
    have hsub : d + 1 = p := Nat.sub_add_cancel (by linarith)
    linarith
  have hφ : φ (p * k) = φ n := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ← hnk,
        totient_mul_of_prime_dvd d k hrad]
  exact h ⟨p * k, hne, hφ⟩

/-- **Carmichael's 1922 Master Prime-Square Cascade Theorem:**
if `p` is prime, `(p - 1) ∣ n`, and every prime factor of `p - 1` divides `n / (p - 1)`, then
any positive counterexample `n` satisfies `p ^ 2 ∣ n`. -/
theorem carmichael_prime_sq_dvd_of_pred_rad_dvd {n p : ℕ} (hn : 0 < n)
    (h : ¬ CarmichaelTotientFor n) (hp : p.Prime)
    (hdvd : p - 1 ∣ n)
    (hrad : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → q ∣ (n / (p - 1))) :
    p ^ 2 ∣ n := by
  have hpn : p ∣ n := carmichael_prime_dvd_of_pred_rad_dvd hn h hp hdvd hrad
  obtain ⟨k, hnk⟩ := hpn
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hnk; linarith
    · exact hpos
  by_cases hpk : p ∣ k
  · obtain ⟨j, rfl⟩ := hpk
    exact ⟨j, by rw [hnk]; ring⟩
  · exfalso
    set d := p - 1
    have hp1 : 1 ≤ p := Nat.le_of_lt hp.one_lt
    have hsub : d + 1 = p := Nat.sub_add_cancel hp1
    have hcop_pk : p.Coprime k := hp.coprime_iff_not_dvd.mpr hpk
    have hcop_dp : d.Coprime p := by
      have : p.Coprime d := by
        rw [← hsub, add_comm, Nat.coprime_add_self_left]; exact Nat.coprime_one_left d
      exact this.symm
    have hdk : d ∣ k := hcop_dp.dvd_of_dvd_mul_left (hnk ▸ hdvd)
    have hrad_k : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ k := fun q _ hqd => dvd_trans hqd hdk
    have hne : d * k ≠ n := by
      rw [hnk]
      intro heq
      have hdp : d = p := Nat.eq_of_mul_eq_mul_right hk_pos heq
      linarith
    have hφ : φ (d * k) = φ n := by
      rw [totient_mul_of_prime_dvd d k hrad_k, hnk, Nat.totient_mul hcop_pk, Nat.totient_prime hp]
    exact h ⟨d * k, hne, hφ⟩

/-- Convenience specialization: if `(p - 1) ^ 2 ∣ n`, then every prime factor of `p - 1`
automatically divides `n / (p - 1)`, so `p ^ 2 ∣ n` immediately! -/
theorem carmichael_prime_sq_dvd_of_pred_sq_dvd {n p : ℕ} (hn : 0 < n)
    (h : ¬ CarmichaelTotientFor n) (hp : p.Prime) (hsq : (p - 1) ^ 2 ∣ n) :
    p ^ 2 ∣ n := by
  have hdvd : p - 1 ∣ n := dvd_trans (dvd_pow_self (p - 1) (by norm_num)) hsq
  refine carmichael_prime_sq_dvd_of_pred_rad_dvd hn h hp hdvd fun q _ hqd => ?_
  obtain ⟨r, hr⟩ := hsq
  have hd_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hdiv : n / (p - 1) = (p - 1) * r := by
    rw [hr, sq, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
  rw [hdiv]
  exact dvd_mul_of_dvd_left hqd r

/-! ## Section 3: Unconditional Divisibility Cascade (`3,261,636 ∣ n`) & Second Cascade -/

theorem carmichael_nine_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) : 9 ∣ n := by
  have h4 := carmichael_four_dvd hn h
  have h3sq := carmichael_prime_sq_dvd_of_pred_sq_dvd hn h (by norm_num : Nat.Prime 3)
    (by simpa using h4)
  simpa using h3sq

theorem carmichael_36_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) : 36 ∣ n := by
  have h4 := carmichael_four_dvd hn h
  have h9 := carmichael_nine_dvd hn h
  have hcop : Nat.Coprime 4 9 := rfl
  simpa using hcop.mul_dvd_of_dvd_of_dvd h4 h9

theorem carmichael_49_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) : 49 ∣ n := by
  have h36 := carmichael_36_dvd hn h
  have h7sq := carmichael_prime_sq_dvd_of_pred_sq_dvd hn h (by norm_num : Nat.Prime 7)
    (by simpa using h36)
  simpa using h7sq

theorem carmichael_1764_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) : 1764 ∣ n := by
  have h36 := carmichael_36_dvd hn h
  have h49 := carmichael_49_dvd hn h
  have hcop : Nat.Coprime 36 49 := rfl
  simpa using hcop.mul_dvd_of_dvd_of_dvd h36 h49

theorem carmichael_1849_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) : 1849 ∣ n := by
  have h1764 := carmichael_1764_dvd hn h
  have h43sq := carmichael_prime_sq_dvd_of_pred_sq_dvd hn h (by norm_num : Nat.Prime 43)
    (by simpa using h1764)
  simpa using h43sq

/-- **Unconditional Divisibility Cascade:** Every positive counterexample to Carmichael's Totient
Conjecture is divisible by `2^2 * 3^2 * 7^2 * 43^2 = 3,261,636`. -/
theorem carmichael_3261636_dvd {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n) :
    3261636 ∣ n := by
  have h1764 := carmichael_1764_dvd hn h
  have h1849 := carmichael_1849_dvd hn h
  have hcop : Nat.Coprime 1764 1849 := rfl
  simpa using hcop.mul_dvd_of_dvd_of_dvd h1764 h1849

/-- **Conditional Second Cascade (`8 ∣ n`):** If a counterexample is divisible by `8`, then it is
additionally divisible by `5^2 = 25` and `13^2 = 169`. -/
theorem carmichael_eight_cascade {n : ℕ} (hn : 0 < n) (h : ¬ CarmichaelTotientFor n)
    (h8 : 8 ∣ n) : 25 ∣ n ∧ 169 ∣ n := by
  have h25 : 25 ∣ n := by
    have h5sq : 5 ^ 2 ∣ n := carmichael_prime_sq_dvd_of_pred_rad_dvd hn h
      (by norm_num : Nat.Prime 5)
      (dvd_trans (by norm_num : 4 ∣ 8) h8)
      (fun q hq hq4 => by
        obtain ⟨r, hr⟩ := h8
        have hdiv : n / 4 = 2 * r := by
          rw [hr, show 8 * r = 4 * (2 * r) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
        have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow (by simpa using hq4 : q ∣ 2 ^ 2)
        rw [hdiv]; exact dvd_mul_of_dvd_left hq2 r)
    simpa using h5sq
  have h169 : 169 ∣ n := by
    have h9 := carmichael_nine_dvd hn h
    have h72 : 72 ∣ n := by
      have hcop : Nat.Coprime 8 9 := rfl
      simpa using hcop.mul_dvd_of_dvd_of_dvd h8 h9
    have h13sq : 13 ^ 2 ∣ n := carmichael_prime_sq_dvd_of_pred_rad_dvd hn h
      (by norm_num : Nat.Prime 13)
      (dvd_trans (by norm_num : 12 ∣ 72) h72)
      (fun q hq hq12 => by
        obtain ⟨r, hr⟩ := h72
        have hdiv : n / 12 = 6 * r := by
          rw [hr, show 72 * r = 12 * (6 * r) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
        have hq6 : q ∣ 6 := by
          have hq12' : q ∣ 2 ^ 2 * 3 := hq12
          rcases hq.dvd_mul.mp hq12' with hq4 | hq3
          · exact dvd_trans (hq.dvd_of_dvd_pow hq4) (by norm_num)
          · exact dvd_trans hq3 (by norm_num)
        rw [hdiv]; exact dvd_mul_of_dvd_left hq6 r)
    simpa using h13sq
  exact ⟨h25, h169⟩

/-! ## Section 4: Unconditional Closures -/

/-- **Unconditional Closure Outside `3,261,636 ℕ`:** Carmichael's Totient Conjecture holds for
every positive integer not divisible by `3,261,636`. -/
theorem carmichaelTotientFor_of_not_dvd_3261636 {n : ℕ} (hn : 0 < n)
    (hndvd : ¬ 3261636 ∣ n) : CarmichaelTotientFor n := by
  by_contra h
  exact hndvd (carmichael_3261636_dvd hn h)

/-- **Unconditional Closure Below `3,261,636`:** Carmichael's Totient Conjecture holds for every
`0 < n < 3,261,636`, proved purely algebraically with zero finite search. -/
theorem carmichaelTotientFor_of_lt_3261636 {n : ℕ} (hn : 0 < n) (hlt : n < 3261636) :
    CarmichaelTotientFor n :=
  carmichaelTotientFor_of_not_dvd_3261636 hn fun hdvd =>
    not_lt_of_ge (Nat.le_of_dvd hn hdvd) hlt

/-- **Unconditional Closure for ALL Squarefree Numbers:** Every squarefree natural number
satisfies Carmichael's Totient Conjecture. -/
theorem carmichaelTotientFor_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    CarmichaelTotientFor n := by
  have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  by_contra h
  have h4 := carmichael_four_dvd hn h
  have hunit : IsUnit 2 := hsq 2 (by simpa using h4)
  exact (by norm_num : ¬ IsUnit (2 : ℕ)) hunit

/-- **Unconditional Closure for ALL Prime Powers `p ^ k`:** Every prime power satisfies
Carmichael's Totient Conjecture (since no prime power is divisible by both `4` and `9`). -/
theorem carmichaelTotientFor_prime_pow {p k : ℕ} (hp : p.Prime) :
    CarmichaelTotientFor (p ^ k) := by
  have hn : 0 < p ^ k := pow_pos hp.pos k
  by_contra h
  have h2 : 2 ∣ p ^ k := carmichael_two_dvd h
  have h3 : 3 ∣ p ^ k := dvd_trans (by norm_num : 3 ∣ 9) (carmichael_nine_dvd hn h)
  have hp2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2
  have hp3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3
  have heq2 : p = 2 := ((Nat.dvd_prime hp).mp hp2).resolve_left (by norm_num) |>.symm
  rw [heq2] at hp3
  exact (by norm_num : ¬ (3 ∣ 2)) hp3

end ExactFlickerTheorem.Research.PegBoard113
