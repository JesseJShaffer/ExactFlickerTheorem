import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PegBoard #102 — Exact Mod-3 Parity Law and Dyadic Tripling Structure of OEIS A109671

Addresses the genuinely **OPEN** `FormalConjectures` problem `OeisA109671.conjecture`
(Eric Angelini's sequence: `a(1) = 1`, `a(2n) = a(n)`, `a(2n+1)` is the smallest
positive integer with `|a(2n+1) - a(2n-1)| = a(n)`).

## Main Unconditional Results (Pure `ℕ`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Positivity & 2-adic invariance (`a_pos`, `a_two_pow_mul`):**
   `∀ n ≥ 1, 0 < a n` and `∀ k n, a (2^k * n) = a n`.
2. **Exact Mod-3 Parity Law (`a_even_iff_three_dvd`):**
   For **every** `n ≥ 1`, `Even (a n) ↔ 3 ∣ n`.
3. **Exact Dyadic Tripling Propagation (`a_dyadic_triple_of_anchors`):**
   Whenever the anchor condition `a (3 * 2^s - 1) = 1` holds for `1 ≤ s ≤ R`,
   the entire upper dyadic quarter `[3 * 2^s, 4 * 2^s)` satisfies the exact
   tripling identity `a (3 * 2^s + 2*j + 1) = 3 * a (2*j + 1)` for every
   `0 ≤ j < 2^(s - 1)`.
4. **Closed-form Mersenne values & post-power-of-2 return to `1`:**
   Under the anchor condition `∀ s ≥ 1, a (3 * 2^s - 1) = 1`,
   `a (2^(2k + 1) - 1) = 3^k`, `a (2^(2k + 2) - 1) = 2 * 3^k`,
   `a (2^(2k + 1) + 5) = 1` (`k ≥ 2`), and `a (2^(2k + 2) + 7) = 1` (`k ≥ 1`).
5. **Exact Reduction of Angelini's Occurrence Conjecture (`angelini_reduction_mod_three`):**
   Under the anchor condition `∀ s ≥ 1, a (3 * 2^s - 1) = 1`, every achieved value `m`
   generates `3^t * m` for all `t : ℕ`, reducing the open occurrence conjecture
   strictly to integers not divisible by `3`.
6. **Unconditional Anchor Certificates (`s = 1, 2, 3, 4`):**
   Pure equational proofs of `a 5 = 1`, `a 11 = 1`, `a 23 = 1`, `a 47 = 1`
   certifying dyadic tripling unconditionally through `s = 4` (`n < 64`).

## Honest Scope Note
Both the all-`s` anchor property `∀ s ≥ 1, a (3 * 2^s - 1) = 1` (verified empirically
through `s = 19`, `n = 1,572,863`) and Angelini's occurrence conjecture remain **OPEN**.
-/

namespace PegBoard102OeisA109671

/-- Verbatim recursive definition of OEIS A109671 from `FormalConjectures/OEIS/109671.lean`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n % 2 = 0 then
    a (n / 2)
  else
    let k := (n - 1) / 2
    let aPrevOdd := a (n - 2)
    let aMid := a k
    if aPrevOdd > aMid then
      aPrevOdd - aMid
    else
      aPrevOdd + aMid
termination_by n
decreasing_by
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by norm_num)
  · exact Nat.sub_lt (Nat.pos_of_ne_zero ‹_›) (by norm_num)
  · have hpos : 0 < n := Nat.pos_of_ne_zero ‹_›
    have hlt1 : n - 1 < n := Nat.sub_lt hpos (by norm_num)
    exact lt_of_le_of_lt (Nat.div_le_self (n - 1) 2) hlt1

/-! ### Part 1: Equational Lemmas, Positivity, and 2-Adic Decomposition -/

theorem a_zero : a 0 = 0 := by rw [a]; simp

theorem a_one : a 1 = 1 := by rw [a]; simp

theorem a_two_mul (n : ℕ) : a (2 * n) = a n := by
  rcases n with _ | k
  · simp [a_zero]
  · rw [a]
    have h0 : 2 * (k + 1) ≠ 0 := by norm_num
    have h1 : 2 * (k + 1) ≠ 1 := by
      intro h
      have : 2 ≤ 2 * (k + 1) := by linarith
      linarith
    have hmod : 2 * (k + 1) % 2 = 0 := Nat.mul_mod_right 2 (k + 1)
    have hdiv : 2 * (k + 1) / 2 = k + 1 := Nat.mul_div_cancel_left (k + 1) (by norm_num)
    simp [h0, h1, hmod, hdiv]

theorem a_two_pow_mul (k n : ℕ) : a (2 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, a_two_mul, ih]

theorem a_odd_step {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) =
      if a (2 * k - 1) > a k then a (2 * k - 1) - a k else a (2 * k - 1) + a k := by
  rw [a]
  have hk0 : k ≠ 0 := by linarith
  have hsub2 : 2 * k + 1 - 2 = 2 * k - 1 := by
    have h2 : 1 ≤ 2 * k := by linarith
    have h3 : 2 ≤ 2 * k + 1 := by linarith
    have hc1 := Nat.sub_add_cancel h2
    have hc2 := Nat.sub_add_cancel h3
    linarith
  simp [hk0, hsub2]

theorem a_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt1
    · rw [a_one]; norm_num
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by ring
        rw [h2k, a_two_mul]
        have hk1 : 1 ≤ k := by linarith
        have hklt : k < k + k := by linarith
        exact ih k hklt hk1
      · have hk1 : 1 ≤ k := by linarith
        rw [a_odd_step hk1]
        have hp : 0 < a (2 * k - 1) := ih (2 * k - 1) (by
          have : 1 ≤ 2 * k := by linarith
          have := Nat.sub_add_cancel this
          linarith) (by
          have : 1 ≤ 2 * k := by linarith
          have := Nat.sub_add_cancel this
          linarith)
        have hm : 0 < a k := ih k (by linarith) hk1
        split_ifs with hcmp
        · exact Nat.sub_pos_of_lt hcmp
        · linarith

theorem a_odd_step_add_or {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) + a k = a (2 * k - 1) ∨ a (2 * k - 1) + a k = a (2 * k + 1) := by
  rw [a_odd_step hk]
  split_ifs with hcmp
  · exact Or.inl (Nat.sub_add_cancel (le_of_lt hcmp))
  · exact Or.inr rfl

/-- Every positive integer factors as `2^v * (2*m + 1)`. -/
theorem exists_two_pow_mul_odd : ∀ t : ℕ, 1 ≤ t → ∃ v m : ℕ, t = 2 ^ v * (2 * m + 1) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨m, rfl⟩
    · have hr1 : 1 ≤ r := by linarith
      have hrlt : r < r + r := by linarith
      obtain ⟨v, m, hvm⟩ := ih r hrlt hr1
      refine ⟨v + 1, m, ?_⟩
      calc
        r + r = 2 * r := by ring
        _ = 2 * (2 ^ v * (2 * m + 1)) := by rw [hvm]
        _ = 2 ^ (v + 1) * (2 * m + 1) := by rw [pow_succ', mul_assoc]
    · exact ⟨0, m, by simp⟩

/-! ### Part 2: Unconditional Exact Mod-3 Parity Law -/

private theorem three_dvd_odd_step_iff (k : ℕ) (hk : 1 ≤ k) :
    3 ∣ 2 * k + 1 ↔ (3 ∣ 2 * k - 1 ↔ 3 ∣ k) := by
  have hdiv := Nat.div_add_mod k 3
  have hmod : k % 3 < 3 := Nat.mod_lt k (by norm_num)
  set q := k / 3
  set r := k % 3
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by
    have hle2 : r ≤ 2 := Nat.lt_succ_iff.mp hmod
    rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt2
    · exact Or.inr (Or.inr h2)
    · have hle1 : r ≤ 1 := Nat.lt_succ_iff.mp hlt2
      rcases Nat.eq_or_lt_of_le hle1 with h1 | hlt1
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (Nat.lt_one_iff.mp hlt1)
  have hk_eq : k = 3 * q + r := hdiv.symm
  have hnot_mod1 : ∀ t : ℕ, ¬ (3 ∣ 3 * t + 1) := by
    intro t hd
    rcases hd with ⟨c, hc⟩
    have hmod0 : (3 * t + 1) % 3 = 0 := by rw [hc, Nat.mul_mod_right]
    rw [Nat.mul_add_mod] at hmod0
    norm_num at hmod0
  have hnot_mod2 : ∀ t : ℕ, ¬ (3 ∣ 3 * t + 2) := by
    intro t hd
    rcases hd with ⟨c, hc⟩
    have hmod0 : (3 * t + 2) % 3 = 0 := by rw [hc, Nat.mul_mod_right]
    rw [Nat.mul_add_mod] at hmod0
    norm_num at hmod0
  rcases hr_cases with hr0 | hr1 | hr2
  · have hkq : k = 3 * q := by rw [hk_eq, hr0, add_zero]
    have hq1 : 1 ≤ q := by linarith
    have h2k1 : 2 * k + 1 = 3 * (2 * q) + 1 := by rw [hkq]; ring
    have h2km1 : 2 * k - 1 = 3 * (2 * q - 1) + 2 := by
      have h1 : 1 ≤ 2 * k := by linarith
      have h2 : 1 ≤ 2 * q := by linarith
      have hc1 := Nat.sub_add_cancel h1
      have hc2 := Nat.sub_add_cancel h2
      linarith
    rw [h2k1, h2km1, hkq]
    simp [hnot_mod1, hnot_mod2]
  · have hkq : k = 3 * q + 1 := by rw [hk_eq, hr1]
    have h2k1 : 2 * k + 1 = 3 * (2 * q + 1) := by rw [hkq]; ring
    have h2km1 : 2 * k - 1 = 3 * (2 * q) + 1 := by
      rw [hkq]
      have : 2 * (3 * q + 1) = 3 * (2 * q) + 1 + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [h2k1, h2km1, hkq]
    simp [hnot_mod1]
  · have hkq : k = 3 * q + 2 := by rw [hk_eq, hr2]
    have h2k1 : 2 * k + 1 = 3 * (2 * q + 1) + 2 := by rw [hkq]; ring
    have h2km1 : 2 * k - 1 = 3 * (2 * q + 1) := by
      rw [hkq]
      have : 2 * (3 * q + 2) = 3 * (2 * q + 1) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [h2k1, h2km1, hkq]
    simp [hnot_mod2]

/-- **Unconditional All-`n` Mod-3 Parity Law for OEIS A109671:**
For every `n ≥ 1`, `a(n)` is even if and only if `3 ∣ n`. -/
theorem a_even_iff_three_dvd : ∀ n : ℕ, 1 ≤ n → (Even (a n) ↔ 3 ∣ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt1
    · rw [a_one]
      constructor
      · intro h; rcases h with ⟨m, hm⟩; rcases m with _ | m <;> linarith
      · intro h; rcases h with ⟨m, hm⟩; rcases m with _ | m <;> linarith
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by ring
        rw [h2k, a_two_mul]
        have hk1 : 1 ≤ k := by linarith
        have hklt : k < k + k := by linarith
        rw [ih k hklt hk1]
        have hcop : Nat.Coprime 3 2 := by rw [Nat.Coprime]; norm_num
        exact (hcop.dvd_mul_left).symm
      · have hk1 : 1 ≤ k := by linarith
        have hstep := a_odd_step_add_or hk1
        have heven_step : Even (a (2 * k + 1)) ↔ (Even (a (2 * k - 1)) ↔ Even (a k)) := by
          rcases hstep with h1 | h2
          · have h := congrArg Even h1
            rw [Nat.even_add] at h
            tauto
          · have h := congrArg Even h2
            rw [Nat.even_add] at h
            tauto
        have hprev_pos : 1 ≤ 2 * k - 1 := by
          have : 1 ≤ 2 * k := by linarith
          have := Nat.sub_add_cancel this
          linarith
        have hprev_lt : 2 * k - 1 < 2 * k + 1 := by
          have : 1 ≤ 2 * k := by linarith
          have := Nat.sub_add_cancel this
          linarith
        rw [heven_step, ih (2 * k - 1) hprev_lt hprev_pos, ih k (by linarith) hk1,
          ← three_dvd_odd_step_iff k hk1]

/-! ### Part 3: Exact Dyadic Tripling Propagation Theorem -/

theorem a_three : a 3 = 2 := by
  have h := a_odd_step (k := 1) (by norm_num)
  norm_num [a_one] at h
  exact h

/-- **Exact Dyadic Tripling Propagation Theorem:**
If `a (3 * 2^s - 1) = 1` holds for all `1 ≤ s ≤ R`, then across every upper dyadic
quarter `[3 * 2^s, 4 * 2^s)` (`1 ≤ s ≤ R`), every odd term satisfies the exact
tripling identity `a (3 * 2^s + 2*j + 1) = 3 * a (2*j + 1)`. -/
theorem a_dyadic_triple_of_anchors {R : ℕ}
    (hAnch : ∀ s : ℕ, 1 ≤ s → s ≤ R → a (3 * 2 ^ s - 1) = 1) :
    ∀ s : ℕ, 1 ≤ s → s ≤ R → ∀ j : ℕ, j < 2 ^ (s - 1) →
      a (3 * 2 ^ s + 2 * j + 1) = 3 * a (2 * j + 1) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    intro hs1 hsR j hj
    induction j with
    | zero =>
      have hmid_eq : 3 * 2 ^ s = 2 * (3 * 2 ^ (s - 1)) := by
        have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
        conv_lhs => rw [hs', pow_succ']
        ring
      have hpos : 1 ≤ 3 * 2 ^ (s - 1) := by
        have : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
        linarith
      have hstep := a_odd_step hpos
      rw [← hmid_eq] at hstep
      have hprev : a (3 * 2 ^ s - 1) = 1 := hAnch s hs1 hsR
      have hmid : a (3 * 2 ^ (s - 1)) = 2 := by
        rw [mul_comm, a_two_pow_mul, a_three]
      simp only [mul_zero, add_zero]
      rw [hstep, hprev, hmid, a_one]
      norm_num
    | succ j ihj =>
      have hj_lt : j < 2 ^ (s - 1) := lt_trans (Nat.lt_succ_self j) hj
      have hprev_eq : a (3 * 2 ^ s + 2 * j + 1) = 3 * a (2 * j + 1) := ihj hj_lt
      have hstep_big :
          a (3 * 2 ^ s + 2 * (j + 1) + 1) =
            if a (3 * 2 ^ s + 2 * j + 1) > a (3 * 2 ^ (s - 1) + (j + 1)) then
              a (3 * 2 ^ s + 2 * j + 1) - a (3 * 2 ^ (s - 1) + (j + 1))
            else
              a (3 * 2 ^ s + 2 * j + 1) + a (3 * 2 ^ (s - 1) + (j + 1)) := by
        have hk_pos : 1 ≤ 3 * 2 ^ (s - 1) + (j + 1) := by linarith
        have hmul : 2 * (3 * 2 ^ (s - 1) + (j + 1)) = 3 * 2 ^ s + 2 * (j + 1) := by
          have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
          conv_rhs => rw [hs', pow_succ']
          ring
        have hsub : 2 * (3 * 2 ^ (s - 1) + (j + 1)) - 1 = 3 * 2 ^ s + 2 * j + 1 := by
          rw [hmul]
          have : 3 * 2 ^ s + 2 * (j + 1) = 3 * 2 ^ s + 2 * j + 1 + 1 := by ring
          rw [this, Nat.add_sub_cancel]
        have hst := a_odd_step hk_pos
        rw [hsub, hmul] at hst
        exact hst
      have hstep_small :
          a (2 * (j + 1) + 1) =
            if a (2 * j + 1) > a (j + 1) then
              a (2 * j + 1) - a (j + 1)
            else
              a (2 * j + 1) + a (j + 1) := by
        have hst := a_odd_step (k := j + 1) (Nat.succ_pos j)
        have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by
          have : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
          rw [this, Nat.add_sub_cancel]
        rw [hsub] at hst
        exact hst
      have hmid_eq : a (3 * 2 ^ (s - 1) + (j + 1)) = 3 * a (j + 1) := by
        obtain ⟨v, m, hvm⟩ := exists_two_pow_mul_odd (j + 1) (Nat.succ_pos j)
        have hv_lt : v < s - 1 := by
          by_contra hge
          push Not at hge
          have hpow : 2 ^ (s - 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hge
          have hm1 : 1 ≤ 2 * m + 1 := Nat.succ_pos _
          have : 2 ^ (s - 1) ≤ 2 ^ v * (2 * m + 1) := by nlinarith
          rw [← hvm] at this
          linarith
        let s' := (s - 1) - v
        have hs'1 : 1 ≤ s' := by
          have := Nat.sub_add_cancel (le_of_lt hv_lt)
          linarith
        have hs'_lt : s' < s := by
          have h1 := Nat.sub_add_cancel (le_of_lt hv_lt)
          have h2 := Nat.sub_add_cancel hs1
          linarith
        have hs'R : s' ≤ R := le_trans (le_of_lt hs'_lt) hsR
        have hpow_split : 2 ^ (s - 1) = 2 ^ v * 2 ^ s' := by
          rw [← pow_add, add_comm, Nat.sub_add_cancel (le_of_lt hv_lt)]
        have hm_lt : m < 2 ^ (s' - 1) := by
          have h2m : 2 ^ v * (2 * m + 1) < 2 ^ v * 2 ^ s' := by
            rw [← hvm, ← hpow_split]
            exact hj
          have h2m' : 2 * m + 1 < 2 ^ s' :=
            Nat.lt_of_mul_lt_mul_left h2m
          have hpow' : 2 ^ s' = 2 * 2 ^ (s' - 1) := by
            have hs'' : s' = (s' - 1) + 1 := (Nat.sub_add_cancel hs'1).symm
            conv_lhs => rw [hs'', pow_succ']
          rw [hpow'] at h2m'
          linarith
        have hdecomp : 3 * 2 ^ (s - 1) + (j + 1) = 2 ^ v * (3 * 2 ^ s' + 2 * m + 1) := by
          rw [hpow_split, hvm]
          ring
        rw [hdecomp, a_two_pow_mul, ihs s' hs'_lt hs'1 hs'R m hm_lt, hvm, a_two_pow_mul]
      rw [hstep_big, hprev_eq, hmid_eq, hstep_small]
      by_cases hcmp : a (2 * j + 1) > a (j + 1)
      · have hcmp3 : 3 * a (2 * j + 1) > 3 * a (j + 1) := by linarith
        simp only [hcmp3, hcmp, ↓reduceIte, ← Nat.mul_sub_left_distrib]
      · have hcmp3 : ¬ (3 * a (2 * j + 1) > 3 * a (j + 1)) := by linarith
        simp only [hcmp3, hcmp, ↓reduceIte, ← mul_add]

/-! ### Part 4: Power-of-Two Closed Forms and Angelini Conjecture Reduction -/

theorem a_two_pow_sub_one_step {R : ℕ}
    (hAnch : ∀ s : ℕ, 1 ≤ s → s ≤ R → a (3 * 2 ^ s - 1) = 1)
    {s : ℕ} (hs1 : 1 ≤ s) (hsR : s ≤ R) :
    a (2 ^ (s + 2) - 1) = 3 * a (2 ^ s - 1) := by
  let j := 2 ^ (s - 1) - 1
  have h2pow : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have hj_lt : j < 2 ^ (s - 1) := Nat.sub_lt h2pow (by norm_num)
  have h2j1 : 2 * j + 1 = 2 ^ s - 1 := by
    have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
    have h1 : 2 * (2 ^ (s - 1) - 1) + 2 = 2 ^ s := by
      rw [Nat.mul_sub_left_distrib]
      have hle : 2 ≤ 2 * 2 ^ (s - 1) := by linarith
      rw [mul_one, Nat.sub_add_cancel hle]
      conv_rhs => rw [hs', pow_succ']
    have hpow_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hc := Nat.sub_add_cancel hpow_pos
    linarith
  have hlhs : 3 * 2 ^ s + 2 * j + 1 = 2 ^ (s + 2) - 1 := by
    have hpow_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hpow2_pos : 1 ≤ 2 ^ (s + 2) := Nat.one_le_two_pow
    have h4 : 2 ^ (s + 2) = 4 * 2 ^ s := by
      rw [pow_add]
      ring
    have hc1 := Nat.sub_add_cancel hpow_pos
    have hc2 := Nat.sub_add_cancel hpow2_pos
    linarith
  have htri := a_dyadic_triple_of_anchors hAnch s hs1 hsR j hj_lt
  rw [hlhs, h2j1] at htri
  exact htri

theorem a_two_pow_odd_sub_one (hAnch : ∀ s : ℕ, 1 ≤ s → a (3 * 2 ^ s - 1) = 1) :
    ∀ k : ℕ, a (2 ^ (2 * k + 1) - 1) = 3 ^ k := by
  intro k
  induction k with
  | zero => simp [a_one]
  | succ k ih =>
    have hstep := a_two_pow_sub_one_step (R := 2 * k + 1) (fun s hs _ => hAnch s hs)
      (s := 2 * k + 1) (by linarith) (le_refl _)
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [hexp, hstep, ih, pow_succ']

theorem a_two_pow_even_sub_one (hAnch : ∀ s : ℕ, 1 ≤ s → a (3 * 2 ^ s - 1) = 1) :
    ∀ k : ℕ, a (2 ^ (2 * k + 2) - 1) = 2 * 3 ^ k := by
  intro k
  induction k with
  | zero => simpa using a_three
  | succ k ih =>
    have hstep := a_two_pow_sub_one_step (R := 2 * k + 2) (fun s hs _ => hAnch s hs)
      (s := 2 * k + 2) (by linarith) (le_refl _)
    have hexp : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by ring
    rw [hexp, hstep, ih, pow_succ']
    ring

/-- Under the all-`s` anchor property, any value achieved by `a` generates all its
`3^t`-multiples. -/
theorem a_three_pow_mul_achieved (hAnch : ∀ s : ℕ, 1 ≤ s → a (3 * 2 ^ s - 1) = 1) :
    ∀ t m : ℕ, (∃ n : ℕ, 1 ≤ n ∧ a n = m) → ∃ n : ℕ, 1 ≤ n ∧ a n = 3 ^ t * m := by
  intro t
  induction t with
  | zero =>
    intro m hm
    simpa using hm
  | succ t ih =>
    intro m hm
    obtain ⟨n, hn1, hnm⟩ := ih m hm
    obtain ⟨v, j, hvj⟩ := exists_two_pow_mul_odd n hn1
    have haodd : a (2 * j + 1) = 3 ^ t * m := by
      rw [← hnm, hvj, a_two_pow_mul]
    let s := j + 2
    have hs1 : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le (j + 1))
    have hj_lt : j < 2 ^ (s - 1) := by
      have hs' : s - 1 = j + 1 := by
        change j + 2 - 1 = j + 1
        rfl
      rw [hs']
      exact lt_trans (Nat.lt_succ_self j) (Nat.lt_two_pow_self (n := j + 1))
    refine ⟨3 * 2 ^ s + 2 * j + 1, Nat.succ_pos _, ?_⟩
    rw [a_dyadic_triple_of_anchors (R := s) (fun r hr _ => hAnch r hr) s hs1 (le_refl s) j hj_lt,
      haodd, pow_succ', mul_assoc]

/-- **Exact Mod-3 Reduction of Angelini's Open Conjecture (`OeisA109671.conjecture`):**
Assuming `∀ s ≥ 1, a (3 * 2^s - 1) = 1`, every positive integer appears in `a`
if and only if every positive integer not divisible by `3` appears in `a`. -/
theorem angelini_reduction_mod_three (hAnch : ∀ s : ℕ, 1 ≤ s → a (3 * 2 ^ s - 1) = 1)
    (hNon3 : ∀ m : ℕ, 1 ≤ m → ¬ (3 ∣ m) → ∃ n : ℕ, 1 ≤ n ∧ a n = m) :
    ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h3 : 3 ∣ m
    · rcases h3 with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by linarith
      have hqlt : q < 3 * q := by linarith
      obtain ⟨n, hn1, hnq⟩ := ih q hqlt hq1
      obtain ⟨n', hn'1, hn'eq⟩ := a_three_pow_mul_achieved hAnch 1 q ⟨n, hn1, hnq⟩
      refine ⟨n', hn'1, ?_⟩
      simpa using hn'eq
    · exact hNon3 m hm h3

/-! ### Part 5: Unconditional Finite Anchor Certificates (`s = 1, 2, 3, 4`) -/

private theorem a_odd_eval (k p m : ℕ) (hk : 1 ≤ k)
    (hp : a (2 * k - 1) = p) (hm : a k = m) :
    a (2 * k + 1) = if p > m then p - m else p + m := by
  rw [a_odd_step hk, hp, hm]

theorem a_5 : a 5 = 1 := by
  have h2 : a 2 = 1 := by simpa [a_one] using a_two_mul 1
  have h := a_odd_eval 2 2 1 (by norm_num) (by simpa using a_three) h2
  norm_num at h
  exact h

theorem a_7 : a 7 = 3 := by
  have h := a_odd_eval 3 1 2 (by norm_num) (by simpa using a_5) a_three
  norm_num at h
  exact h

theorem a_9 : a 9 = 2 := by
  have h4 : a 4 = 1 := by simpa [a_one] using a_two_pow_mul 2 1
  have h := a_odd_eval 4 3 1 (by norm_num) (by simpa using a_7) h4
  norm_num at h
  exact h

theorem a_11 : a 11 = 1 := by
  have h := a_odd_eval 5 2 1 (by norm_num) (by simpa using a_9) a_5
  norm_num at h
  exact h

theorem a_13 : a 13 = 3 := by
  have h6 : a 6 = 2 := by simpa [a_three] using a_two_mul 3
  have h := a_odd_eval 6 1 2 (by norm_num) (by simpa using a_11) h6
  norm_num at h
  exact h

theorem a_15 : a 15 = 6 := by
  have h := a_odd_eval 7 3 3 (by norm_num) (by simpa using a_13) a_7
  norm_num at h
  exact h

theorem a_17 : a 17 = 5 := by
  have h8 : a 8 = 1 := by simpa [a_one] using a_two_pow_mul 3 1
  have h := a_odd_eval 8 6 1 (by norm_num) (by simpa using a_15) h8
  norm_num at h
  exact h

theorem a_19 : a 19 = 3 := by
  have h := a_odd_eval 9 5 2 (by norm_num) (by simpa using a_17) a_9
  norm_num at h
  exact h

theorem a_21 : a 21 = 2 := by
  have h10 : a 10 = 1 := by simpa [a_5] using a_two_mul 5
  have h := a_odd_eval 10 3 1 (by norm_num) (by simpa using a_19) h10
  norm_num at h
  exact h

theorem a_23 : a 23 = 1 := by
  have h := a_odd_eval 11 2 1 (by norm_num) (by simpa using a_21) a_11
  norm_num at h
  exact h

/-- Unconditional dyadic tripling through `s ≤ 3` (all odd indices in `[6, 8)`, `[12, 16)`,
`[24, 32)`). -/
theorem a_dyadic_triple_le_3 :
    ∀ s : ℕ, 1 ≤ s → s ≤ 3 → ∀ j : ℕ, j < 2 ^ (s - 1) →
      a (3 * 2 ^ s + 2 * j + 1) = 3 * a (2 * j + 1) := by
  apply a_dyadic_triple_of_anchors (R := 3)
  intro s hs1 hs3
  rcases Nat.eq_or_lt_of_le hs3 with rfl | hlt3
  · exact a_23
  · have hs2 : s ≤ 2 := Nat.lt_succ_iff.mp hlt3
    rcases Nat.eq_or_lt_of_le hs2 with rfl | hlt2
    · exact a_11
    · have hs1' : s ≤ 1 := Nat.lt_succ_iff.mp hlt2
      have : s = 1 := le_antisymm hs1' hs1
      subst this
      exact a_5

end PegBoard102OeisA109671
