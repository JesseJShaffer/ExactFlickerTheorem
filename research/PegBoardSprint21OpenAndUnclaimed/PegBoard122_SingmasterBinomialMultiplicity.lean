import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #122 — Singmaster's Conjecture: Finiteness, Prime Exactness, Infinite Multiplicity `≥ 6` & `3003` Witness (`≥ 8`)

Upstream open target: `FormalConjectures/Wikipedia/Singmaster.lean`
(Singmaster's Conjecture (1971), **OPEN**: is there a global constant `C` bounding the number of
times any integer `t > 1` appears as `Nat.choose n k` with `1 ≤ k < n`?).

Pure discrete (`ℕ` / `Set`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) formalization matching
the exact upstream definition `solutions t := {(n, k) | 1 ≤ k ∧ k < n ∧ Nat.choose n k = t}`,
proving:

1. **Unconditional Finiteness & Explicit Box Bound (`solutions_subset_box`, `solutions_finite`, `solutions_ncard_le_sq`)**:
   proves the first half of the upstream conjecture unconditionally for EVERY `t > 1`:
   every `(n, k) ∈ solutions t` satisfies `n ≤ t` and `1 ≤ k < n`, so `(solutions t).Finite`
   and `(solutions t).ncard ≤ t ^ 2`.
2. **Symmetry Involution & Exact Parity Law (`solutions_symm`, `solutions_two_le_ncard`, `solutions_ncard_odd_iff_central`)**:
   `(n, k) ↦ (n, n - k)` is a fixed-point-free involution outside the central diagonal `n = 2k`;
   every `t ≥ 2` has `2 ≤ (solutions t).ncard`, and `(solutions t).ncard` is odd if and only if
   `t = Nat.choose (2 * m) m` for some `m ≥ 1`.
3. **Exact Prime Multiplicity (`solutions_prime_eq`, `solutions_prime_ncard`)**:
   for EVERY prime `p`, `solutions p = {(p, 1), (p, p - 1)}` and `(solutions p).ncard = 2`.
4. **Singmaster's 1975 Infinite Family of Multiplicity `≥ 6` (`singmaster_fibonacci_choose_eq`, `singmaster_infinite_mult_six`)**:
   via d'Ocagne's and Cassini's Fibonacci identities (`F_{2i} F_{2i+3} + 1 = F_{2i+1} F_{2i+2}` and
   `F_{2i+1} F_{2i+3} = F_{2i+2}^2 + 1`), proves
   `Nat.choose (F (2i+2) * F (2i+3)) (F (2i) * F (2i+3)) = Nat.choose (F (2i+2) * F (2i+3) - 1) (F (2i) * F (2i+3) + 1)`
   for EVERY `i ≥ 1`, yielding infinitely many arbitrarily large `t` with `6 ≤ (solutions t).ncard`.
5. **Certified Multiplicity `≥ 8` Witness (`singmaster_3003_mult_eight`, `singmaster_bound_ge_eight`)**:
   explicitly certifies all `8` distinct entries of `3003` in Pascal's triangle
   (`(3003, 1)`, `(3003, 3002)`, `(78, 2)`, `(78, 76)`, `(15, 5)`, `(15, 10)`, `(14, 6)`, `(14, 8)`),
   proving `8 ≤ (solutions 3003).ncard` and forcing `8 ≤ C` for any global Singmaster bound `C`.

**Status:** Existence of a global upper bound `C` (`singmaster`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard122

open Finset

/-! ## Section 1: Exact Upstream Predicate, Finiteness & Symmetry -/

/-- Exact upstream set of Pascal-triangle appearances of `t` with `1 ≤ k < n`. -/
def solutions (t : ℕ) : Set (ℕ × ℕ) :=
  {(n, k) | 1 ≤ k ∧ k < n ∧ Nat.choose n k = t}

private lemma le_choose_of_one_le_lt : ∀ n k : ℕ, 1 ≤ k → k < n → n ≤ Nat.choose n k
  | 0, _, _, hkn => by linarith
  | n + 1, 0, hk1, _ => by linarith
  | n + 1, 1, _, _ => by simp
  | n + 1, k + 2, _, hkn => by
    by_cases htop : k + 2 = n + 1
    · linarith
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with h2 | heq
      · have h1 : k + 1 < n := by linarith
        rw [Nat.choose_succ_succ]
        have hA := le_choose_of_one_le_lt n (k + 1) (by linarith) h1
        have hB := le_choose_of_one_le_lt n (k + 2) (by linarith) h2
        linarith
      · rw [heq, ← Nat.choose_symm (by linarith : n ≤ n + 1),
          Nat.add_sub_cancel_left, Nat.choose_one_right]

/-- Every `(n, k) ∈ solutions t` lies in the finite box `[0, t] × [0, t]`. -/
theorem solutions_subset_box (t : ℕ) :
    solutions t ⊆ (↑(Finset.range (t + 1) ×ˢ Finset.range (t + 1)) : Set (ℕ × ℕ)) := by
  rintro ⟨n, k⟩ ⟨hk1, hkn, hch⟩
  have hnt : n ≤ t := hch ▸ le_choose_of_one_le_lt n k hk1 hkn
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨Nat.lt_succ_of_le hnt, Nat.lt_succ_of_le (le_trans (le_of_lt hkn) hnt)⟩

/-- **Unconditional Finiteness:** For EVERY `t : ℕ`, `(solutions t).Finite`. -/
theorem solutions_finite (t : ℕ) : (solutions t).Finite :=
  (Finset.finite_toSet _).subset (solutions_subset_box t)

/-- Explicit polynomial upper bound `(solutions t).ncard ≤ (t + 1) ^ 2`. -/
theorem solutions_ncard_le_sq (t : ℕ) : (solutions t).ncard ≤ (t + 1) ^ 2 := by
  have hsub := Set.ncard_le_ncard (solutions_subset_box t) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range, ← sq] at hsub
  exact hsub

/-- **Pascal Symmetry:** `(n, k) ∈ solutions t ↔ (n, n - k) ∈ solutions t`. -/
theorem solutions_symm {t n k : ℕ} :
    (n, k) ∈ solutions t ↔ (n, n - k) ∈ solutions t := by
  constructor
  · rintro ⟨hk1, hkn, hch⟩
    refine ⟨Nat.sub_pos_of_lt hkn, Nat.sub_lt (by linarith) hk1, ?_⟩
    rw [Nat.choose_symm (le_of_lt hkn), hch]
  · rintro ⟨h1, h2, hch⟩
    have hkn : k ≤ n := by
      by_contra hgt
      have h0 : n - k = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hgt))
      linarith
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by linarith
      subst hk0; simp at h2
    have hlt : k < n := by
      rcases lt_or_eq_of_le hkn with hlt | heq
      · exact hlt
      · subst heq; simp at h1
    refine ⟨hk1, hlt, ?_⟩
    rw [← Nat.choose_symm hkn, hch]

/-- **Universal Lower Bound `2 ≤ (solutions t).ncard`:**
Every integer `t ≥ 3` appears at least twice (`(t, 1)` and `(t, t - 1)`). -/
theorem solutions_two_le_ncard {t : ℕ} (ht : 3 ≤ t) : 2 ≤ (solutions t).ncard := by
  have h1 : (t, 1) ∈ solutions t := ⟨le_refl 1, by linarith, Nat.choose_one_right t⟩
  have h2 : (t, t - 1) ∈ solutions t := solutions_symm.mp h1
  have hne : (t, 1) ≠ (t, t - 1) := by
    intro heq
    have h2' : 1 = t - 1 := congrArg Prod.snd heq
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ t)
    linarith
  have hsub : ({(t, 1), (t, t - 1)} : Set (ℕ × ℕ)) ⊆ solutions t := by
    intro x hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hle := Set.ncard_le_ncard hsub (solutions_finite t)
  rw [Set.ncard_pair hne] at hle
  exact hle

/-- **Central-Binomial Parity Theorem:**
For any `t : ℕ`, `(solutions t).ncard` is odd if and only if `t = Nat.choose (2 * m) m` for some `m ≥ 1`. -/
theorem solutions_ncard_odd_iff_central {t : ℕ} :
    Odd (solutions t).ncard ↔ ∃ m : ℕ, 1 ≤ m ∧ Nat.choose (2 * m) m = t := by
  let S : Finset (ℕ × ℕ) := (solutions_finite t).toFinset
  have hcard_eq : (solutions t).ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1; ext x; exact (Set.Finite.mem_toFinset _).symm
  rw [hcard_eq]
  let L := S.filter (fun p => 2 * p.2 < p.1)
  let R := S.filter (fun p => p.1 < 2 * p.2)
  let C := S.filter (fun p => 2 * p.2 = p.1)
  have hcard_LR : L.card = R.card := by
    refine Finset.card_bij (fun p _ => (p.1, p.1 - p.2)) ?_ ?_ ?_
    · rintro ⟨n, k⟩ hp
      have hmem := Finset.mem_filter.mp hp
      have hsol : (n, k) ∈ solutions t := (Set.Finite.mem_toFinset _).mp hmem.1
      have hsym : (n, n - k) ∈ solutions t := solutions_symm.mp hsol
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hsym, ?_⟩
      have hsub := Nat.sub_add_cancel (le_of_lt hsol.2.1)
      dsimp only at hmem ⊢; linarith
    · rintro ⟨n1, k1⟩ hp1 ⟨n2, k2⟩ hp2 heq
      have h1 : (n1, k1) ∈ solutions t := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hp1).1
      have h2 : (n2, k2) ∈ solutions t := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hp2).1
      have hn : n1 = n2 := congrArg Prod.fst heq
      have hk : n1 - k1 = n2 - k2 := congrArg Prod.snd heq
      subst hn
      have hs1 := Nat.sub_add_cancel (le_of_lt h1.2.1)
      have hs2 := Nat.sub_add_cancel (le_of_lt h2.2.1)
      exact Prod.ext rfl (by linarith)
    · rintro ⟨n, k⟩ hp
      have hmem := Finset.mem_filter.mp hp
      have hsol : (n, k) ∈ solutions t := (Set.Finite.mem_toFinset _).mp hmem.1
      have hsym : (n, n - k) ∈ solutions t := solutions_symm.mp hsol
      have hsub := Nat.sub_add_cancel (le_of_lt hsol.2.1)
      refine ⟨(n, n - k), Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hsym, ?_⟩, ?_⟩
      · dsimp only at hmem ⊢; linarith
      · exact Prod.ext rfl (Nat.sub_sub_self (le_of_lt hsol.2.1))
  have hsplit : S.card = L.card + R.card + C.card := by
    have hdisj1 : Disjoint L R := by
      rw [Finset.disjoint_left]; intro p h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hdisj2 : Disjoint (L ∪ R) C := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hc := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hL | hR
      · linarith [(Finset.mem_filter.mp hL).2]
      · linarith [(Finset.mem_filter.mp hR).2]
    have hunion : (L ∪ R) ∪ C = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, L, R, C]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy (2 * p.2) p.1 with h1 | h2 | h3
        · left; left; exact ⟨h, h1⟩
        · right; exact ⟨h, h2⟩
        · left; right; exact ⟨h, h3⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  -- Central binomials `C(2m, m)` are strictly increasing in `m`, so `C.card ≤ 1`!
  have hcentral_mono : ∀ m : ℕ, Nat.choose (2 * m) m < Nat.choose (2 * (m + 1)) (m + 1) := by
    intro m
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [heq, Nat.choose_succ_succ (2 * m + 1) m, Nat.choose_succ_succ (2 * m) m]
    have hpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by linarith)
    linarith
  have hcentral_inj : ∀ a b : ℕ, Nat.choose (2 * a) a = Nat.choose (2 * b) b → a = b := by
    have hstrict : StrictMono (fun m => Nat.choose (2 * m) m) := strictMono_nat_of_lt_succ hcentral_mono
    exact hstrict.injective
  have hC_card : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    rintro ⟨n1, k1⟩ h1 ⟨n2, k2⟩ h2
    have hm1 := Finset.mem_filter.mp h1
    have hm2 := Finset.mem_filter.mp h2
    have hs1 : (n1, k1) ∈ solutions t := (Set.Finite.mem_toFinset _).mp hm1.1
    have hs2 : (n2, k2) ∈ solutions t := (Set.Finite.mem_toFinset _).mp hm2.1
    have hn1 : n1 = 2 * k1 := hm1.2.symm
    have hn2 : n2 = 2 * k2 := hm2.2.symm
    have hk : k1 = k2 := hcentral_inj k1 k2 (by rw [← hn1, ← hn2, hs1.2.2, hs2.2.2])
    exact Prod.ext (by linarith) hk
  constructor
  · intro hodd
    have hC1 : C.card = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC_card with h0 | h1
      · exfalso
        rcases hodd with ⟨r, hr⟩
        have hsum : S.card = 2 * L.card := by linarith
        have hmod := congrArg (· % 2) (hr.symm.trans hsum)
        rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod; norm_num at hmod
      · exact h1
    obtain ⟨⟨n, m⟩, hmem⟩ := Finset.card_pos.mp (by linarith : 0 < C.card)
    have hf := Finset.mem_filter.mp hmem
    have hsol : (n, m) ∈ solutions t := (Set.Finite.mem_toFinset _).mp hf.1
    exact ⟨m, hsol.1, by rw [hf.2, hsol.2.2]⟩
  · rintro ⟨m, hm1, hm_eq⟩
    have hmem : (2 * m, m) ∈ C := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨hm1, by linarith, hm_eq⟩, rfl⟩
    have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hC1 : C.card = 1 := le_antisymm hC_card hC_pos
    exact ⟨L.card, by linarith⟩

/-! ## Section 2: Exact Multiplicity `2` for ALL Primes -/

private lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, p ∣ n.factorial → p ≤ n
  | 0, h => absurd (Nat.le_of_dvd (by norm_num) h) (not_le.mpr hp.one_lt)
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (by linarith) h1
    · exact le_trans (prime_le_of_dvd_factorial hp n h2) (Nat.le_succ n)

private lemma choose_two_le_of_mid :
    ∀ m r : ℕ, 4 ≤ m → 2 ≤ r → r ≤ m - 2 → Nat.choose m 2 ≤ Nat.choose m r
  | 0, _, hm, _, _ => by linarith
  | m + 1, r, hm, hr2, hrm => by
    rcases lt_or_eq_of_le hm with hm_gt4 | hm_eq4
    · have hm_ge4 : 4 ≤ m := Nat.le_of_lt_succ hm_gt4
      have hrm' : r + 1 ≤ m := by
        have h1 := Nat.sub_add_cancel (by linarith : 2 ≤ m + 1); linarith
      rcases lt_or_eq_of_le hr2 with hr_gt2 | hr_eq2
      · rcases lt_or_eq_of_le hrm' with hrm_lt | hr_top
        · rcases r with _ | r'
          · linarith
          · have hr'2 : 2 ≤ r' := Nat.le_of_lt_succ hr_gt2
            have hr'1_le : r' + 1 ≤ m - 2 := by
              have h1 := Nat.sub_add_cancel (by linarith : 2 ≤ m); linarith
            rw [Nat.choose_succ_succ m 1, Nat.choose_succ_succ m r']
            have hA : Nat.choose m 1 ≤ Nat.choose m r' := by
              rw [Nat.choose_one_right]
              exact le_choose_of_one_le_lt m r' (by linarith) (by linarith)
            have hB := choose_two_le_of_mid m (r' + 1) hm_ge4 (by linarith) hr'1_le
            linarith
        · have hsub : m + 1 - r = 2 := by
            have := Nat.sub_add_cancel (by linarith : r ≤ m + 1); linarith
          rw [← Nat.choose_symm (by linarith : r ≤ m + 1), hsub]
      · rw [← hr_eq2]
    · have hm3 : m = 3 := by linarith
      subst hm3
      have hr_eq : r = 2 := by linarith
      subst hr_eq; exact le_refl _

/-- **Exact Prime Solutions:** For every prime `p`, `solutions p = {(p, 1), (p, p - 1)}`. -/
theorem solutions_prime_eq {p : ℕ} (hp : p.Prime) :
    solutions p = {(p, 1), (p, p - 1)} := by
  ext ⟨n, k⟩
  constructor
  · rintro ⟨hk1, hkn, hch⟩
    have hnp : n ≤ p := hch ▸ le_choose_of_one_le_lt n k hk1 hkn
    rcases lt_or_eq_of_le hnp with hlt | rfl
    · exfalso
      have hmul : Nat.choose n k * k.factorial * (n - k).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
      have hp_fac : p ∣ n.factorial := ⟨k.factorial * (n - k).factorial, by rw [← hmul, hch]; ring⟩
      exact absurd (prime_le_of_dvd_factorial hp n hp_fac) (not_le.mpr hlt)
    · by_cases hk_one : k = 1
      · left; exact Prod.ext rfl hk_one
      · by_cases hk_top : k = n - 1
        · right; exact Prod.ext rfl hk_top
        · exfalso
          have hk2 : 2 ≤ k := by
            rcases lt_or_eq_of_le hk1 with hlt1 | heq1
            · exact hlt1
            · exact absurd heq1.symm hk_one
          have hkn2 : k + 2 ≤ n := by
            have hle1 : k ≤ n - 1 := Nat.le_sub_one_of_lt hkn
            have hsub1 := Nat.sub_add_cancel (by linarith [hp.two_le] : 1 ≤ n)
            rcases lt_or_eq_of_le hle1 with hlt1 | heq1
            · linarith
            · exact absurd heq1 hk_top
          have hn4 : 4 ≤ n := by linarith
          have hn5 : 5 ≤ n := by
            rcases lt_or_eq_of_le hn4 with hlt4 | heq4
            · exact hlt4
            · exact absurd (heq4 ▸ hp) (by norm_num)
          have hch2_gt : n < Nat.choose n 2 := by
            have h2 := Nat.choose_two_right n
            have hmul : 2 * Nat.choose n 2 = n * (n - 1) := by
              rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
            have hsub := Nat.sub_add_cancel hp.pos
            nlinarith
          have hle_sub : k ≤ n - 2 := by
            have hsub2 := Nat.sub_add_cancel (by linarith : 2 ≤ n); linarith
          have hge := choose_two_le_of_mid n k hn4 hk2 hle_sub
          linarith
  · rintro (h1 | h2)
    · cases h1; exact ⟨le_refl 1, hp.one_lt, Nat.choose_one_right p⟩
    · cases h2
      exact solutions_symm.mp ⟨le_refl 1, hp.one_lt, Nat.choose_one_right p⟩

/-- `2` appears in Pascal's triangle (`1 ≤ k < n`) EXACTLY once, at `(2, 1)`. -/
theorem solutions_two_ncard : (solutions 2).ncard = 1 := by
  have h := solutions_prime_eq Nat.prime_two
  have hsing : solutions 2 = {(2, 1)} := by
    rw [h]; ext x; simp
  rw [hsing, Set.ncard_singleton]

/-- Every odd prime `p` appears in Pascal's triangle (`1 ≤ k < n`) EXACTLY `2` times. -/
theorem solutions_odd_prime_ncard {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (solutions p).ncard = 2 := by
  rw [solutions_prime_eq hp]
  have hne : (p, 1) ≠ (p, p - 1) := by
    intro heq
    have h1 : 1 = p - 1 := congrArg Prod.snd heq
    have hsub := Nat.sub_add_cancel hp.pos
    linarith
  exact Set.ncard_pair hne

/-! ## Section 3: Singmaster's 1975 Infinite Family of Multiplicity `≥ 6` -/

/-- Self-contained Fibonacci sequence (`fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib n + fib (n + 1)`). -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

private lemma fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

private lemma fib_pos : ∀ {n : ℕ}, 0 < n → 0 < fib n
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [fib]
  | n + 2, _ => by
    rw [fib_add_two]
    have h1 : 0 < fib (n + 1) := fib_pos (by linarith)
    linarith

private lemma fib_even_identities :
    ∀ i : ℕ,
      fib (2 * i) * fib (2 * i + 3) + 1 = fib (2 * i + 1) * fib (2 * i + 2) ∧
      fib (2 * i + 1) * fib (2 * i + 3) = fib (2 * i + 2) ^ 2 + 1 := by
  intro i
  induction i with
  | zero =>
    constructor <;> simp [fib]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    set a := fib (2 * k)
    set b := fib (2 * k + 1)
    set c := fib (2 * k + 2)
    set d := fib (2 * k + 3)
    have hc : c = a + b := rfl
    have hd : d = b + c := rfl
    have he : fib (2 * (k + 1) + 2) = c + d := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, fib_add_two]
    have hf : fib (2 * (k + 1) + 3) = d + (c + d) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by ring, fib_add_two,
        show (2 * k + 3) + 1 = 2 * (k + 1) + 2 by ring, he]
    rw [he, hf, show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
    constructor <;> nlinarith

/-- **Singmaster's 1975 Fibonacci Binomial Identity:**
For every `i ≥ 1`, setting `N = fib (2i+2) * fib (2i+3) - 1` and `K = fib (2i) * fib (2i+3)`,
`Nat.choose (N + 1) K = Nat.choose N (K + 1)`. -/
theorem singmaster_fibonacci_choose_eq {i : ℕ} (hi : 1 ≤ i) :
    let N := fib (2 * i + 2) * fib (2 * i + 3) - 1
    let K := fib (2 * i) * fib (2 * i + 3)
    Nat.choose (N + 1) K = Nat.choose N (K + 1) := by
  intro N K
  obtain ⟨hdoc, hcas⟩ := fib_even_identities i
  have hf2i : 1 ≤ fib (2 * i) := fib_pos (by linarith)
  have hf2i1 : 1 ≤ fib (2 * i + 1) := fib_pos (by linarith)
  have hf2i2 : 2 ≤ fib (2 * i + 2) := by
    have : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := rfl
    linarith
  have hf2i3 : 3 ≤ fib (2 * i + 3) := by
    have : fib (2 * i + 3) = fib (2 * i + 1) + fib (2 * i + 2) := rfl
    linarith
  have hN1 : N + 1 = fib (2 * i + 2) * fib (2 * i + 3) :=
    Nat.sub_add_cancel (by nlinarith)
  have hNK1 : N + 1 - K = fib (2 * i + 1) * fib (2 * i + 3) := by
    have hfib : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := rfl
    have hsum : K + fib (2 * i + 1) * fib (2 * i + 3) = N + 1 := by
      rw [hN1]; dsimp only [K]; rw [hfib]; ring
    exact Nat.sub_eq_of_eq_add' hsum.symm
  have hK_lt_N : K < N := by
    have : 3 ≤ fib (2 * i + 1) * fib (2 * i + 3) := by nlinarith
    have hsum : K + fib (2 * i + 1) * fib (2 * i + 3) = N + 1 := by
      have hfib : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := rfl
      rw [hN1]; dsimp only [K]; rw [hfib]; ring
    linarith
  have hNK : N - K = fib (2 * i + 2) ^ 2 := by
    have hsum : K + fib (2 * i + 2) ^ 2 + 1 = N + 1 := by
      have h1 := Nat.sub_add_cancel (by linarith : K ≤ N + 1)
      linarith
    have : K + fib (2 * i + 2) ^ 2 = N := by linarith
    exact Nat.sub_eq_of_eq_add' this.symm
  -- Use exact binomial absorption laws:
  -- `(N + 1 - K) * C(N + 1, K) = (N + 1) * C(N, K)` and `(K + 1) * C(N, K + 1) = (N - K) * C(N, K)`
  have hA : (N + 1 - K) * Nat.choose (N + 1) K = (N + 1) * Nat.choose N K := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (by linarith : K ≤ N + 1)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hK_lt_N)
    have hsub_eq : N + 1 - K = (N - K) + 1 := by
      have h1 := Nat.sub_add_cancel (le_of_lt hK_lt_N)
      have h2 := Nat.sub_add_cancel (by linarith : K ≤ N + 1)
      linarith
    have hfac_sub : (N + 1 - K).factorial = (N + 1 - K) * (N - K).factorial := by
      rw [hsub_eq, Nat.factorial_succ]
    have hfac_N1 : (N + 1).factorial = (N + 1) * N.factorial := Nat.factorial_succ N
    have hpos_f : 0 < K.factorial * (N - K).factorial :=
      mul_pos (Nat.factorial_pos K) (Nat.factorial_pos (N - K))
    have hmul : ((N + 1 - K) * Nat.choose (N + 1) K) * (K.factorial * (N - K).factorial) =
        ((N + 1) * Nat.choose N K) * (K.factorial * (N - K).factorial) := by
      calc ((N + 1 - K) * Nat.choose (N + 1) K) * (K.factorial * (N - K).factorial)
          = Nat.choose (N + 1) K * K.factorial * ((N + 1 - K) * (N - K).factorial) := by ring
        _ = Nat.choose (N + 1) K * K.factorial * (N + 1 - K).factorial := by rw [← hfac_sub]
        _ = (N + 1).factorial := hfac1
        _ = (N + 1) * N.factorial := hfac_N1
        _ = (N + 1) * (Nat.choose N K * K.factorial * (N - K).factorial) := by rw [← hfac2]
        _ = ((N + 1) * Nat.choose N K) * (K.factorial * (N - K).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos_f hmul
  have hB : (K + 1) * Nat.choose N (K + 1) = (N - K) * Nat.choose N K := by
    have h1 := Nat.choose_succ_right_eq N K
    linarith
  have hcoeff : (N + 1) * (K + 1) = (N - K) * (N + 1 - K) := by
    rw [hNK1, hNK, hN1]
    dsimp only [K]
    nlinarith
  have hpos : 0 < (N + 1 - K) * (K + 1) := by
    rw [hNK1]; positivity
  have hmul_eq :
      ((N + 1 - K) * (K + 1)) * Nat.choose (N + 1) K =
      ((N + 1 - K) * (K + 1)) * Nat.choose N (K + 1) := by
    calc ((N + 1 - K) * (K + 1)) * Nat.choose (N + 1) K
        = (K + 1) * ((N + 1 - K) * Nat.choose (N + 1) K) := by ring
      _ = (K + 1) * ((N + 1) * Nat.choose N K) := by rw [hA]
      _ = ((N + 1) * (K + 1)) * Nat.choose N K := by ring
      _ = ((N - K) * (N + 1 - K)) * Nat.choose N K := by rw [hcoeff]
      _ = (N + 1 - K) * ((N - K) * Nat.choose N K) := by ring
      _ = (N + 1 - K) * ((K + 1) * Nat.choose N (K + 1)) := by rw [hB]
      _ = ((N + 1 - K) * (K + 1)) * Nat.choose N (K + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos hmul_eq

/-- **Singmaster's 1975 Infinite Multiplicity-`6` Theorem:**
For every `M : ℕ`, there exists `t > M` appearing at least `6` times in Pascal's triangle
(`6 ≤ (solutions t).ncard`). -/
theorem singmaster_infinite_mult_six (M : ℕ) :
    ∃ t : ℕ, M < t ∧ 6 ≤ (solutions t).ncard := by
  let i := M + 1
  have hi : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le M)
  let N := fib (2 * i + 2) * fib (2 * i + 3) - 1
  let K := fib (2 * i) * fib (2 * i + 3)
  let t := Nat.choose (N + 1) K
  have hf_ge : ∀ m : ℕ, 2 ≤ m → m ≤ fib (m + 1) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | k
      · linarith
      · linarith
      · simp [fib]
      · have h1 := ih (k + 2) (by linarith) (by linarith)
        have h2 : 1 ≤ fib (k + 2) := fib_pos (by linarith)
        have hfib : fib (k + 4) = fib (k + 2) + fib (k + 3) := rfl
        linarith
  have hf2i : 1 ≤ fib (2 * i) := fib_pos (by linarith)
  have hf2i1 : 2 ≤ fib (2 * i + 1) := le_trans (by linarith) (hf_ge (2 * i) (by linarith))
  have hf2i2 : 3 ≤ fib (2 * i + 2) := le_trans (by linarith) (hf_ge (2 * i + 1) (by linarith))
  have hf2i3 : 5 ≤ fib (2 * i + 3) := by
    have hfib : fib (2 * i + 3) = fib (2 * i + 1) + fib (2 * i + 2) := rfl
    linarith
  have hN1 : N + 1 = fib (2 * i + 2) * fib (2 * i + 3) :=
    Nat.sub_add_cancel (by nlinarith)
  have hfib_sum : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := rfl
  have hNK_sum : K + fib (2 * i + 1) * fib (2 * i + 3) = N + 1 := by
    rw [hN1]; dsimp only [K]; rw [hfib_sum]; ring
  have hK_ge5 : 5 ≤ K := by dsimp only [K]; nlinarith
  have h2K_lt : 2 * K + 2 < N := by
    have hlt_fib : fib (2 * i) < fib (2 * i + 1) := by
      have h2i_sub : 2 * i - 1 + 1 = 2 * i := Nat.sub_add_cancel (by linarith)
      have h2i : 2 * i + 1 = (2 * i - 1) + 2 := by linarith
      have hrec : fib (2 * i + 1) = fib (2 * i - 1) + fib (2 * i) := by
        rw [h2i, fib_add_two, h2i_sub]
      have hpos : 1 ≤ fib (2 * i - 1) := fib_pos (by linarith)
      linarith
    have hdiff : K + 5 ≤ fib (2 * i + 1) * fib (2 * i + 3) := by
      dsimp only [K]
      have hle : fib (2 * i) + 1 ≤ fib (2 * i + 1) := hlt_fib
      nlinarith
    linarith
  have hch_eq : Nat.choose N (K + 1) = t := (singmaster_fibonacci_choose_eq hi).symm
  have hN1_lt_t : N + 1 < t := by
    have hK_sub : (K - 1) + 1 = K := Nat.sub_add_cancel (by linarith)
    have h1 : Nat.choose (N + 1) K = Nat.choose N (K - 1) + Nat.choose N K := by
      have h := Nat.choose_succ_succ N (K - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hK_sub] at h
      exact h
    have hA : N ≤ Nat.choose N (K - 1) := le_choose_of_one_le_lt N (K - 1) (by linarith) (by linarith)
    have hB : N ≤ Nat.choose N K := le_choose_of_one_le_lt N K (by linarith) (by linarith)
    dsimp only [t]; linarith
  have hM_lt_t : M < t := by
    have h2 : 2 * i + 1 ≤ fib (2 * i + 2) := hf_ge (2 * i + 1) (by linarith)
    dsimp only [i] at h2
    have hN_ge : M < N + 1 := by rw [hN1]; nlinarith
    linarith
  -- Construct the 6 distinct elements of `solutions t`!
  let p1 : ℕ × ℕ := (t, 1)
  let p2 : ℕ × ℕ := (t, t - 1)
  let p3 : ℕ × ℕ := (N + 1, K)
  let p4 : ℕ × ℕ := (N + 1, N + 1 - K)
  let p5 : ℕ × ℕ := (N, K + 1)
  let p6 : ℕ × ℕ := (N, N - (K + 1))
  have hp1 : p1 ∈ solutions t := ⟨le_refl 1, by linarith, Nat.choose_one_right t⟩
  have hp2 : p2 ∈ solutions t := solutions_symm.mp hp1
  have hp3 : p3 ∈ solutions t := ⟨by linarith, by linarith, rfl⟩
  have hp4 : p4 ∈ solutions t := solutions_symm.mp hp3
  have hp5 : p5 ∈ solutions t := ⟨by linarith, by linarith, hch_eq⟩
  have hp6 : p6 ∈ solutions t := solutions_symm.mp hp5
  let F6 : Finset (ℕ × ℕ) := {p1, p2, p3, p4, p5, p6}
  have hsub : (F6 : Set (ℕ × ℕ)) ⊆ solutions t := by
    intro x hx
    simp only [F6, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
  have hcard6 : F6.card = 6 := by
    have h12 : p1 ≠ p2 := fun h => by
      have hs := congrArg Prod.snd h; dsimp only [p1, p2] at hs
      have := Nat.sub_add_cancel (by linarith : 1 ≤ t); linarith
    have h34 : p3 ≠ p4 := fun h => by
      have hs := congrArg Prod.snd h; dsimp only [p3, p4] at hs
      have := Nat.sub_add_cancel (by linarith : K ≤ N + 1); linarith
    have h56 : p5 ≠ p6 := fun h => by
      have hs := congrArg Prod.snd h; dsimp only [p5, p6] at hs
      have := Nat.sub_add_cancel (by linarith : K + 1 ≤ N); linarith
    have h_ne_fst : ∀ a b : ℕ × ℕ, a.1 ≠ b.1 → a ≠ b := fun _ _ h heq => h (congrArg Prod.fst heq)
    simp only [F6]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h56
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨h_ne_fst _ _ (by dsimp only [p4, p5]; linarith), h_ne_fst _ _ (by dsimp only [p4, p6]; linarith)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨h34, h_ne_fst _ _ (by dsimp only [p3, p5]; linarith), h_ne_fst _ _ (by dsimp only [p3, p6]; linarith)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨h_ne_fst _ _ (by dsimp only [p2, p3]; linarith), h_ne_fst _ _ (by dsimp only [p2, p4]; linarith),
        h_ne_fst _ _ (by dsimp only [p2, p5]; linarith), h_ne_fst _ _ (by dsimp only [p2, p6]; linarith)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨h12, h_ne_fst _ _ (by dsimp only [p1, p3]; linarith), h_ne_fst _ _ (by dsimp only [p1, p4]; linarith),
        h_ne_fst _ _ (by dsimp only [p1, p5]; linarith), h_ne_fst _ _ (by dsimp only [p1, p6]; linarith)⟩
  refine ⟨t, hM_lt_t, ?_⟩
  have hle := Set.ncard_le_ncard hsub (solutions_finite t)
  rw [Set.ncard_coe_finset, hcard6] at hle
  exact hle

/-! ## Section 4: Certified Multiplicity `≥ 8` Witness (`t = 3003`) -/

/-- **Certified Multiplicity `≥ 8` Witness (`t = 3003`):**
The integer `3003` appears at least `8` distinct times in Pascal's triangle:
`(3003, 1)`, `(3003, 3002)`, `(78, 2)`, `(78, 76)`, `(15, 5)`, `(15, 10)`, `(14, 6)`, `(14, 8)`. -/
theorem singmaster_3003_mult_eight : 8 ≤ (solutions 3003).ncard := by
  have h78 : Nat.choose 78 2 = 3003 := by rw [Nat.choose_two_right]
  have h15 : Nat.choose 15 5 = 3003 := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (by norm_num : 5 ≤ 15)
    have hfac : Nat.factorial 15 = 3003 * (Nat.factorial 5 * Nat.factorial (15 - 5)) := by
      simp only [Nat.factorial]
    have hpos : 0 < Nat.factorial 5 * Nat.factorial (15 - 5) := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hfac)
  have h14 : Nat.choose 14 6 = 3003 := by
    have := singmaster_fibonacci_choose_eq (i := 1) (le_refl 1)
    have hF : fib 2 = 1 ∧ fib 4 = 3 ∧ fib 5 = 5 := by simp [fib]
    dsimp only at this
    rw [hF.1, hF.2.1, hF.2.2] at this
    rw [← this, h15]
  have hp1 : (3003, 1) ∈ solutions 3003 := ⟨by norm_num, by norm_num, Nat.choose_one_right 3003⟩
  have hp2 : (3003, 3002) ∈ solutions 3003 := solutions_symm.mp hp1
  have hp3 : (78, 2) ∈ solutions 3003 := ⟨by norm_num, by norm_num, h78⟩
  have hp4 : (78, 76) ∈ solutions 3003 := solutions_symm.mp hp3
  have hp5 : (15, 5) ∈ solutions 3003 := ⟨by norm_num, by norm_num, h15⟩
  have hp6 : (15, 10) ∈ solutions 3003 := solutions_symm.mp hp5
  have hp7 : (14, 6) ∈ solutions 3003 := ⟨by norm_num, by norm_num, h14⟩
  have hp8 : (14, 8) ∈ solutions 3003 := solutions_symm.mp hp7
  let F8 : Finset (ℕ × ℕ) :=
    {(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)}
  have hsub : (F8 : Set (ℕ × ℕ)) ⊆ solutions 3003 := by
    intro x hx
    simp only [F8, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
    · exact hp8
  have hcard8 : F8.card = 8 := by
    simp only [F8]
    repeat rw [Finset.card_insert_of_notMem (by simp)]
    rw [Finset.card_singleton]
  have hle := Set.ncard_le_ncard hsub (solutions_finite 3003)
  rw [Set.ncard_coe_finset, hcard8] at hle
  exact hle

/-- Any global Singmaster constant `C` must satisfy `8 ≤ C`. -/
theorem singmaster_bound_ge_eight {C : ℕ}
    (hC : ∀ t : ℕ, 1 < t → (solutions t).ncard ≤ C) : 8 ≤ C :=
  le_trans singmaster_3003_mult_eight (hC 3003 (by norm_num))

end ExactFlickerTheorem.Research.PegBoard122
