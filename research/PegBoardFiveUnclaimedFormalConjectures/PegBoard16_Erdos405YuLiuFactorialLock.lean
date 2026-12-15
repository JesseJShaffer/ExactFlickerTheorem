import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Peg Board Point #16 — Erdős Problem 405 (`(p - 1)! + a ^ (p - 1) = p ^ k`) Elementary Locks & Exact Reduction

Clean-room Lean 4.36 formalization targeting upstream:
- `FormalConjectures/ErdosProblems/405.lean`
  (`Erdos405.erdos_405`, `Erdos405.erdos_405.variants.yu_liu`)

**Honest Closure Boundary:**
Both published complete proofs of `erdos_405.variants.yu_liu` — Kunrui Yu & Dehua Liu
(*Rocky Mountain J. Math.* 26, 1996, 1235–1244) and Maohua Le (*Publ. Math. Debrecen* 48, 1996,
145–149) — rely on Baker / Yu lower bounds for linear forms in `2`-adic logarithms to bound `p`
for `p ≥ 7, a > p`. That transcendence-theory engine is not present in Mathlib `v4.36.0` (and
uses real/analytic logarithms outside the `LAW-4` pure discrete spine).

Here we prove **unconditionally** (pure `ℕ / ℤ / ZMod`, `0` extra hypotheses):
1. Complete `p = 3` classification (`2 + a^2 = 3^k ↔ (a, k) = (1, 1) ∨ (a, k) = (5, 3)`) via an
   elementary `ℤ[√-2]` descent and `2`-adic squaring lift `(1 + 2^(e+3) A) + (2^(e+2) B) √-2`.
2. Complete `p = 5` classification (`24 + a^4 = 5^k ↔ (a, k) = (1, 2)`).
3. Liouville's 1856 theorem (`a = 1`, all odd primes `p`: `(p - 1)! + 1 = p^k` iff `(3, 1)` or `(5, 2)`).
4. All elementary structural locks for `p ≥ 7`: `∀ q ≤ p, q.Prime → ¬ q ∣ a`, `p < a`, `p ≤ k`,
   and `p % 8 ≠ 1 → Even k`.
5. Exact conditional reduction `erdos_405_yu_liu_of_no_large_prime_solution` (and finiteness
   corollary `erdos_405_of_no_large_prime_solution`) from the single remaining Baker/Yu seam
   `7 ≤ p ∧ p < a ∧ p ≤ k`.
-/

namespace Erdos405

/-! ### Part 1: Elementary `ℤ[√-2]` Arithmetic and `2`-adic Lift for `2 + a^2 = 3^k` -/

private def zmul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def zpow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => zmul (zpow x n) x

private theorem zmul_assoc (x y z : ℤ × ℤ) : zmul (zmul x y) z = zmul x (zmul y z) := by
  apply Prod.ext <;> simp only [zmul] <;> ring

private theorem zmul_one_left (x : ℤ × ℤ) : zmul (1, 0) x = x := by
  apply Prod.ext <;> simp only [zmul] <;> ring

private theorem zpow_add (x : ℤ × ℤ) (m : ℕ) : ∀ n : ℕ, zpow x (m + n) = zmul (zpow x m) (zpow x n)
  | 0 => by
    simp only [Nat.add_zero, zpow]
    apply Prod.ext <;> simp only [zmul] <;> ring
  | n + 1 => by
    rw [← Nat.add_assoc, zpow, zpow_add x m n, zpow, zmul_assoc]

private theorem zpow_mul (x : ℤ × ℤ) (m : ℕ) : ∀ n : ℕ, zpow x (m * n) = zpow (zpow x m) n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, zpow_add, zpow_mul x m n, zpow]

private def alpha : ℤ × ℤ := (1, 1)

private theorem alpha_fst : alpha.1 = 1 := rfl
private theorem alpha_snd : alpha.2 = 1 := rfl

private theorem alpha_sub_dvd_three : ∀ k : ℕ, 1 ≤ k → (3 : ℤ) ∣ (zpow alpha k).1 - (zpow alpha k).2
  | 0, hk => absurd hk (by norm_num)
  | 1, _ => by
    change (3 : ℤ) ∣ (1 : ℤ) - 1
    simp
  | k + 2, _ => by
    change (3 : ℤ) ∣ ((zpow alpha (k + 1)).1 * 1 - 2 * (zpow alpha (k + 1)).2 * 1) -
      ((zpow alpha (k + 1)).1 * 1 + (zpow alpha (k + 1)).2 * 1)
    refine ⟨-(zpow alpha (k + 1)).2, ?_⟩
    ring

private theorem norm_eq_three_pow_classification :
    ∀ k : ℕ, ∀ x y : ℤ,
      x ^ 2 + 2 * y ^ 2 = 3 ^ k →
      ¬ ((3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y) →
      (x = (zpow alpha k).1 ∧ y = (zpow alpha k).2) ∨
      (x = (zpow alpha k).1 ∧ y = -(zpow alpha k).2) ∨
      (x = -(zpow alpha k).1 ∧ y = (zpow alpha k).2) ∨
      (x = -(zpow alpha k).1 ∧ y = -(zpow alpha k).2) := by
  intro k
  induction k with
  | zero =>
    intro x y hnorm _
    have hy0 : y = 0 := by nlinarith
    subst hy0
    have hx_sq : x ^ 2 = 1 := by linarith
    have hx_cases : x = 1 ∨ x = -1 := by
      have hfac : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx_cases with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | succ k ih =>
    intro x y hnorm hprim
    have hstep_pos : ∀ x0 y0 : ℤ,
        x0 ^ 2 + 2 * y0 ^ 2 = 3 ^ (k + 1) →
        ¬ ((3 : ℤ) ∣ x0 ∧ (3 : ℤ) ∣ y0) →
        (3 : ℤ) ∣ x0 - y0 →
        (x0 = (zpow alpha (k + 1)).1 ∧ y0 = (zpow alpha (k + 1)).2) ∨
        (x0 = -(zpow alpha (k + 1)).1 ∧ y0 = -(zpow alpha (k + 1)).2) := by
      intro x0 y0 hnorm0 hprim0 hsub
      obtain ⟨d, hd⟩ := hsub
      have h3_x2y : (3 : ℤ) ∣ x0 + 2 * y0 := ⟨d + y0, by linarith⟩
      have h3_yx : (3 : ℤ) ∣ y0 - x0 := ⟨-d, by linarith⟩
      obtain ⟨x', hx'⟩ := h3_x2y
      obtain ⟨y', hy'⟩ := h3_yx
      have hx0_eq : x0 = x' - 2 * y' := by linarith
      have hy0_eq : y0 = x' + y' := by linarith
      have hnorm' : x' ^ 2 + 2 * y' ^ 2 = 3 ^ k := by
        have h3mul : 3 * (x' ^ 2 + 2 * y' ^ 2) = 3 * (3 : ℤ) ^ k := by
          calc
            3 * (x' ^ 2 + 2 * y' ^ 2) = (x' - 2 * y') ^ 2 + 2 * (x' + y') ^ 2 := by ring
            _ = x0 ^ 2 + 2 * y0 ^ 2 := by rw [← hx0_eq, ← hy0_eq]
            _ = 3 ^ (k + 1) := hnorm0
            _ = 3 * 3 ^ k := by ring
        linarith
      have hprim' : ¬ ((3 : ℤ) ∣ x' ∧ (3 : ℤ) ∣ y') := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact hprim0 ⟨⟨a - 2 * b, by linarith⟩, ⟨a + b, by linarith⟩⟩
      have hih := ih x' y' hnorm' hprim'
      rcases hih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        refine ⟨?_, ?_⟩ <;> simp only [zpow, zmul, alpha_fst, alpha_snd] <;> linarith
      · cases k with
        | zero =>
          left
          simp only [zpow] at hx0_eq hy0_eq
          refine ⟨?_, ?_⟩ <;> simp only [zpow, zmul, alpha_fst, alpha_snd] <;> linarith
        | succ m =>
          exfalso
          obtain ⟨q, hq⟩ := alpha_sub_dvd_three (m + 1) (Nat.succ_pos m)
          exact hprim0 ⟨⟨q + (zpow alpha (m + 1)).2, by linarith⟩, ⟨q, by linarith⟩⟩
      · cases k with
        | zero =>
          right
          simp only [zpow] at hx0_eq hy0_eq
          refine ⟨?_, ?_⟩ <;> simp only [zpow, zmul, alpha_fst, alpha_snd] <;> linarith
        | succ m =>
          exfalso
          obtain ⟨q, hq⟩ := alpha_sub_dvd_three (m + 1) (Nat.succ_pos m)
          exact hprim0 ⟨⟨-q - (zpow alpha (m + 1)).2, by linarith⟩, ⟨-q, by linarith⟩⟩
      · right
        refine ⟨?_, ?_⟩ <;> simp only [zpow, zmul, alpha_fst, alpha_snd] <;> linarith
    have hprod_dvd : (3 : ℤ) ∣ (x - y) * (x + y) := by
      refine ⟨(3 : ℤ) ^ k - y ^ 2, ?_⟩
      have hpow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
      linarith
    have hdvd_or : (3 : ℤ) ∣ x - y ∨ (3 : ℤ) ∣ x + y := by
      have hnat : 3 ∣ (x - y).natAbs * (x + y).natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd.mp hprod_dvd
      rcases Nat.prime_three.dvd_mul.mp hnat with h | h
      · exact Or.inl (Int.natCast_dvd.mpr h)
      · exact Or.inr (Int.natCast_dvd.mpr h)
    rcases hdvd_or with hminus | hplus
    · rcases hstep_pos x y hnorm hprim hminus with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · have hnorm_neg : x ^ 2 + 2 * (-y) ^ 2 = 3 ^ (k + 1) := by linarith
      have hprim_neg : ¬ ((3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ -y) := by
        rintro ⟨hx, hy⟩
        exact hprim ⟨hx, dvd_neg.mp hy⟩
      have hsub_neg : (3 : ℤ) ∣ x - (-y) := by simpa [sub_neg_eq_add] using hplus
      rcases hstep_pos x (-y) hnorm_neg hprim_neg hsub_neg with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨hx, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, by linarith⟩))

private theorem alpha_odd_mod_three :
    ∀ n : ℕ, (3 : ℤ) ∣ (zpow alpha (2 * n + 1)).1 - 1 ∧
      (3 : ℤ) ∣ (zpow alpha (2 * n + 1)).2 - 1
  | 0 => by
    constructor <;> (change (3 : ℤ) ∣ (1 : ℤ) - 1; simp)
  | n + 1 => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := alpha_odd_mod_three n
    have hstep : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
    rw [hstep, zpow, zpow]
    simp only [zmul, alpha_fst, alpha_snd]
    exact ⟨⟨-a - 4 * b - 2, by linarith⟩, ⟨2 * a - b, by linarith⟩⟩

private theorem exists_two_pow_mul_odd (r : ℕ) (hr : r ≠ 0) :
    ∃ e w : ℕ, Odd w ∧ r = 2 ^ e * w := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases heven : Even r
    · obtain ⟨m, hm⟩ := heven
      have hm_ne : m ≠ 0 := by intro h0; subst h0; exact hr (by linarith)
      have hm_lt : m < r := by linarith [Nat.pos_of_ne_zero hm_ne]
      obtain ⟨e, w, hw, hmw⟩ := ih m hm_lt hm_ne
      refine ⟨e + 1, w, hw, ?_⟩
      rw [hm, hmw, pow_succ]
      ring
    · exact ⟨0, r, Nat.not_even_iff_odd.mp heven, by simp⟩

private theorem alpha_pow_four : zpow alpha 4 = (-7, -4) := by
  simp only [zpow, zmul, alpha]
  norm_num

private theorem zpow_four_two_pow (e : ℕ) :
    ∃ A B : ℤ, Odd B ∧
      zpow (-7, -4) (2 ^ e) = (1 + (2 : ℤ) ^ (e + 3) * A, (2 : ℤ) ^ (e + 2) * B) := by
  induction e with
  | zero =>
    refine ⟨-1, -1, ⟨-1, by norm_num⟩, ?_⟩
    simp only [pow_zero, zpow, zmul]
    norm_num
  | succ e ih =>
    obtain ⟨A, B, hB_odd, hEq⟩ := ih
    have hsq : zpow (-7, -4) (2 ^ (e + 1)) =
        zmul (zpow (-7, -4) (2 ^ e)) (zpow (-7, -4) (2 ^ e)) := by
      have hadd : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by ring
      rw [hadd, zpow_add]
    rw [hsq, hEq]
    refine ⟨A + (2 : ℤ) ^ (e + 2) * A ^ 2 - (2 : ℤ) ^ (e + 1) * B ^ 2,
      (1 + (2 : ℤ) ^ (e + 3) * A) * B, ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := hB_odd
      refine ⟨(2 : ℤ) ^ (e + 2) * A * (2 * t + 1) + t, ?_⟩
      have hp : (2 : ℤ) ^ (e + 3) = 2 * (2 : ℤ) ^ (e + 2) := by ring
      rw [hp]
      ring
    · apply Prod.ext
      · simp only [zmul]
        have h1 : (2 : ℤ) ^ (e + 1 + 3) = 2 * (2 : ℤ) ^ (e + 3) := by ring
        have h2 : (2 : ℤ) ^ (e + 3) = 2 * (2 : ℤ) ^ (e + 2) := by ring
        have h3 : (2 : ℤ) ^ (e + 2) = 2 * (2 : ℤ) ^ (e + 1) := by ring
        rw [h1, h2, h3]
        ring
      · simp only [zmul]
        have h1 : (2 : ℤ) ^ (e + 1 + 2) = 2 * (2 : ℤ) ^ (e + 2) := by ring
        rw [h1]
        ring

private theorem zpow_lift_mul_step (e : ℕ) (A B : ℤ) :
    ∀ w : ℕ, ∃ Aw Bw : ℤ,
      zpow (1 + (2 : ℤ) ^ (e + 3) * A, (2 : ℤ) ^ (e + 2) * B) w =
        (1 + (2 : ℤ) ^ (e + 3) * Aw, (2 : ℤ) ^ (e + 2) * Bw) ∧
      (2 : ℤ) ∣ Bw - (w : ℤ) * B
  | 0 => ⟨0, 0, by simp [zpow], by simp⟩
  | w + 1 => by
    obtain ⟨Aw, Bw, hEq, ⟨q, hq⟩⟩ := zpow_lift_mul_step e A B w
    rw [zpow, hEq]
    refine ⟨Aw + A + (2 : ℤ) ^ (e + 3) * Aw * A - (2 : ℤ) ^ (e + 2) * Bw * B,
      Bw + B + (2 : ℤ) ^ (e + 3) * (Aw * B + Bw * A), ?_, ?_⟩
    · apply Prod.ext
      · simp only [zmul]
        have h1 : (2 : ℤ) ^ (e + 3) = 2 * (2 : ℤ) ^ (e + 2) := by ring
        rw [h1]
        ring
      · simp only [zmul]
        ring
    · refine ⟨q + (2 : ℤ) ^ (e + 2) * (Aw * B + Bw * A), ?_⟩
      have h1 : (2 : ℤ) ^ (e + 3) = 2 * (2 : ℤ) ^ (e + 2) := by ring
      push_cast
      rw [h1]
      linarith

private theorem zpow_four_pos (r : ℕ) (hr : r ≠ 0) :
    ∃ e : ℕ, ∃ Ar Br : ℤ, Odd Br ∧
      zpow alpha (4 * r) = (1 + (2 : ℤ) ^ (e + 3) * Ar, (2 : ℤ) ^ (e + 2) * Br) := by
  obtain ⟨e, w, hw_odd, hr_eq⟩ := exists_two_pow_mul_odd r hr
  obtain ⟨A, B, hB_odd, h2e⟩ := zpow_four_two_pow e
  obtain ⟨Aw, Bw, hAw, ⟨q, hq⟩⟩ := zpow_lift_mul_step e A B w
  refine ⟨e, Aw, Bw, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hw_odd
    obtain ⟨s, hs⟩ := hB_odd
    refine ⟨q + (2 * (t : ℤ) * s + (t : ℤ) + s), ?_⟩
    have hwt : (w : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    rw [hwt, hs] at hq
    linarith
  · rw [zpow_mul, alpha_pow_four, hr_eq, zpow_mul, h2e, hAw]

private theorem alpha_imag_eq_one_of_odd {k : ℕ} (hk_odd : Odd k)
    (him : (zpow alpha k).2 = 1) : k = 1 ∨ k = 3 := by
  obtain ⟨m, rfl⟩ := hk_odd
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · by_cases hr0 : r = 0
    · left; subst hr0; linarith
    · exfalso
      obtain ⟨e, Ar, Br, hBr_odd, h4r⟩ := zpow_four_pos r hr0
      have hk_eq : 2 * m + 1 = 1 + 4 * r := by linarith
      rw [hk_eq, zpow_add, h4r] at him
      change (1 : ℤ) * ((2 : ℤ) ^ (e + 2) * Br) + (1 : ℤ) * (1 + (2 : ℤ) ^ (e + 3) * Ar) = 1 at him
      have hzero : (2 : ℤ) ^ (e + 2) * (Br + 2 * Ar) = 0 := by
        have h1 : (2 : ℤ) ^ (e + 3) = 2 * (2 : ℤ) ^ (e + 2) := by ring
        rw [h1] at him
        linarith
      have hpow_ne : (2 : ℤ) ^ (e + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hodd_zero : Br + 2 * Ar = 0 := (mul_eq_zero.mp hzero).resolve_left hpow_ne
      obtain ⟨s, rfl⟩ := hBr_odd
      have hmod := congrArg (· % 2) hodd_zero
      have h2 : (2 * s + 1 + 2 * Ar) % 2 = 1 := by
        have : 2 * s + 1 + 2 * Ar = 1 + 2 * (s + Ar) := by ring
        rw [this, Int.add_mul_emod_self_left]
        norm_num
      norm_num [h2] at hmod
  · by_cases hr0 : r = 0
    · right; subst hr0; linarith
    · exfalso
      obtain ⟨e, Ar, Br, hBr_odd, h4r⟩ := zpow_four_pos r hr0
      have hk_eq : 2 * m + 1 = 3 + 4 * r := by linarith
      have ha3 : zpow alpha 3 = (-5, 1) := by
        simp only [zpow, zmul, alpha]; norm_num
      rw [hk_eq, zpow_add, ha3, h4r] at him
      change (-5 : ℤ) * ((2 : ℤ) ^ (e + 2) * Br) + (1 : ℤ) * (1 + (2 : ℤ) ^ (e + 3) * Ar) = 1 at him
      have hzero : (2 : ℤ) ^ (e + 2) * (2 * Ar - 5 * Br) = 0 := by
        have h1 : (2 : ℤ) ^ (e + 3) = 2 * (2 : ℤ) ^ (e + 2) := by ring
        rw [h1] at him
        linarith
      have hpow_ne : (2 : ℤ) ^ (e + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hodd_zero : 2 * Ar - 5 * Br = 0 := (mul_eq_zero.mp hzero).resolve_left hpow_ne
      obtain ⟨s, rfl⟩ := hBr_odd
      have hmod := congrArg (· % 2) hodd_zero
      have h2 : (2 * Ar - 5 * (2 * s + 1)) % 2 = 1 := by
        have : 2 * Ar - 5 * (2 * s + 1) = 1 + 2 * (Ar - 5 * s - 3) := by ring
        rw [this, Int.add_mul_emod_self_left]
        norm_num
      norm_num [h2] at hmod

/-- Complete unconditional classification of the `p = 3` case (`2 + a^2 = 3^k`) of Erdős 405. -/
theorem erdos405_p_eq_three {a k : ℕ} :
    Nat.factorial (3 - 1) + a ^ (3 - 1) = 3 ^ k ↔ (a = 1 ∧ k = 1) ∨ (a = 5 ∧ k = 3) := by
  constructor
  · intro heq
    change 2 + a ^ 2 = 3 ^ k at heq
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
      · exfalso
        have hsq : 2 + a ^ 2 = (3 ^ m) ^ 2 := by
          rw [heq, hm, ← two_mul, mul_comm, pow_mul]
        have ha_lt : a < 3 ^ m := by
          by_contra hle
          have hsq_le : (3 ^ m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
          linarith
        have ha_le : a + 1 ≤ 3 ^ m := ha_lt
        have hsq_ge : (a + 1) ^ 2 ≤ (3 ^ m) ^ 2 := Nat.pow_le_pow_left ha_le 2
        have ha0 : a = 0 := by nlinarith
        subst ha0
        have h3m2 : (3 ^ m) ^ 2 = 2 := by linarith
        rcases m with _ | r
        · norm_num at h3m2
        · have hge3 : 3 ≤ 3 ^ (r + 1) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos r)
          have hge9 : 9 ≤ (3 ^ (r + 1)) ^ 2 := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ (3 ^ (r + 1)) ^ 2 := Nat.pow_le_pow_left hge3 2
          linarith
      · exact hodd
    have hnorm : (a : ℤ) ^ 2 + 2 * (1 : ℤ) ^ 2 = (3 : ℤ) ^ k := by
      have hcast : ((2 + a ^ 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) := congrArg Nat.cast heq
      push_cast at hcast
      linarith
    have hprim : ¬ ((3 : ℤ) ∣ (a : ℤ) ∧ (3 : ℤ) ∣ (1 : ℤ)) := by
      rintro ⟨_, h31⟩
      have h1 : (3 : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h31
      linarith
    have hcls := norm_eq_three_pow_classification k (a : ℤ) 1 hnorm hprim
    have him_eq_one : (zpow alpha k).2 = 1 := by
      rcases hk_odd with ⟨n, rfl⟩
      obtain ⟨_, ⟨q, hq⟩⟩ := alpha_odd_mod_three n
      have hne_neg_one : (zpow alpha (2 * n + 1)).2 ≠ -1 := by
        intro hneg
        rw [hneg] at hq
        have h32 : (3 : ℤ) ∣ (-2 : ℤ) := ⟨q, by linarith⟩
        have h32' : (3 : ℤ) ∣ (2 : ℤ) := dvd_neg.mp h32
        have hle : (3 : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h32'
        linarith
      rcases hcls with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
      · exact hy.symm
      · exfalso; exact hne_neg_one (by linarith)
      · exact hy.symm
      · exfalso; exact hne_neg_one (by linarith)
    rcases alpha_imag_eq_one_of_odd hk_odd him_eq_one with rfl | rfl
    · left
      have ha1 : a = 1 := by nlinarith
      exact ⟨ha1, rfl⟩
    · right
      have ha5 : a = 5 := by nlinarith
      exact ⟨ha5, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [Nat.factorial]

/-! ### Part 2: Complete Classification of `p = 5` (`24 + a^4 = 5^k`) -/

/-- Complete unconditional classification of the `p = 5` case (`24 + a^4 = 5^k`) of Erdős 405. -/
theorem erdos405_p_eq_five {a k : ℕ} :
    Nat.factorial (5 - 1) + a ^ (5 - 1) = 5 ^ k ↔ a = 1 ∧ k = 2 := by
  constructor
  · intro heq
    change 24 + a ^ 4 = 5 ^ k at heq
    have ha_odd : Odd a := by
      by_contra hnot
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
      have h2_lhs : 2 ∣ 24 + a ^ 4 := by
        refine ⟨12 + 8 * t ^ 4, ?_⟩
        rw [ht]
        ring
      rw [heq] at h2_lhs
      have h2_5 : 2 ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_lhs
      have hmod := congrArg (· % 2) h2_5.choose_spec
      norm_num [Nat.mul_mod_right] at hmod
    have hk_even : Even k := by
      rcases Nat.even_or_odd k with hev | ⟨m, rfl⟩
      · exact hev
      · exfalso
        obtain ⟨t, rfl⟩ := ha_odd
        have hmod_lhs : (24 + (2 * t + 1) ^ 4) % 8 = 1 := by
          have h1 : 24 + (2 * t + 1) ^ 4 = 1 + 8 * (3 + 2 * t ^ 4 + 4 * t ^ 3 + 3 * t ^ 2 + t) := by
            ring
          rw [h1, Nat.add_mul_mod_self_left]
        have h5_2m : ∀ r : ℕ, 5 ^ (2 * r + 1) % 8 = 5 := by
          intro r
          induction r with
          | zero => norm_num
          | succ r ih =>
            have h1 : 5 ^ (2 * (r + 1) + 1) = 25 * 5 ^ (2 * r + 1) := by ring
            rw [h1, Nat.mul_mod, ih]
        have hmod := congrArg (· % 8) heq
        rw [hmod_lhs, h5_2m m] at hmod
        norm_num at hmod
    obtain ⟨m, hm⟩ := hk_even
    have hsq : 24 + (a ^ 2) ^ 2 = (5 ^ m) ^ 2 := by
      have h1 : 5 ^ k = (5 ^ m) ^ 2 := by
        rw [hm, ← two_mul, mul_comm, pow_mul]
      have h2 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      linarith
    have ha2_lt : a ^ 2 < 5 ^ m := by
      by_contra hle
      have hsq_le : (5 ^ m) ^ 2 ≤ (a ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
      linarith
    have hdiff : (5 ^ m - a ^ 2) * (5 ^ m + a ^ 2) = 24 := by
      have hsub : 5 ^ m - a ^ 2 + a ^ 2 = 5 ^ m := Nat.sub_add_cancel (le_of_lt ha2_lt)
      nlinarith
    have h5m_le : 5 ^ m ≤ 24 := by
      have hpos : 1 ≤ 5 ^ m - a ^ 2 := Nat.sub_pos_of_lt ha2_lt
      nlinarith
    have hm_le : m ≤ 1 := by
      by_contra hgt
      have hm2 : 2 ≤ m := Nat.lt_of_not_ge hgt
      have h25 : 25 ≤ 5 ^ m := by
        calc
          25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      linarith
    rcases m with _ | _ | r
    · norm_num at hsq; nlinarith
    · have h25 : (5 ^ (0 + 1)) ^ 2 = 25 := by norm_num
      have ha4 : a ^ 4 = 1 := by linarith
      have ha1 : a = 1 := by
        rcases a with _ | _ | s
        · norm_num at ha4
        · rfl
        · have hge2 : 2 ≤ s + 2 := by linarith
          have hge16 : 16 ≤ (s + 2) ^ 4 := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ (s + 2) ^ 4 := Nat.pow_le_pow_left hge2 4
          linarith
      exact ⟨ha1, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num [Nat.factorial]

/-! ### Part 3: Liouville's Theorem (1856) for `a = 1` and All Odd Primes `p` -/

private theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R}
    (hx : x * x = 0) : ∀ m : ℕ, (1 + x) ^ m = 1 + (m : R) * x
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero hx m]
    calc
      (1 + (m : R) * x) * (1 + x)
          = 1 + ((m : R) + 1) * x + (m : R) * (x * x) := by ring
      _ = 1 + ((m + 1 : ℕ) : R) * x := by rw [hx, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

private theorem sq_sub_one_dvd_factorial {p : ℕ} (hp7 : 7 ≤ p) (hodd : Odd p) :
    (p - 1) ^ 2 ∣ Nat.factorial (p - 1) := by
  obtain ⟨m, hm⟩ := hodd
  have hm_ge3 : 3 ≤ m := by linarith
  have hpm1 : p - 1 = 2 * m := by rw [hm, Nat.add_sub_cancel]
  rw [hpm1]
  have h2_le : 2 ≤ 2 * m - 1 := by
    have h1 : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by linarith)
    linarith
  have hm_le : m ≤ 2 * m - 1 := by
    have h1 : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by linarith)
    linarith
  have hfact_split : Nat.factorial (2 * m) = (2 * m) * Nat.factorial (2 * m - 1) := by
    have h1 : 2 * m = (2 * m - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
    conv_lhs => rw [h1]
    rw [Nat.factorial_succ, ← h1]
  have h2m_dvd_prev : 2 * m ∣ Nat.factorial (2 * m - 1) := by
    have hprod_fact : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, i = Nat.factorial n := by
      intro n
      induction n with
      | zero => simp [Nat.factorial]
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          constructor
          · intro ⟨hx1, hxn⟩
            rcases eq_or_lt_of_le hxn with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hx1, Nat.lt_succ_iff.mp hlt⟩
          · rintro (rfl | ⟨hx1, hxn⟩)
            · exact ⟨Nat.succ_pos n, le_refl _⟩
            · exact ⟨hx1, le_trans hxn (Nat.le_succ n)⟩
        have hnot : n + 1 ∉ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc, not_and, not_le]
          intro _; exact Nat.lt_succ_self n
        rw [hsplit, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    rw [← hprod_fact (2 * m - 1)]
    have hsub : ({2, m} : Finset ℕ) ⊆ Finset.Icc 1 (2 * m - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]
      rcases hx with rfl | rfl
      · exact ⟨by norm_num, h2_le⟩
      · exact ⟨by linarith, hm_le⟩
    have h2_ne_m : (2 : ℕ) ≠ m := by linarith
    have hprod_pair : ∏ i ∈ ({2, m} : Finset ℕ), i = 2 * m := by
      rw [Finset.prod_pair h2_ne_m]
    have hdvd_p := Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hsub
    rwa [hprod_pair] at hdvd_p
  rw [hfact_split, sq]
  exact mul_dvd_mul_left (2 * m) h2m_dvd_prev

private theorem factorial_add_one_lt_pow {p : ℕ} (hp4 : 4 ≤ p) :
    ∀ n : ℕ, 2 ≤ n → n ≤ p - 1 → Nat.factorial n + 1 < p ^ n
  | 0, hn, _ => by linarith
  | 1, hn, _ => by linarith
  | 2, _, _ => by
    change 3 < p ^ 2
    nlinarith
  | n + 3, _, hle => by
    have ih := factorial_add_one_lt_pow hp4 (n + 2) (by norm_num) (by linarith)
    have hstep_le : n + 3 ≤ p - 1 := hle
    have hlt_p : n + 3 < p := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith)
      linarith
    have hfac : Nat.factorial (n + 3) + 1 ≤ (n + 3) * (Nat.factorial (n + 2) + 1) := by
      rw [Nat.factorial_succ]
      nlinarith
    have hmul_lt : (n + 3) * (Nat.factorial (n + 2) + 1) < p * p ^ (n + 2) := by
      have hpos : 0 < Nat.factorial (n + 2) + 1 := Nat.succ_pos _
      calc
        (n + 3) * (Nat.factorial (n + 2) + 1)
            ≤ (n + 3) * p ^ (n + 2) := Nat.mul_le_mul_left _ (le_of_lt ih)
        _ < p * p ^ (n + 2) := Nat.mul_lt_mul_of_pos_right hlt_p (pow_pos (by linarith) _)
    rw [pow_succ']
    exact lt_of_le_of_lt hfac hmul_lt

/-- Liouville's theorem (1856): `(p - 1)! + 1 = p^k` for an odd prime `p` holds only at
`(k, p) = (1, 3)` and `(k, p) = (2, 5)`. -/
theorem erdos405_a_eq_one_liouville {k p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (heq : Nat.factorial (p - 1) + 1 ^ (p - 1) = p ^ k) :
    (k = 1 ∧ p = 3) ∨ (k = 2 ∧ p = 5) := by
  rw [one_pow] at heq
  by_cases hp7 : 7 ≤ p
  · exfalso
    have hsq_dvd : (p - 1) ^ 2 ∣ Nat.factorial (p - 1) := sq_sub_one_dvd_factorial hp7 hodd
    have hp_cast : (p : ZMod ((p - 1) ^ 2)) = 1 + ((p - 1 : ℕ) : ZMod ((p - 1) ^ 2)) := by
      have hnat : p = 1 + (p - 1) := by
        have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
        linarith
      have hcast := congrArg (Nat.cast : ℕ → ZMod ((p - 1) ^ 2)) hnat
      simpa only [Nat.cast_add, Nat.cast_one] using hcast
    have hx_sq : ((p - 1 : ℕ) : ZMod ((p - 1) ^ 2)) * ((p - 1 : ℕ) : ZMod ((p - 1) ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    have hpk_zmod : (p : ZMod ((p - 1) ^ 2)) ^ k = 1 := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod ((p - 1) ^ 2)) heq
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hcast
      have h0 : ((Nat.factorial (p - 1) : ℕ) : ZMod ((p - 1) ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hsq_dvd
      rw [h0, zero_add] at hcast
      exact hcast.symm
    rw [hp_cast, one_add_pow_of_sq_zero hx_sq k] at hpk_zmod
    have hk_zero : ((k * (p - 1) : ℕ) : ZMod ((p - 1) ^ 2)) = 0 := by
      rw [Nat.cast_mul]
      have h1 : (1 : ZMod ((p - 1) ^ 2)) + (k : ZMod ((p - 1) ^ 2)) *
          ((p - 1 : ℕ) : ZMod ((p - 1) ^ 2)) - 1 = 1 - 1 := congrArg (· - 1) hpk_zmod
      simpa only [add_sub_cancel_left, sub_self] using h1
    have hdvd_mul : (p - 1) ^ 2 ∣ k * (p - 1) := (ZMod.natCast_eq_zero_iff _ _).1 hk_zero
    have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hpm1_dvd_k : p - 1 ∣ k := by
      obtain ⟨t, ht⟩ := hdvd_mul
      refine ⟨t, ?_⟩
      have hmul : (p - 1) * k = (p - 1) * ((p - 1) * t) := by
        rw [sq] at ht
        linarith
      exact Nat.eq_of_mul_eq_mul_left hpm1_pos hmul
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by linarith
      subst hk0
      have hfac_pos : 0 < Nat.factorial (p - 1) := Nat.factorial_pos _
      rw [pow_zero] at heq
      linarith
    have hpm1_le_k : p - 1 ≤ k := Nat.le_of_dvd hk_pos hpm1_dvd_k
    have hlt : Nat.factorial (p - 1) + 1 < p ^ (p - 1) := by
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      exact factorial_add_one_lt_pow (by linarith) (p - 1) (by linarith) (le_refl _)
    have hle : p ^ (p - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos hpm1_le_k
    linarith
  · have hlt7 : p < 7 := Nat.lt_of_not_ge hp7
    obtain ⟨m, rfl⟩ := hodd
    have hm_le : m ≤ 2 := by linarith
    rcases m with _ | _ | _ | r
    · exact absurd hp Nat.not_prime_one
    · left
      have h3 : (1 = 1 ∧ k = 1) ∨ (1 = 5 ∧ k = 3) :=
        erdos405_p_eq_three.mp (by simpa [one_pow] using heq)
      rcases h3 with ⟨_, rfl⟩ | ⟨h15, _⟩
      · exact ⟨rfl, rfl⟩
      · norm_num at h15
    · right
      have h5 : 1 = 1 ∧ k = 2 := erdos405_p_eq_five.mp (by simpa [one_pow] using heq)
      exact ⟨h5.2, rfl⟩
    · linarith

/-! ### Part 4: Elementary Large-Prime Structural Locks (`p ≥ 7`) & Exact Conditional Reduction -/

private theorem coprime_factorial_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n < p → Nat.Coprime p (Nat.factorial n)
  | 0, _ => Nat.coprime_one_right p
  | n + 1, hn => by
    rw [Nat.factorial_succ]
    have hcop_succ : Nat.Coprime p (n + 1) :=
      hp.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd (Nat.succ_pos n) hd]
    exact hcop_succ.mul_right (coprime_factorial_of_lt hp n (lt_trans (Nat.lt_succ_self n) hn))

/-- Elementary large-prime locks for any solution `(a, k, p)` with prime `p ≥ 7`:
every prime `q ≤ p` fails to divide `a`, hence `p < a` and `p ≤ k`; moreover `p % 8 ≠ 1 → Even k`. -/
theorem erdos405_large_prime_locks {a k p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (heq : Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k) :
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ (q ∣ a)) ∧ p < a ∧ p ≤ k ∧ (p % 8 ≠ 1 → Even k) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by linarith)
  have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by linarith
    subst hk0
    rw [pow_zero] at heq
    have h2 : 2 ≤ Nat.factorial (p - 1) := by
      have h1 : 2 ≤ p - 1 := by
        have hs : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
        linarith
      exact le_trans (by norm_num : 2 ≤ Nat.factorial 2) (Nat.factorial_le h1)
    linarith [Nat.zero_le (a ^ (p - 1))]
  have hno_small_prime : ∀ q : ℕ, q.Prime → q ≤ p → ¬ (q ∣ a) := by
    intro q hq hq_le hqa
    have hq_pow : q ∣ a ^ (p - 1) := dvd_pow hqa (ne_of_gt hpm1_pos)
    rcases eq_or_lt_of_le hq_le with hEq | hq_lt
    · subst hEq
      have hp_pk : q ∣ q ^ k := dvd_pow_self q (ne_of_gt hk_pos)
      have hp_fac : q ∣ Nat.factorial (q - 1) := by
        have hsub : Nat.factorial (q - 1) = q ^ k - a ^ (q - 1) :=
          Nat.eq_sub_of_add_eq heq
        rw [hsub]
        exact Nat.dvd_sub hp_pk hq_pow
      have hcop : Nat.Coprime q (Nat.factorial (q - 1)) :=
        coprime_factorial_of_lt hq (q - 1) (Nat.sub_lt hq.pos zero_lt_one)
      exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hp_fac)
    · have hq_le_pm1 : q ≤ p - 1 := by
        have hs : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
        linarith
      have hq_fac : q ∣ Nat.factorial (p - 1) := Nat.dvd_factorial hq.pos hq_le_pm1
      have hq_pk : q ∣ p ^ k := by
        rw [← heq]
        exact Nat.dvd_add hq_fac hq_pow
      have hq_p : q ∣ p := hq.dvd_of_dvd_pow hq_pk
      rcases hp.eq_one_or_self_of_dvd q hq_p with h1 | hself
      · exact hq.ne_one h1
      · linarith
  have ha_ne0 : a ≠ 0 := fun h0 => hno_small_prime 2 Nat.prime_two (by linarith) (h0 ▸ dvd_zero 2)
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    subst ha1
    rcases erdos405_a_eq_one_liouville hp hp_odd heq with ⟨_, h3⟩ | ⟨_, h5⟩ <;> linarith
  have ha_gt1 : 1 < a := by
    have hge1 : 1 ≤ a := Nat.pos_of_ne_zero ha_ne0
    rcases eq_or_lt_of_le hge1 with h1 | hgt
    · exact absurd h1.symm ha_ne1
    · exact hgt
  have hp_lt_a : p < a := by
    have hmf_prime : a.minFac.Prime := Nat.minFac_prime ha_ne1
    have hmf_dvd : a.minFac ∣ a := Nat.minFac_dvd a
    have hmf_gt : p < a.minFac := by
      by_contra hle
      exact hno_small_prime a.minFac hmf_prime (Nat.le_of_not_gt hle) hmf_dvd
    exact lt_of_lt_of_le hmf_gt (Nat.minFac_le (Nat.pos_of_ne_zero ha_ne0))
  have hp_le_k : p ≤ k := by
    have hpow_lt : p ^ (p - 1) < p ^ k := by
      calc
        p ^ (p - 1) < a ^ (p - 1) := Nat.pow_lt_pow_left hp_lt_a (ne_of_gt hpm1_pos)
        _ < Nat.factorial (p - 1) + a ^ (p - 1) :=
            Nat.lt_add_of_pos_left (Nat.factorial_pos (p - 1))
        _ = p ^ k := heq
    have hlt_exp : p - 1 < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
    have hs : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    linarith
  have heven_of_mod8 : p % 8 ≠ 1 → Even k := by
    intro hmod8
    rcases Nat.even_or_odd k with hev | ⟨m, rfl⟩
    · exact hev
    · exfalso
      have h8_fac : 8 ∣ Nat.factorial (p - 1) := by
        have h4 : 4 ≤ p - 1 := by
          have hs : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
          linarith
        have h24 : 24 ∣ Nat.factorial (p - 1) := by
          have : Nat.factorial 4 = 24 := by norm_num [Nat.factorial]
          rw [← this]
          exact Nat.factorial_dvd_factorial h4
        exact dvd_trans ⟨3, rfl⟩ h24
      have ha_odd : Odd a := by
        by_contra hnot
        exact hno_small_prime 2 Nat.prime_two (by linarith)
          (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))
      have ha_pow_mod8 : a ^ (p - 1) % 8 = 1 := by
        obtain ⟨u, hu⟩ := hp_odd
        have hpm1_eq : p - 1 = 2 * u := by
          have hs : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
          linarith
        rw [hpm1_eq, pow_mul]
        have ha2_mod8 : a ^ 2 % 8 = 1 := by
          obtain ⟨t, rfl⟩ := ha_odd
          have h1 : (2 * t + 1) ^ 2 = 1 + 4 * t * (t + 1) := by ring
          have h2 : 2 ∣ t * (t + 1) := by
            rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
            · exact ⟨s * (s + s + 1), by ring⟩
            · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
          obtain ⟨q, hq⟩ := h2
          have h8 : (2 * t + 1) ^ 2 = 1 + 8 * q := by linarith
          rw [h8, Nat.add_mul_mod_self_left]
        have hpow_one : ∀ r : ℕ, (a ^ 2) ^ r % 8 = 1 := by
          intro r
          induction r with
          | zero => norm_num
          | succ r ih =>
            rw [pow_succ, Nat.mul_mod, ih, ha2_mod8]
        exact hpow_one u
      have hp2_mod8 : p ^ 2 % 8 = 1 := by
        obtain ⟨t, rfl⟩ := hp_odd
        have h2 : 2 ∣ t * (t + 1) := by
          rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · exact ⟨s * (s + s + 1), by ring⟩
          · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
        obtain ⟨q, hq⟩ := h2
        have h8 : (2 * t + 1) ^ 2 = 1 + 8 * q := by linarith
        rw [h8, Nat.add_mul_mod_self_left]
      have hpk_mod8 : ∀ r : ℕ, p ^ (2 * r + 1) % 8 = p % 8 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have h1 : p ^ (2 * (r + 1) + 1) = p ^ 2 * p ^ (2 * r + 1) := by ring
          rw [h1, Nat.mul_mod, hp2_mod8, ih, one_mul, Nat.mod_mod]
      have hmod_eq := congrArg (· % 8) heq
      obtain ⟨c, hc⟩ := h8_fac
      rw [hc, Nat.mul_add_mod, ha_pow_mod8, hpk_mod8 m] at hmod_eq
      exact hmod8 hmod_eq.symm
  exact ⟨hno_small_prime, hp_lt_a, hp_le_k, heven_of_mod8⟩

/-- Exact conditional reduction of `erdos_405.variants.yu_liu` to the single remaining large-prime
Baker/Yu `2`-adic linear-forms-in-logarithms seam (`7 ≤ p`, `p < a`, `p ≤ k`). -/
theorem erdos_405_yu_liu_of_no_large_prime_solution
    (hBakerYu : ∀ a k p : ℕ, p.Prime → 7 ≤ p → p < a → p ≤ k →
      Nat.factorial (p - 1) + a ^ (p - 1) ≠ p ^ k) :
    { x : ℕ × ℕ × ℕ | let (a, k, p) := x; p.Prime ∧ Odd p ∧
      Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k } =
    {(1, 1, 3), (5, 3, 3), (1, 2, 5)} := by
  ext ⟨a, k, p⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hodd, heq⟩
    by_cases hp7 : 7 ≤ p
    · exfalso
      obtain ⟨_, hpa, hpk, _⟩ := erdos405_large_prime_locks hp hp7 heq
      exact hBakerYu a k p hp hp7 hpa hpk heq
    · have hlt7 : p < 7 := Nat.lt_of_not_ge hp7
      obtain ⟨m, rfl⟩ := hodd
      have hm_le : m ≤ 2 := by linarith
      rcases m with _ | _ | _ | r
      · exact absurd hp Nat.not_prime_one
      · rcases erdos405_p_eq_three.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rcases erdos405_p_eq_five.mp heq with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨Nat.prime_three, ⟨1, rfl⟩, erdos405_p_eq_three.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨Nat.prime_three, ⟨1, rfl⟩, erdos405_p_eq_three.mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨Nat.prime_five, ⟨2, rfl⟩, erdos405_p_eq_five.mpr ⟨rfl, rfl⟩⟩

/-- Exact conditional reduction of `erdos_405` (finiteness) to the same Baker/Yu seam. -/
theorem erdos_405_of_no_large_prime_solution
    (hBakerYu : ∀ a k p : ℕ, p.Prime → 7 ≤ p → p < a → p ≤ k →
      Nat.factorial (p - 1) + a ^ (p - 1) ≠ p ^ k) :
    Set.Finite { x : ℕ × ℕ × ℕ | let (a, k, p) := x; p.Prime ∧ Odd p ∧
      Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k } := by
  rw [erdos_405_yu_liu_of_no_large_prime_solution hBakerYu]
  exact Set.toFinite _

end Erdos405
