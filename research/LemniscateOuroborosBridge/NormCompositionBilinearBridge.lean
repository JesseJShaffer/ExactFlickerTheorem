import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Option 5 Companion Bridge — 4-Rail Two-Branch Norm Composition & Coprime Bilinear Split

Clean-room pure-discrete (`ℕ` / `ℤ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
companion module inside `ExactFlickerTheorem/research/LemniscateOuroborosBridge/`
(strictly outside Astra's active `LegendreAllNWaveExpirationAssault/` room!).

Formalizes the exact algebraic engine verified by `scout_opt5_norm_composition_bilinear.py`
across Legendre shells `N = 200..510,510`:
  1. **All-Four-Rail Two-Branch Norm Composition Identities (`ℤ`):**
     - Gaussian (`R1, R5`: `a² + b²`):
       `(u² + v²)(r² + s²) = (ur - vs)² + (us + vr)² = (ur + vs)² + (us - vr)²`,
       with exact difference-of-squares gap `(ur + vs)² - (ur - vs)² = 4 u v r s`.
     - Eisenstein (`R7`: `a² + 3b²`):
       `(u² + 3v²)(r² + 3s²) = (ur - 3vs)² + 3(us + vr)² = (ur + 3vs)² + 3(us - vr)²`.
     - Reflected Pell (`R11`: `3b² - a²`):
       `(u² - 3v²)(3s² - r²) = 3(us + vr)² - (ur + 3vs)² = 3(us - vr)² - (ur - 3vs)²`.
  2. **Exact Coprime Multiplicative Split (`splitFullCount_mul_coprime`):**
     For ANY rail-splitting predicate `S : ℕ → Prop`, defining
     `splitFullCount S n = 2^(ω(n) - 1)` if `1 < n` and all prime factors of `n` satisfy `S`
     (else `0`), proves unconditionally for ALL coprime `1 < d`, `1 < e`:
       `splitFullCount S (d * e) = 2 * splitFullCount S d * splitFullCount S e`.
  3. **Exact Squarefree Bilinear Divisor-Sum Identity (`splitFullCount_mul_properDivCount_eq_bilinear`):**
     For every squarefree `1 < x`, proves that weighting proper divisors `d ∣ x` (`1 < d ≤ N`)
     by `splitFullCount S x` equals the bilinear norm sum
     `∑ d ∈ properDivs, 2 * splitFullCount S d * splitFullCount S (x / d)` — preserving the
     exact `1/2` (`P-2`) and `1/4` (`P-3`) rail-norm savings automatically!
-/

namespace ExactFlickerTheorem.Research.LemniscateOuroboros

open Finset

-- ============================================================================
-- Section 1: All-Four-Rail Two-Branch Norm-Composition Identities (Pure `ℤ`)
-- ============================================================================

/-- **Gaussian Two-Branch Composition (`R1, R5`: `a² + b²`):**
every norm factorization `(u² + v²)(r² + s²)` produces TWO conjugate representations
`(ur - vs, us + vr)` and `(ur + vs, us - vr)`, whose coordinate-square difference equals
`4 u v r s` (exact difference-of-squares reciprocity!). -/
theorem gaussian_two_branch_composition (u v r s : ℤ) :
    (u ^ 2 + v ^ 2) * (r ^ 2 + s ^ 2) = (u * r - v * s) ^ 2 + (u * s + v * r) ^ 2 ∧
    (u ^ 2 + v ^ 2) * (r ^ 2 + s ^ 2) = (u * r + v * s) ^ 2 + (u * s - v * r) ^ 2 ∧
    (u * r + v * s) ^ 2 - (u * r - v * s) ^ 2 = 4 * u * v * r * s ∧
    (u * s + v * r) ^ 2 - (u * s - v * r) ^ 2 = 4 * u * v * r * s := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Eisenstein Two-Branch Composition (`R7`: `a² + 3b²`):**
every Eisenstein norm factorization `(u² + 3v²)(r² + 3s²)` produces TWO conjugate
representations `(ur - 3vs, us + vr)` and `(ur + 3vs, us - vr)`, with coordinate-square gap
`12 u v r s`. -/
theorem eisenstein_two_branch_composition (u v r s : ℤ) :
    (u ^ 2 + 3 * v ^ 2) * (r ^ 2 + 3 * s ^ 2) = (u * r - 3 * v * s) ^ 2 + 3 * (u * s + v * r) ^ 2 ∧
    (u ^ 2 + 3 * v ^ 2) * (r ^ 2 + 3 * s ^ 2) = (u * r + 3 * v * s) ^ 2 + 3 * (u * s - v * r) ^ 2 ∧
    (u * r + 3 * v * s) ^ 2 - (u * r - 3 * v * s) ^ 2 = 12 * u * v * r * s := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Reflected Pell Two-Branch Composition (`R11`: `3b² - a²`):**
multiplying a rail-1 norm `u² - 3v²` by a rail-11 norm `3s² - r²` produces TWO conjugate
`3B² - A²` representations `(ur + 3vs, us + vr)` and `(ur - 3vs, us - vr)`, with
`3`-weighted gap `12 u v r s`. -/
theorem pell3_two_branch_composition (u v r s : ℤ) :
    (u ^ 2 - 3 * v ^ 2) * (3 * s ^ 2 - r ^ 2) = 3 * (u * s + v * r) ^ 2 - (u * r + 3 * v * s) ^ 2 ∧
    (u ^ 2 - 3 * v ^ 2) * (3 * s ^ 2 - r ^ 2) = 3 * (u * s - v * r) ^ 2 - (u * r - 3 * v * s) ^ 2 ∧
    3 * (u * s + v * r) ^ 2 - 3 * (u * s - v * r) ^ 2 = 12 * u * v * r * s := by
  refine ⟨by ring, by ring, by ring⟩

-- ============================================================================
-- Section 2: Exact Coprime Multiplicative Split `r_full(d * e) = 2 * r_full(d) * r_full(e)`
-- ============================================================================

/-- Exact full-cell count `2^(ω(n) - 1)` when `1 < n` and every prime factor of `n` splits
under rail predicate `S`, and `0` otherwise. -/
noncomputable def splitFullCount (S : ℕ → Prop) [DecidablePred S] (n : ℕ) : ℕ :=
  if 1 < n ∧ ∀ p ∈ n.primeFactors, S p then 2 ^ (n.primeFactors.card - 1) else 0

/-- For any prime `p` satisfying `S p`, `splitFullCount S p = 1` (unique primitive cell!). -/
theorem splitFullCount_prime_of_split {S : ℕ → Prop} [DecidablePred S] {p : ℕ}
    (hp : p.Prime) (hS : S p) : splitFullCount S p = 1 := by
  unfold splitFullCount
  have hcond : 1 < p ∧ ∀ q ∈ p.primeFactors, S q := by
    refine ⟨hp.one_lt, fun q hq => ?_⟩
    rw [hp.primeFactors, Finset.mem_singleton] at hq
    rwa [hq]
  split
  · rw [hp.primeFactors, Finset.card_singleton, Nat.sub_self, pow_zero]
  · rename_i hneg
    exact (hneg hcond).elim

/-- If `n` has any non-splitting (inert) prime factor, `splitFullCount S n = 0`. -/
theorem splitFullCount_eq_zero_of_inert {S : ℕ → Prop} [DecidablePred S] {n p : ℕ}
    (hp : p ∈ n.primeFactors) (hnot : ¬ S p) : splitFullCount S n = 0 := by
  unfold splitFullCount
  split
  · rename_i hpos
    exact (hnot (hpos.2 p hp)).elim
  · rfl

/-- **Exact Coprime Multiplicative Norm-Composition Law (All 4 Rails Simultaneously):**
for any rail-splitting predicate `S` and any coprime `1 < d`, `1 < e`:
  `splitFullCount S (d * e) = 2 * splitFullCount S d * splitFullCount S e`. -/
theorem splitFullCount_mul_coprime (S : ℕ → Prop) [DecidablePred S] {d e : ℕ}
    (hd : 1 < d) (he : 1 < e) (hcop : d.Coprime e) :
    splitFullCount S (d * e) = 2 * splitFullCount S d * splitFullCount S e := by
  have hd0 : d ≠ 0 := by linarith
  have he0 : e ≠ 0 := by linarith
  have hde1 : 1 < d * e := by nlinarith
  have hpf_union : (d * e).primeFactors = d.primeFactors ∪ e.primeFactors :=
    Nat.primeFactors_mul hd0 he0
  have hdisj : Disjoint d.primeFactors e.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpd hpe
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpd
    have h1 : p ∣ d := Nat.dvd_of_mem_primeFactors hpd
    have h2 : p ∣ e := Nat.dvd_of_mem_primeFactors hpe
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  have hall_iff :
      (∀ p ∈ (d * e).primeFactors, S p) ↔
        ((∀ p ∈ d.primeFactors, S p) ∧ (∀ p ∈ e.primeFactors, S p)) := by
    rw [hpf_union]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
             fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨h1, h2⟩ p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact h1 p hp
      · exact h2 p hp
  by_cases hSd : ∀ p ∈ d.primeFactors, S p
  · by_cases hSe : ∀ p ∈ e.primeFactors, S p
    · have hSde : ∀ p ∈ (d * e).primeFactors, S p := hall_iff.mpr ⟨hSd, hSe⟩
      unfold splitFullCount
      have hcd : 1 < d ∧ ∀ p ∈ d.primeFactors, S p := ⟨hd, hSd⟩
      have hce : 1 < e ∧ ∀ p ∈ e.primeFactors, S p := ⟨he, hSe⟩
      have hcde : 1 < d * e ∧ ∀ p ∈ (d * e).primeFactors, S p := ⟨hde1, hSde⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcde), ite_eq_left_of_eq_true _ _ (eq_true hcd),
        ite_eq_left_of_eq_true _ _ (eq_true hce)]
      have hcard_d : 1 ≤ d.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hd)
      have hcard_e : 1 ≤ e.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr he)
      rw [hpf_union, Finset.card_union_of_disjoint hdisj]
      have hexp :
          d.primeFactors.card + e.primeFactors.card - 1 =
            1 + (d.primeFactors.card - 1) + (e.primeFactors.card - 1) := by
        have h1 := Nat.sub_add_cancel hcard_d
        have h2 := Nat.sub_add_cancel hcard_e
        have h3 := Nat.sub_add_cancel (show 1 ≤ d.primeFactors.card + e.primeFactors.card by linarith)
        linarith
      rw [hexp, pow_add, pow_add, pow_one]
    · have hnot : ¬ (1 < d * e ∧ ∀ p ∈ (d * e).primeFactors, S p) :=
        fun h => hSe (hall_iff.mp h.2).2
      have hnot_e : ¬ (1 < e ∧ ∀ p ∈ e.primeFactors, S p) := fun h => hSe h.2
      unfold splitFullCount
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_right_of_eq_false _ _ (eq_false hnot_e), mul_zero]
  · have hnot : ¬ (1 < d * e ∧ ∀ p ∈ (d * e).primeFactors, S p) :=
      fun h => hSd (hall_iff.mp h.2).1
    have hnot_d : ¬ (1 < d ∧ ∀ p ∈ d.primeFactors, S p) := fun h => hSd h.2
    unfold splitFullCount
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_right_of_eq_false _ _ (eq_false hnot_d), mul_zero,
      zero_mul]

-- ============================================================================
-- Section 3: Exact Squarefree Bilinear Divisor-Sum Identity
-- ============================================================================

/-- Proper divisors of `x` in any range `(b, N]` (`1 < d` and `d < x`). -/
def properDivsIn (b N x : ℕ) : Finset ℕ :=
  x.divisors.filter (fun d => b < d ∧ d ≤ N ∧ d < x)

/-- **Exact Squarefree Bilinear Divisor-Weight Identity:**
for every squarefree `x` (`1 < x`) and any divisor band `(b, N]` (`1 ≤ b`), weighting each
proper divisor `d ∈ properDivsIn b N x` by `splitFullCount S x` equals the bilinear sum
`∑ d ∈ properDivsIn b N x, 2 * splitFullCount S d * splitFullCount S (x / d)`! -/
theorem splitFullCount_mul_properDivsIn_eq_bilinear (S : ℕ → Prop) [DecidablePred S]
    {b N x : ℕ} (hb : 1 ≤ b) (hsqf : Squarefree x) :
    splitFullCount S x * (properDivsIn b N x).card =
      ∑ d ∈ properDivsIn b N x, 2 * splitFullCount S d * splitFullCount S (x / d) := by
  have hconst : splitFullCount S x * (properDivsIn b N x).card =
      ∑ _d ∈ properDivsIn b N x, splitFullCount S x := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hconst]
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold properDivsIn at hd
  obtain ⟨hd_div, hbd, _, hdx⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd_div
  have hd1 : 1 < d := by linarith
  set e := x / d
  have hmul : d * e = x := Nat.mul_div_cancel' hdvd
  have he1 : 1 < e := by
    by_contra hle
    have h01 : e ≤ 1 := Nat.le_of_not_lt hle
    have hprod_le : d * e ≤ d * 1 := Nat.mul_le_mul_left d h01
    rw [hmul, mul_one] at hprod_le
    linarith
  have hcop : d.Coprime e := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hpd : Nat.minFac (Nat.gcd d e) ∣ d :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d e)
    have hpe : Nat.minFac (Nat.gcd d e) ∣ e :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d e)
    have hpsq : Nat.minFac (Nat.gcd d e) * Nat.minFac (Nat.gcd d e) ∣ x := by
      rw [← hmul]
      exact mul_dvd_mul hpd hpe
    exact hp.not_isUnit (hsqf _ hpsq)
  have hspec := splitFullCount_mul_coprime S hd1 he1 hcop
  rwa [hmul] at hspec

end ExactFlickerTheorem.Research.LemniscateOuroboros
