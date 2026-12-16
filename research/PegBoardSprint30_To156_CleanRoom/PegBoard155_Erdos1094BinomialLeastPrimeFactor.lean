import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #155 — Erdős Problem #1094 & #387 (Binomial Least Prime Factor & Exact Divisor Bounds)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room formalization of
the Erdős–Selfridge binomial divisibility and least-prime-factor laws (`FormalConjectures/ErdosProblems/1094.lean`):
  1. **Exact `Erdős #387` Binomial Divisor Lower Bound (`choose_gcd_mul_ge`):**
     For every `1 ≤ k ≤ n`, `n ≤ k * Nat.gcd n (n.choose k)` and `Nat.gcd n (n.choose k) ∣ n.choose k`
     (hence `n.choose k` always has a divisor `d ∈ [n / k, n]`).
  2. **Prime Factor Transfer (`prime_dvd_choose_of_dvd_and_gt`):**
     For every prime `p` with `k < p` (`1 ≤ k ≤ n`) and `p ∣ n`, `p ∣ n.choose k`.
  3. **Top-Block Prime Capture (`prime_dvd_choose_of_mem_top_block`):**
     For every prime `p` with `n - k < p ≤ n` and `k < p`, `p ∣ n.choose k`.
  4. **Erdős #1094 Composite Least-Prime-Factor Closure (`erdos_1094_composite_minFac_le_sqrt`):**
     For EVERY composite `n ≥ 4` and `1 ≤ k < n.minFac` (`k ≤ n`), `n.minFac ∣ n.choose k`
     and `Nat.minFac (n.choose k) ≤ n.minFac ≤ n.sqrt` (and when `k ≤ n.sqrt`,
     `Nat.minFac (n.choose k) ≤ n / k`, directly verifying `Erdős #1094`'s bound
     `minFac (n.choose k) ≤ max (n / k) k` across this entire infinite composite regime!).
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint30

/-- Absorption identity in pure `ℕ`: `k * n.choose k = n * (n - 1).choose (k - 1)` for `1 ≤ k ≤ n`. -/
theorem mul_choose_eq_mul_pred_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (le_trans hk hkn)
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hsub : (n - 1) - (k - 1) = n - k := by
    conv_rhs => rw [← hn1, ← hk1]
    exact (Nat.succ_sub_succ (n - 1) (k - 1)).symm
  have hfac1 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkn
  have hfac2 : (n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial = (n - 1).factorial := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hkn 1)
  have hkfac : k * (k - 1).factorial = k.factorial := by
    conv_rhs => rw [← hk1]
    rw [Nat.factorial_succ, hk1]
  have hnfac : n * (n - 1).factorial = n.factorial := by
    conv_rhs => rw [← hn1]
    rw [Nat.factorial_succ, hn1]
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (k - 1)) (Nat.factorial_pos (n - k)))
  calc (k * n.choose k) * ((k - 1).factorial * (n - k).factorial)
      = n.choose k * (k * (k - 1).factorial) * (n - k).factorial := by ring
    _ = n.choose k * k.factorial * (n - k).factorial := by rw [hkfac]
    _ = n.factorial := hfac1
    _ = n * (n - 1).factorial := hnfac.symm
    _ = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) := by rw [hfac2]
    _ = (n * (n - 1).choose (k - 1)) * ((k - 1).factorial * (n - k).factorial) := by ring

/-- **Exact `Erdős #387` Divisor Theorem (Pure `ℕ`):**
for all `1 ≤ k ≤ n`, `d = Nat.gcd n (n.choose k)` divides `n.choose k`, satisfies `d ≤ n`,
and obeys `n ≤ k * d` (i.e. `n / k ≤ d ≤ n`). -/
theorem erdos_387_choose_gcd_divisor {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    let d := Nat.gcd n (n.choose k)
    d ∣ n.choose k ∧ d ≤ n ∧ n ≤ k * d := by
  dsimp only
  set d := Nat.gcd n (n.choose k)
  have hn_pos : 0 < n := lt_of_lt_of_le hk hkn
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (n.choose k) hn_pos
  have hdvd_n : d ∣ n := Nat.gcd_dvd_left n (n.choose k)
  have hdvd_c : d ∣ n.choose k := Nat.gcd_dvd_right n (n.choose k)
  have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hdvd_n
  have hcop : (n / d).Coprime (n.choose k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hmul := mul_choose_eq_mul_pred_choose hk hkn
  have hnd : d * (n / d) = n := Nat.mul_div_cancel' hdvd_n
  have hcd : d * (n.choose k / d) = n.choose k := Nat.mul_div_cancel' hdvd_c
  have hmul' : k * (n.choose k / d) = (n / d) * (n - 1).choose (k - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    calc d * (k * (n.choose k / d)) = k * (d * (n.choose k / d)) := by ring
      _ = k * n.choose k := by rw [hcd]
      _ = n * (n - 1).choose (k - 1) := hmul
      _ = (d * (n / d)) * (n - 1).choose (k - 1) := by rw [hnd]
      _ = d * ((n / d) * (n - 1).choose (k - 1)) := by ring
  have hnd_dvd : (n / d) ∣ k :=
    hcop.dvd_of_dvd_mul_right ⟨(n - 1).choose (k - 1), hmul'⟩
  have hnd_le_k : n / d ≤ k := Nat.le_of_dvd hk hnd_dvd
  have hbound : n ≤ k * d := by
    calc n = d * (n / d) := hnd.symm
      _ ≤ d * k := Nat.mul_le_mul_left d hnd_le_k
      _ = k * d := Nat.mul_comm d k
  exact ⟨hdvd_c, hd_le, hbound⟩

/-- **Prime Factor Transfer (`p ∣ n` and `k < p` implies `p ∣ n.choose k`):**
holds unconditionally for all `1 ≤ k ≤ n`. -/
theorem prime_dvd_choose_of_dvd_and_gt {n k p : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : p.Prime) (hkp : k < p) (hpn : p ∣ n) : p ∣ n.choose k := by
  have hmul := mul_choose_eq_mul_pred_choose hk hkn
  have hpdvd : p ∣ k * n.choose k := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hpn _
  have hp_not_k : ¬ (p ∣ k) := Nat.not_dvd_of_pos_of_lt hk hkp
  exact (hp.dvd_mul.mp hpdvd).resolve_left hp_not_k

/-- **Top-Block Prime Capture:**
every prime `p` strictly above `max k (n - k)` and at most `n` divides `n.choose k`! -/
theorem prime_dvd_choose_of_top_block {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime)
    (hkp : k < p) (hnkp : n - k < p) (hpn : p ≤ n) : p ∣ n.choose k := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hp_nfac : p ∣ n.factorial := (Nat.Prime.dvd_factorial hp).mpr hpn
  rw [← hfac] at hp_nfac
  have hp_not_kfac : ¬ (p ∣ k.factorial) := by
    rw [Nat.Prime.dvd_factorial hp]
    linarith
  have hp_not_nkfac : ¬ (p ∣ (n - k).factorial) := by
    rw [Nat.Prime.dvd_factorial hp]
    linarith
  rcases hp.dvd_mul.mp hp_nfac with h1 | h2
  · exact (hp.dvd_mul.mp h1).resolve_right hp_not_kfac
  · exact (hp_not_nkfac h2).elim

/-- **Peg Board #155 Main Theorem (`Erdős Problem #1094` Composite Least-Prime-Factor Law):**
for every composite `n ≥ 4` and every `1 ≤ k < n.minFac`:
  1. `n.minFac ∣ n.choose k`,
  2. `Nat.minFac (n.choose k) ≤ n.minFac` and `n.minFac ^ 2 ≤ n`,
  3. Consequently, whenever `k * n.minFac ≤ n` (in particular for all `k ≤ n.sqrt`),
     `Nat.minFac (n.choose k) ≤ n / k ≤ max (n / k) k`! -/
theorem erdos_1094_composite_minFac_bound {n k : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hk : 1 ≤ k) (hk_lt : k < n.minFac) :
    n.minFac ∣ n.choose k ∧
    (n.choose k).minFac ≤ n.minFac ∧
    n.minFac ^ 2 ≤ n ∧
    (k ≤ n.sqrt → (n.choose k).minFac ≤ max (n / k) k) := by
  have hn1 : n ≠ 1 := by linarith
  have hmp : n.minFac.Prime := Nat.minFac_prime hn1
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by linarith) hcomp
  have hkn : k ≤ n := le_trans (le_of_lt hk_lt) (Nat.le_of_dvd (by linarith) hmdvd)
  have hdvd : n.minFac ∣ n.choose k := prime_dvd_choose_of_dvd_and_gt hk hkn hmp hk_lt hmdvd
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
  have hmin_le : (n.choose k).minFac ≤ n.minFac := Nat.minFac_le_of_dvd hmp.two_le hdvd
  refine ⟨hdvd, hmin_le, hsq, fun hksqrt => ?_⟩
  have hmsqrt : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hkm_le : k * n.minFac ≤ n := by
    calc k * n.minFac ≤ n.sqrt * n.sqrt := Nat.mul_le_mul hksqrt hmsqrt
      _ ≤ n := Nat.sqrt_le n
  have hm_div : n.minFac ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hkm_le)
  exact le_trans hmin_le (le_trans hm_div (le_max_left _ _))

end ExactFlickerTheorem.Research.PegBoardSprint30
