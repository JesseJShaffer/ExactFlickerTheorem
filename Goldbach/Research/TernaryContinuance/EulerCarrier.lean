import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith

/-! Integer Euler partial numerators and their strict finite remainder bracket. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

def eulerCarrier : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * eulerCarrier n + 1

private theorem factorial_ratio_succ {n m : ℕ} (h : n ≤ m) :
    (m + 1).factorial / n.factorial = (m + 1) * (m.factorial / n.factorial) := by
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial h)]

theorem eulerCarrier_sum (n : ℕ) :
    eulerCarrier n = ∑ k ∈ Finset.range (n + 1), n.factorial / k.factorial := by
  induction n with
  | zero => simp [eulerCarrier]
  | succ n ih =>
    rw [eulerCarrier, ih, Finset.mul_sum,
      Finset.sum_range_succ (fun k => (n + 1).factorial / k.factorial) (n + 1),
      Nat.div_self (Nat.factorial_pos _)]
    apply congrArg (· + 1)
    exact Finset.sum_congr rfl (fun k hk => (factorial_ratio_succ (Finset.mem_range_succ_iff.mp hk)).symm)

/-- Both sides are integer inequalities for every longer partial sum.
The lower bound keeps the first omitted term. -/
theorem euler_strict_bracket {n M : ℕ} (hm : n < M) :
    eulerCarrier n * (M.factorial / n.factorial) + M.factorial / (n + 1).factorial ≤ eulerCarrier M ∧
    n * eulerCarrier M < (n * eulerCarrier n + 1) * (M.factorial / n.factorial) := by
  induction M, hm using Nat.le_induction with
  | base =>
    rw [factorial_ratio_succ le_rfl, Nat.div_self (Nat.factorial_pos _), Nat.mul_one,
      Nat.div_self (Nat.factorial_pos _), eulerCarrier]
    constructor
    · rw [Nat.mul_comm (eulerCarrier n)]
    · nlinarith
  | succ m hnm ih =>
    rw [factorial_ratio_succ (Nat.le_trans (Nat.le_succ n) hnm), factorial_ratio_succ hnm, eulerCarrier]
    have hlow := Nat.mul_le_mul_left (m + 1) ih.1
    have hupp := Nat.mul_le_mul_left (m + 1) (Nat.succ_le_of_lt ih.2)
    constructor <;> nlinarith only [hlow, hupp, hnm]

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
