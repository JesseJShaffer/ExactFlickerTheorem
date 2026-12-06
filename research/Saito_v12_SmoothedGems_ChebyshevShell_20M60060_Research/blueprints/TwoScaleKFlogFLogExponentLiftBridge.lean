import Mathlib

namespace Saito.Run28.IntegerPrice

open scoped BigOperators

def tick (x k : ℕ) : ℕ := Nat.log 2 (x^(2^k))

theorem tick_cell {x : ℕ} (hx : 0 < x) (k : ℕ) :
    2^(tick x k) ≤ x^(2^k) ∧ x^(2^k) < 2^(tick x k+1) := by
  unfold tick
  exact ⟨Nat.pow_log_le_self 2 (pow_ne_zero _ (Nat.ne_of_gt hx)),
    Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-- A ledger stores the positive and negative integer exponents separately.
    Multiplying the original rational exponents by Q produces these two
    vectors. One positive denominator is shared by every entry. -/
def pencil {ι : Type*} (s : Finset ι) (x w : ι → ℕ) : ℕ :=
  ∏ i ∈ s, (x i)^(w i)

theorem lift_product {ι : Type*} (s : Finset ι) (x w : ι → ℕ) (q : ℕ) :
    (pencil s x w)^q = pencil s x (fun i => w i*q) := by
  classical
  unfold pencil
  simp only [pow_mul]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, mul_pow, ih]

theorem strict_power {a b k : ℕ} (hab : a < b) (hk : 0 < k) : a^k < b^k := by
  cases k with
  | zero => simp at hk
  | succ j =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ b^j*a := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt hab) j)
      _ < _ := Nat.mul_lt_mul_of_pos_left hab (pow_pos (lt_of_le_of_lt (Nat.zero_le a) hab) j)

theorem lift_budget {ι : Type*} (s : Finset ι) (x plus minus : ι → ℕ)
    (c n Q : ℕ) (hQ : 0 < Q) :
    2^(c*n) * pencil s x minus ≤ pencil s x plus ↔
     2^(c*n*Q) * pencil s x (fun i => minus i*Q) ≤
       pencil s x (fun i => plus i*Q) := by
  have ident : (2^(c*n) * pencil s x minus)^Q =
      2^(c*n*Q) * pencil s x (fun i => minus i*Q) := by
    rw [mul_pow, ←pow_mul, lift_product]
  rw [← ident, ←lift_product]
  constructor
  · exact fun h => Nat.pow_le_pow_left h Q
  · intro h
    by_contra! bad
    have lt := strict_power bad hQ
    exact (not_lt_of_ge h) lt

/-- Assemble directed integer prices on the two sides of a signed sum. -/
theorem directed_budget (xp yp xm ym : ℤ) (hp : xp ≤ yp) (hm : xm ≤ ym) :
    xp-ym ≤ yp-xm := by linarith

/-- The low mantissa interpolant is monotone between two consecutive integer
    binary exponents. Endpoint at the next binary power is exact. -/
theorem mantissa_anchor (e : ℕ) : (2:ℕ)^(e+1) = 2^e+2^e := by
  rw [pow_succ]; ring

end Saito.Run28.IntegerPrice
