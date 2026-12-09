module
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace SaitoV32.CayleyLambertHyperCatalanOMCAndPowerQRBridge
@[expose] public section

-- Denominator-cleared coordinate identities preserve both endpoint labels.
theorem sum_product_carrier (s p z : ℚ) :
    z ^ 2 - (s + p) * z + s * p = (z - s) * (z - p) := by ring

theorem cayley_lambert_crosswalk_cleared (s p : ℚ) :
    4 * (s * p) = (s + p) ^ 2 - (p - s) ^ 2 ∧
    (s + p) ^ 2 = s ^ 2 + p ^ 2 + 2 * s * p := by
  constructor
  · ring
  · ring

theorem lambert_root_numerator (s p : ℚ) :
    (s + p) ^ 2 * p ^ 2 - (s + p) ^ 3 * p + s * p * (s + p) ^ 2 = 0 := by ring

theorem rationalSlope_discriminant_transport (b c q u : ℤ) :
    (c * q + b * u) ^ 2 - 4 * b * c * (q * u) = (c * q - b * u) ^ 2 := by ring

theorem bc_source_negative_control : (2 : ℕ) ∣ 2 * 1 ∧ ¬ (2 : ℕ) ∣ 3 * 5 := by norm_num

theorem fuss_directional_numerator_recurrence (a b : ℤ) (k : ℕ) :
    a * b ^ (k + 2) = (a + b) * (a * b ^ (k + 1)) - (a * b) * (a * b ^ k) := by
  simp only [pow_succ]; ring

theorem cubic_receiver (s p : ℤ) :
    s * p ^ 2 + p * s ^ 2 = (s + p) * (s * p) ∧
    s * p ^ 2 - p * s ^ 2 = (p - s) * (s * p) := by
  constructor
  · ring
  · ring

-- This is the arithmetic receiver after the native valuation-of-sum law has been applied.
theorem valuation_split_receiver (a b v : ℕ) (hab : a ≤ b)
    (hv : a ≤ v) (hneq : a < b → v = a) : min v ((a + b) / 2) = a := by
  have ha : a ≤ (a + b) / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 (by linarith)
  rcases eq_or_lt_of_le hab with h | h
  · have hh : (a + b) / 2 = a := by
      rw [← h, show a + a = a * 2 + 0 by ring, Nat.mul_add_div (by norm_num : 0 < 2), Nat.zero_div, Nat.add_zero]
    rw [hh, min_eq_right hv]
  · rw [hneq h, min_eq_left ha]

theorem mod_25_spurious_root_guard : (10 * 10 + 75 : ℕ) % 25 = (20 * 10 : ℕ) % 25 ∧
    (10 : ℕ) % 25 ≠ 5 ∧ (10 : ℕ) % 25 ≠ 15 := by norm_num

theorem product_power_split_guard : (25 : ℕ) ∣ 5 * 15 ∧ ¬ (25 : ℕ) ∣ 5 ∧ ¬ (25 : ℕ) ∣ 15 := by norm_num

theorem power_qr_carry (d q r : ℕ) (hq : 0 < q) :
    (d * q + r) / q = d + r / q ∧ (d * q + r) % q = r % q := by
  constructor
  · rw [Nat.mul_add_div hq]
  · rw [Nat.mul_add_mod]

theorem power_qr_direct_of_lt (d q r : ℕ) (hq : 0 < q) (hr : r < q) :
    (d * q + r) / q = d ∧ (d * q + r) % q = r := by
  rw [(power_qr_carry d q r hq).1, (power_qr_carry d q r hq).2,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, add_zero]

theorem square_horizon_locks_remainder {n d q r : ℕ} (hd : 0 < d)
    (hn : n = d * q + r) (hr : r < d) (h : d * d ≤ n) : r < q := by
  have hdq : d ≤ q := by
    by_contra hh
    have hqd : q + 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge hh)
    have hmul := Nat.mul_le_mul_left d hqd
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [hn] at h
    linarith
  exact lt_of_lt_of_le hr hdq

theorem power_qr_negative_control : (63 : ℕ) / 8 = 7 ∧ 63 % 8 = 7 ∧ 63 / 7 = 9 ∧ 63 % 7 = 0 := by norm_num

theorem mod24_square_carry_cleared (t r p z : ℤ) (h : p ^ 2 = 24 * z + 1) :
    (24 * t + r) * p ^ 2 = 24 * (p ^ 2 * t + z * r) + r := by
  calc (24 * t + r) * p ^ 2 = 24 * (p ^ 2 * t) + r * p ^ 2 := by ring
    _ = 24 * (p ^ 2 * t + z * r) + r := by rw [h]; ring
end
end SaitoV32.CayleyLambertHyperCatalanOMCAndPowerQRBridge
