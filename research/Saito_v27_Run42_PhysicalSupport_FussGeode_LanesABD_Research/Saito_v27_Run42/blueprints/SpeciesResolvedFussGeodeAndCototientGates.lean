import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.Run42.SpeciesResolved

/-- A factor with a zero activation exponent becomes the multiplicative unit. -/
theorem multiplicative_switch (X : ℤ) (e : ℕ) (he : e = 0 ∨ e = 1) :
    X ^ e = 1 + (e : ℤ) * (X-1) := by
  rcases he with h | h
  · simp [h]
  · simp [h]

/-- One step of Horner reduction modulo the typed characteristic cubic. -/
theorem cubic_horner_step (s1 s2 s3 x a b c v : ℤ)
    (root : x^3 - s1*x^2 + s2*x - s3 = 0) :
    x*(a+b*x+c*x^2)+v = (v+c*s3)+(a-c*s2)*x+(b+c*s1)*x^2 := by
  calc
    x*(a+b*x+c*x^2)+v = (v+c*s3)+(a-c*s2)*x+(b+c*s1)*x^2 +
        c*(x^3-s1*x^2+s2*x-s3) := by ring
    _ = _ := by rw [root, mul_zero, add_zero]

/-- PrimeEX collapse has two ternary marks, not a binary and a ternary mark. -/
theorem primeex_cleared (a s c : ℚ) :
    a*(1-s*a^2) = 1+c*a^3 ↔ a = 1+(s+c)*a^3 := by
  constructor <;> intro h <;> nlinarith

/-- Rational inverse sign numerator after clearing a positive denominator. -/
theorem fuss_pincer_clear (w z : ℚ) (k : ℕ) :
    w-1-z*w^k = 0 ↔ w = 1+z*w^k := by constructor <;> intro h <;> linarith

/-- Signed quadratic Geode face; rank is a proper-source rank. -/
def A (r : ℕ) : ℤ := (r : ℤ)^2 - 4*(r : ℤ) + 3

def Q (r : ℕ) : ℤ := if r = 2 then 1 else 0

def void (r : ℕ) : ℤ := if r = 0 then 1 else 0

theorem rank_le_three_typed (r : ℕ) (h : r ≤ 3) : A r + Q r = 3*void r := by
  rcases r with _ | r
  · norm_num [A,Q,void]
  rcases r with _ | r
  · norm_num [A,Q,void]
  rcases r with _ | r
  · norm_num [A,Q,void]
  rcases r with _ | r
  · norm_num [A,Q,void]
  · exfalso; linarith

theorem bilateral_typed (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    (A a + Q a)*(A b + Q b) = 9*(void a*void b) := by
  rw [rank_le_three_typed a ha, rank_le_three_typed b hb]
  ring

theorem bilateral_cubic (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (1-(a : ℤ))*(1-(b : ℤ)) = void a * void b := by
  have f (r : ℕ) (h : r ≤ 1) : 1-(r : ℤ) = void r := by
    rcases r with _ | r
    · norm_num [void]
    rcases r with _ | r
    · norm_num [void]
    · exfalso; linarith
  rw [f a ha, f b hb]

/-- The polynomial rank exclusion receiver, using the least-factor power
    inequality and the native cofactor-to-cototient bound as producers. -/
theorem high_cototient_excludes_rank_m (p k m delta : ℕ) (hp : 0 < p)
    (hpower : p^(m+1) ≤ p*k) (hcof : k ≤ delta) :
    (p*k)^m ≤ delta^(m+1) := by
  have hpk : p^m ≤ k := by
    by_contra h
    have hlt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hp
    rw [← pow_succ'] at hlt
    exact (not_lt_of_ge hpower) hlt
  calc
    (p*k)^m = p^m*k^m := mul_pow p k m
    _ ≤ k*k^m := Nat.mul_le_mul_right _ hpk
    _ = k^(m+1) := (pow_succ' k m).symm
    _ ≤ delta^(m+1) := Nat.pow_le_pow_left hcof _

/-- Three shifted product signatures determine the two remaining coefficients. -/
theorem triple_predecessor_successor (a b c : ℤ) :
    (a+1)*(b+1)*(c+1)+(a-1)*(b-1)*(c-1)-2*a*b*c = 2*(a+b+c) ∧
    (a+1)*(b+1)*(c+1)-(a-1)*(b-1)*(c-1)-2 = 2*(a*b+a*c+b*c) := by
  constructor <;> ring

end ExactFlickerTheorem.Research.Run42.SpeciesResolved
