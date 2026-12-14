import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Saito.Run32.Biquadratic

theorem character_factor (c : ℤ) (h : c = -1 ∨ c = 0 ∨ c = 1) :
    0 ≤ 1+c := by
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem product_nonnegative (c d : ℤ)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    0 ≤ (1+c)*(1+d) :=
  mul_nonneg (character_factor c hc) (character_factor d hd)

theorem two_real_pairs (p q rest prefix tail arch : ℚ)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : 2*p + 2*q + rest + prefix + tail = arch)
    (crossed : arch-prefix < 2*p+2*q) : False := by
  linarith

theorem repulsion_box (p q pLow qLow cap : ℚ)
    (hp : pLow ≤ p) (hq : qLow ≤ q) (box : cap < 2*pLow+2*qLow) :
    cap < 2*p+2*q := by linarith

end Saito.Run32.Biquadratic
