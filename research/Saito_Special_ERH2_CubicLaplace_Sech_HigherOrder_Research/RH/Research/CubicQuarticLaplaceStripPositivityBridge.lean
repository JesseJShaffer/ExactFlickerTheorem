import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Saito.Run34.Laplace

theorem cubic_strip (x t : ℚ) (hx : x^2 ≤ 1/4) :
    (t^2-3/4)^2 ≤ (1-x^2+t^2)^2-3*(2*x*t)^2 := by
  have h : 0 ≤ (1/4-x^2)*((1/4-x^2)+3/2+14*t^2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg t])
  nlinarith

theorem cubic_sign (x t : ℚ) (hx : x^2 ≤ 1/4) :
    0 ≤ (1-x^2+t^2)*((1-x^2+t^2)^2-3*(2*x*t)^2) := by
  exact mul_nonneg (by nlinarith [sq_nonneg t])
    (le_trans (sq_nonneg _) (cubic_strip x t hx))

theorem cubic_pole : 2*((8/3 : ℚ)/(1-(1/2)^2)^3) = 1024/81 := by
  norm_num

theorem quartic_edge (a : ℚ) :
    (4*a^2-1)^2-6*(4*a^2-1)+1 = 8*(2*a^4-4*a^2+1) := by ring

theorem sector_bound (a x t : ℚ) (ha : 1 < a^2) (hx : x^2 ≤ 1/4) :
    (4*a^2-1)*(2*x*t)^2 ≤ (a^2-x^2+t^2)^2 := by
  let b := a^2-1/4
  let s := 1/4-x^2
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have h : 0 ≤ (b-t^2)^2 + 2*(b+t^2)*s + s^2 + 16*b*s*t^2 := by
    have hbs := mul_nonneg (add_nonneg hb (sq_nonneg t)) hs
    have hbt := mul_nonneg (mul_nonneg hb hs) (sq_nonneg t)
    nlinarith [sq_nonneg (b-t^2), sq_nonneg s]
  dsimp [b,s] at h
  nlinarith

theorem quartic_numerator (a x t : ℚ) (ha : 1 < a^2)
    (hg : 0 ≤ 2*a^4-4*a^2+1) (hx : x^2 ≤ 1/4) :
    0 ≤ (a^2-x^2+t^2)^4 - 6*(a^2-x^2+t^2)^2*(2*x*t)^2 + (2*x*t)^4 := by
  let e := 4*a^2-1
  let b := (2*x*t)^2
  let r := (a^2-x^2+t^2)^2-e*b
  have hb : 0 ≤ b := sq_nonneg _
  have hr : 0 ≤ r := sub_nonneg.mpr (sector_bound a x t ha hx)
  have he : 0 ≤ e^2-6*e+1 := by dsimp [e]; rw [quartic_edge]; linarith
  have hp : 0 ≤ (e^2-6*e+1)*b^2 + (2*e-6)*b*r + r^2 :=
    add_nonneg (add_nonneg (mul_nonneg he (sq_nonneg b))
      (mul_nonneg (mul_nonneg (by dsimp [e]; linarith) hb) hr)) (sq_nonneg r)
  dsimp [e,b,r] at hp
  nlinarith

theorem cubic_coeff (a z : ℚ) :
    (a^2-z^2)^2 + (a^2+z^2)*(a^2-z^2) + (2/3)*a^2*(a^2+3*z^2)
      = (8/3)*a^4 := by ring

theorem quartic_coeff (a z : ℚ) :
    (a^2-z^2)^3 + (a^2+z^2)*(a^2-z^2)^2 +
      (4/5)*a^2*(a^2+3*z^2)*(a^2-z^2) + (2/5)*a^2*(a^4+6*a^2*z^2+z^4)
      = (16/5)*a^6 := by ring

theorem polynomial_mix (a u v m : ℚ) (hd : 0 < u^2+v^2) :
    (1-m)*(2*a^3)*(u^2-v^2)/(u^2+v^2)^2 +
      m*(8/3)*a^5*u*(u^2-3*v^2)/(u^2+v^2)^3 =
      (2/3)*a^3*(3*(1-m)*(u^4-v^4)+4*m*a^2*u*(u^2-3*v^2))/(u^2+v^2)^3 := by
  field_simp [ne_of_gt hd]
  <;> ring

theorem cone (a b m : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hh : m ≤ 1) :
    0 ≤ (1-m)*a+m*b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hh) ha) (mul_nonneg hm hb)

end Saito.Run34.Laplace
