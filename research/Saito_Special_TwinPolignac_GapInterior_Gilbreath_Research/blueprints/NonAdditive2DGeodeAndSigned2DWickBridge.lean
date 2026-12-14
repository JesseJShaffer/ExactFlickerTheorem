import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Saito.TwinPolignac.Geode2D

theorem p3_2d_opt_nonpos (a b : ℕ) (h : ¬ (a=0 ∧ b=0)) :
    (4-((a:ℤ)+b))*((1-((a:ℤ)+b))*(5-((a:ℤ)+b))+2*a*b) ≤ 0 := by
  by_cases hl : 5 ≤ a+b
  · have hc : (5:ℤ) ≤ (a:ℤ)+b := by exact_mod_cast hl
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    apply add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    positivity
  · have ha : a ≤ 4 := by linarith
    have hb : b ≤ 4 := by linarith
    interval_cases a <;> interval_cases b <;> norm_num at *

theorem p5_2d_diag_tail_ineq (a b : ℕ) (h : 6 ≤ a+b) :
    10*(a:ℤ)*(a-1:ℤ)*(b:ℤ)*(b-1:ℤ) ≤
    3*((a:ℤ)+b-1)*(a+b-2:ℤ)*(a+b-3:ℤ)*(a+b-4:ℤ) := by
  let r : ℤ := (a:ℤ)+b
  have hr : 6 ≤ r := by
    change (6 : ℤ) ≤ (a : ℤ) + (b : ℤ)
    exact_mod_cast h
  change 10*(a:ℤ)*(a-1:ℤ)*(b:ℤ)*(b-1:ℤ) ≤ 3*(r-1)*(r-2)*(r-3)*(r-4)
  have rhs : 0 ≤ 3*(r-1)*(r-2)*(r-3)*(r-4) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (by linarith)) (by linarith)) (by linarith)
  by_cases ha : a=0
  · simpa [ha] using rhs
  by_cases hb : b=0
  · simpa [hb] using rhs
  have ha' : (1:ℤ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  have hb' : (1:ℤ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
  have h₁ : 4*(a:ℤ)*b ≤ r^2 := by dsimp [r]; nlinarith [sq_nonneg ((a:ℤ)-b)]
  have h₂ : 4*(a-1:ℤ)*(b-1:ℤ) ≤ (r-2)^2 := by dsimp [r]; nlinarith [sq_nonneg ((a:ℤ)-b)]
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg r)
  let t := r-6
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hp : 0 ≤ 38*t^4+472*t^3+1928*t^2+2592*t := by positivity
  dsimp [t] at hp
  nlinarith only [h₃,hp]

theorem f37_two_arm_residue_count (q d : ℕ) (hq : Nat.Prime q) :
    let neg := if d%q=0 then 0 else q-d%q
    ({0,neg} : Finset ℕ).card = if q ∣ d then 1 else 2 := by
  dsimp only
  by_cases h : d%q=0
  · simp [h,Nat.dvd_of_mod_eq_zero h]
  · have hn : ¬ q ∣ d := fun hq' => h (Nat.mod_eq_zero_of_dvd hq')
    have hp : 0 < q-d%q := Nat.sub_pos_of_lt (Nat.mod_lt _ hq.pos)
    simp [h,hn,hp.ne,hp.ne']

end Saito.TwinPolignac.Geode2D
