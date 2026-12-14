import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Saito.Run33.Pillar

/-- Count full wheels and then the translated remainder. -/
def periodCount (W : ℕ) (rails : Finset ℕ) (start len : ℕ) : ℕ :=
  (len/W)*rails.card +
    ((Finset.range (len%W)).filter (fun j => (start+j+1)%W ∈ rails)).card

theorem full_period (W start len : ℕ) (rails : Finset ℕ) (h : W ∣ len) :
    periodCount W rails start len = (len/W)*rails.card := by
  simp [periodCount, Nat.mod_eq_zero_of_dvd h]

theorem two_period (N : ℕ) :
    periodCount 2 {1} (N^2) (2*N) = (2*N/2)*1 := by
  rw [full_period _ _ _ _ (show 2 ∣ 2*N from ⟨N,rfl⟩)]
  simp

theorem six_period (N : ℕ) (h : 6 ∣ 2*N) :
    periodCount 6 {1,5} (N^2) (2*N) = (2*N/6)*2 := by
  rw [full_period _ _ _ _ h]
  norm_num

/-- Sum of admissible offsets for N=6*k+i on the two residue rails. -/
def sixOffset (k : ℚ) (i : Fin 6) : ℚ :=
  24*k^2 + (![0,8,20,24,32,44] i)*k + (![0,0,4,6,11,20] i)

theorem six_offset_bound (k : ℚ) (hk : 0 ≤ k) (i : Fin 6) :
    3*sixOffset k i ≤ 2*(6*k+(i.val:ℚ))^2+3*(6*k+(i.val:ℚ)) := by
  fin_cases i <;> norm_num [sixOffset] <;> nlinarith

theorem two_residual {N R U : ℚ} (hn : 0 < N)
    (hs : R < U/N^2) (hu : U ≤ N*(N+1)) :
    R < 1 + 1/N := by
  apply lt_of_lt_of_le hs
  rw [div_le_iff₀ (pow_pos hn 2)]
  field_simp [ne_of_gt hn] at *
  <;> nlinarith

theorem six_residual {N R U : ℚ} (hn : 0 < N)
    (hs : R < U/N^2) (hu : 3*U ≤ 2*N^2+3*N) :
    R < 2/3 + 1/N := by
  apply lt_of_lt_of_le hs
  rw [div_le_iff₀ (pow_pos hn 2)]
  field_simp [ne_of_gt hn] at *
  <;> nlinarith

theorem charge_positive {P G B R H C logL : ℚ}
    (positiveLog : 0 < logL) (r : 0 ≤ R)
    (eqn : P*logL+G = B+R) (cap : G ≤ C*H) (gap : C*H < B) : 0 < P := by
  by_contra! h
  have hprod := mul_nonpos_of_nonpos_of_nonneg h positiveLog.le
  linarith

end Saito.Run33.Pillar
