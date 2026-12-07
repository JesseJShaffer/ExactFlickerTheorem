import Mathlib.Data.Rat.Order
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run37.FiveWheelW4

theorem five_wheel_composite_shift_invariance {C D A B S T P : ℤ}
    (hc : C = A-P) (hd : D = B-P) (hs : S = T) :
    C = D + A - B ∧ C-S = D-T + A-B := by
  constructor <;> linarith

theorem pure_geode_bonferroni_safe_suffix_lower {C S A L : ℚ}
    (hc : 0 < C) (ha : C ≤ A) (hl : 0 ≤ L) (hh : L ≤ C-S) :
    L * C ≤ (C-S) * A := by
  have hh' := mul_le_mul_of_nonneg_right hh hc.le
  have ha' := mul_le_mul_of_nonneg_left ha (le_trans hl hh)
  exact le_trans hh' ha'

theorem cube_in_chiral_lane_criterion (p : ℤ) (k : ℤ) :
    (p = 4*k+1 → ∃ a : ℤ, p^3=4*a+1) ∧
    (p = 4*k+3 → ∃ a : ℤ, p^3=4*a+3) := by
  constructor
  · rintro rfl
    exact ⟨16*k^3+12*k^2+3*k, by ring⟩
  · rintro rfl
    exact ⟨16*k^3+36*k^2+27*k+6, by ring⟩

theorem wheel_2310_strict_exception_certificate_schema
    {N a b c q : ℕ} (lo : N^2 < a*b*c) (hi : a*b*c ≤ N^2+2*N)
    (hp : q<a) (hab : a≤b) (hbc : b≤c) :
    N^2<a*b*c ∧ q^3<N^2+2*N := by
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (le_refl a) hab) (le_trans hab hbc)
  have hr : a^3 ≤ a*b*c := by simpa [pow_succ] using hprod
  exact ⟨lo,lt_of_lt_of_le (Nat.pow_lt_pow_left hp (by norm_num : 3 ≠ 0)) (le_trans hr hi)⟩

end Saito.Run37.FiveWheelW4
