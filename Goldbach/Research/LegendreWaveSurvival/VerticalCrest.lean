import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Mathlib.Data.Nat.Choose.Factorization

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Finset

/-- Numerator and denominator of the period-30 factorial projection. -/
def crestTop (x : ℕ) := x.factorial * (x / 30).factorial
def crestBase (x : ℕ) := (x / 2).factorial * (x / 3).factorial * (x / 5).factorial
def crestValue (x : ℕ) := crestTop x / crestBase x

theorem crestTop_pos (x : ℕ) : 0 < crestTop x :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem crestBase_pos (x : ℕ) : 0 < crestBase x :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

/-- Newton tower census, using one common height for all five quotients. -/
theorem crest_depth_diff (x : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    ((crestTop x).factorization p : ℤ) - (crestBase x).factorization p =
    ∑ e ∈ Ico 1 (Nat.log p x + 1), crest30 (x / p^e) := by
  have h (d : ℕ) : (((x/d).factorial).factorization p : ℤ) =
      ∑ e ∈ Ico 1 (Nat.log p x + 1), ((x / p^e / d : ℕ) : ℤ) := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self x d))),
      Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d]
  have hx : (x.factorial.factorization p : ℤ) =
      ∑ e ∈ Ico 1 (Nat.log p x + 1), ((x / p^e : ℕ) : ℤ) := by
    simpa using h 1
  unfold crestTop crestBase
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply,Nat.cast_add,h,hx,crest30,sum_sub_distrib,sum_add_distrib]
  ring

theorem crest_integral (x : ℕ) : crestBase x ∣ crestTop x := by
  rw [← Nat.factorization_le_iff_dvd (crestBase_pos x).ne' (crestTop_pos x).ne', Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · apply Nat.cast_le (α := ℤ) |>.mp
    rw [← sub_nonneg,crest_depth_diff x hp]
    exact sum_nonneg fun e _ => by rcases crest_values (x / p^e) with h|h <;> simp [h]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem crest_eq (x : ℕ) : crestBase x * crestValue x = crestTop x :=
  Nat.mul_div_cancel' (crest_integral x)

theorem crest_pos (x : ℕ) : 0 < crestValue x :=
  Nat.pos_of_ne_zero fun h => (crestTop_pos x).ne' (by rw [← crest_eq,h,mul_zero])

theorem crest_height (x : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    ((crestValue x).factorization p : ℤ) =
      ∑ e ∈ Ico 1 (Nat.log p x + 1), crest30 (x / p^e) := by
  have he := crest_depth_diff x hp
  rw [← crest_eq,Nat.factorization_mul (crestBase_pos x).ne' (crest_pos x).ne',
      Finsupp.add_apply,Nat.cast_add,add_sub_cancel_left] at he
  exact he

theorem crest_height_cap (x : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (crestValue x).factorization p ≤ Nat.log p x := by
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [crest_height x hp]
  calc
    _ ≤ ∑ _e ∈ Ico 1 (Nat.log p x + 1), (1:ℤ) :=
      sum_le_sum fun e _ => by rcases crest_values (x/p^e) with h|h <;> simp [h]
    _ = _ := by simp

theorem crest_single_rung {x p : ℕ} (hp : Nat.Prime p) (hx : x < p*p) :
    ((crestValue x).factorization p : ℤ) = crest30 (x/p) := by
  rw [crest_height x hp]
  rcases lt_or_ge x p with h|h
  · rw [Nat.log_of_lt h, Nat.div_eq_of_lt h]
    norm_num [crest30]
  · rw [Nat.log_eq_one_iff.mpr ⟨hx,hp.one_lt,h⟩]
    simp

/-- In a dead interval no first-power source above Y/7 can grow.
The quotient six has a downward edge, so the strict threshold is seven. -/
theorem dead_crest_lock {X Y p : ℕ} (hxy : X ≤ Y) (hp : Nat.Prime p)
    (hcut : Y / 7 < p) (hs : Y < p*p)
    (dead : ∀ r, X < r → r ≤ Y → ¬ Nat.Prime r) :
    (crestValue Y).factorization p ≤ (crestValue X).factorization p := by
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [crest_single_rung hp hs,crest_single_rung hp (hxy.trans_lt hs)]
  rcases lt_or_ge Y p with h|h
  · rw [Nat.div_eq_of_lt h,Nat.div_eq_of_lt (hxy.trans_lt h)]
  have hl := le_of_not_gt fun e => dead _ e h hp
  rcases lt_or_ge (Y / 6) p with hg|hg
  · exact (crest_middle_vanishes hp.pos hxy hg hl).le
  have hu : Y/p = 6 := by
    have a := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hg
    have b := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 7)).mp hcut
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by linarith))) ((Nat.le_div_iff_mul_le hp.pos).mpr (by linarith))
  rw [hu]
  rcases crest_values (X/p) with h|h <;> rw [h] <;> norm_num [crest30]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
