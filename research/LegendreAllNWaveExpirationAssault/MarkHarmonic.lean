import AddressTent
import CofactorPrefix
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem mark_start :
    (∑ i ∈ range 29, (levelMark i : ℚ) / (i+1 : ℚ)) ≤ -1/16 := by
  norm_num [sum_range_succ,levelMark,markStep,crest30]

theorem mark_harmonic {N : ℕ} (hn : 29 ≤ N) :
    (∑ i ∈ range N, (levelMark i : ℚ) / (i+1 : ℚ)) ≤ -1/16 := by
  have main : (∑ i ∈ range N, (levelMark i : ℚ) / (i+1 : ℚ)) ≤
      -1/16 + ((crest30 N : ℚ)-1)/N := by
    induction N, hn using Nat.le_induction with
    | base =>
      rw [show crest30 29 = 1 by norm_num [crest30]]
      simpa using mark_start
    | succ n hn ih =>
      have hp : (0:ℚ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 29) hn
      have hh : ((crest30 n : ℚ)-1)/n ≤ ((crest30 n : ℚ)-1)/(n+1) := by
        rw [div_le_div_iff₀ hp (by positivity)]
        rcases crest_values n with h|h <;> rw [h] <;> push_cast <;> linarith
      rw [sum_range_succ,levelMark,ite_eq_left (show 5 ≤ n by linarith),markStep]
      push_cast
      simp only [sub_div] at hh ih
      simp only [sub_div]
      linarith only [ih,hh]
  apply main.trans
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (by rcases crest_values N with h|h <;> norm_num [h]) (Nat.cast_nonneg _))


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
