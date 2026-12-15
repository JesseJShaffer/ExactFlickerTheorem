import ColumnSupport
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def axisSlots (N A L : ℕ) := ∑ i ∈ range L, N/(A+i+1)

theorem axis_budget_step {A N H : ℕ} (ha : H ≤ A) (hn : 2*A ≤ N) :
    H*N ≤ 4*axisSlots N A H*A := by
  have h (i : ℕ) (hi : i ∈ range H) : N ≤ 4*(N/(A+i+1))*A := by
    have hh : A+i+1 ≤ 2*A := by linarith [mem_range.mp hi]
    have ht : 1 ≤ N/(A+i+1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa using hh.trans hn)
    have he : N < (N/(A+i+1)+1)*(A+i+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
    exact he.le.trans ((Nat.mul_le_mul (by linarith : N/(A+i+1)+1 ≤ 2*(N/(A+i+1))) hh).trans
      (le_of_eq (by ring)))
  have he := sum_le_sum h
  simpa only [sum_const,card_range,smul_eq_mul,←sum_mul,←mul_sum,axisSlots] using he

theorem axis_slots_add (N A H L : ℕ) :
    axisSlots N A (H+L) = axisSlots N A H + axisSlots N (A+H) L := by
  simp only [axisSlots,sum_range_add,add_assoc]

theorem axis_slots_total (N A L : ℕ) :
    axisSlots N A L ≤ (Nat.log 2 N+2)*N := by
  let B := 2^(Nat.log 2 N+1)
  have hh : N < B := Nat.lt_pow_succ_log_self (by norm_num : 1<2) N
  have h (i : ℕ) : N/(A+i+1) ≤ if i ∈ range B then N/(i+1) else 0 := by
    split
    · exact Nat.div_le_div_left (by linarith) (by positivity)
    next he =>
      apply (Nat.div_eq_of_lt _).le
      have hi : B ≤ i := le_of_not_gt (fun hg => he (mem_range.mpr hg))
      linarith
  apply (sum_le_sum (fun i (_ : i ∈ range L) => h i)).trans
  rw [←sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (show ((range L).filter (· ∈ range B)) ⊆ range B
    from fun _ h => (mem_filter.mp h).2) fun _ _ _ => Nat.zero_le _).trans (octave_charge _ _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
