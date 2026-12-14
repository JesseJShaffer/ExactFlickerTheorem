module

public import PhaseFourKorialEliminatorAndSavingsBank

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The six raw quotient signs cancel over every complete physical `6q`
address tile. Non-hit addresses contribute zero; the owner mask is absent. -/
theorem physical_complete_six_q_raw_zero (f : ℕ → ℤ)
    (hperiod : ∀ j, f (j+6) = f j)
    (hzero : ∑ j ∈ Finset.range 6, f j = 0)
    (q T : ℕ) (hq : 0 < q) :
    (∑ x ∈ Finset.Ico (6*q*T) (6*q*(T+1)),
      if q ∣ x then f (x/q) else 0) = 0 := by
  classical
  rw [← Finset.sum_filter]
  have bij :
      (∑ k ∈ Finset.Ico (6*T) (6*(T+1)), f k) =
        ∑ x ∈ (Finset.Ico (6*q*T) (6*q*(T+1))).filter (q ∣ ·), f (x/q) := by
    refine Finset.sum_bij (fun k _ => q*k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_Ico.mpr
        constructor <;> nlinarith [Nat.mul_le_mul_left q hk'.1,
          (Nat.mul_lt_mul_left hq).mpr hk'.2]
      · exact dvd_mul_right q k
    · intro k hk l hl eq
      exact Nat.eq_of_mul_eq_mul_left hq eq
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine ⟨x/q, ?_, ?_⟩
      · apply Finset.mem_Ico.mpr
        have hbound := Finset.mem_Ico.mp hx'.1
        have heq : q*(x/q)=x := by
          simpa [Nat.mul_comm] using Nat.div_mul_cancel hx'.2
        constructor <;> nlinarith [hbound]
      · simpa [Nat.mul_comm] using Nat.div_mul_cancel hx'.2
    · intro k hk
      simp [Nat.mul_div_cancel_left _ hq]
  exact bij.symm.trans (raw_complete_six_phase_zero f hperiod hzero T)

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
