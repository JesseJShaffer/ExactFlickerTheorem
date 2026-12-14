module

public import Operations.ReciprocityRules.ReciprocityRules
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocalRules

@[expose] public section

theorem reciprocal_first_segment_active_divisor
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_lt : m < A.p_next * A.p_next) (hnp : ¬ Nat.Prime m) :
    ∃ d : ℕ, Nat.Prime d ∧ d ≤ A.p_curr ∧ d ∣ m := by
  set d := m.minFac
  have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
  have hd_dvd : d ∣ m := Nat.minFac_dvd m
  set k := m / d
  have hmul : d * k = m := Nat.mul_div_cancel' hd_dvd
  have hk2 : 2 ≤ k := by
    have hk1 : 1 ≤ k := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul
      linarith
    rcases eq_or_lt_of_le hk1 with h1 | hgt
    · exfalso
      rw [← h1, mul_one] at hmul
      exact hnp (hmul ▸ hd_pr)
    · exact Nat.succ_le_of_lt hgt
  have hd_le_k : d ≤ k := by
    have hkm_pr : Nat.Prime k.minFac := Nat.minFac_prime (by linarith)
    exact (Nat.minFac_le_of_dvd hkm_pr.two_le
      (by rw [← hmul]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) d)).trans
      (Nat.minFac_le (by linarith))
  have hdd_le : d * d ≤ m := (Nat.mul_le_mul_left d hd_le_k).trans hmul.le
  have hd_lt_next : d < A.p_next := by
    by_contra hge
    have hle := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
    linarith
  have hd_le_curr : d ≤ A.p_curr := by
    by_contra hgt
    exact A.h_adjacent d (Nat.lt_of_not_ge hgt) hd_lt_next hd_pr
  exact ⟨d, hd_pr, hd_le_curr, hd_dvd⟩

end

end ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocalRules
