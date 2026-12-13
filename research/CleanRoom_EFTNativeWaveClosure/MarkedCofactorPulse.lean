module

public import OwnerIntervalLift
public import SuccessorBankWeight

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Distinct sources c above the mark floor with a single strike on K*u. -/
def singlePrimeMarks (K u C : ℕ) : Finset ℕ :=
  u.primeFactors.filter (fun c => C < c ∧ ¬ c ∣ K*(u/c))

theorem single_mark_depth_one {K u C c : ℕ} (h : c ∈ u.primeFactors) :
    c ∈ singlePrimeMarks K u C ↔ C < c ∧ ¬ c*c ∣ K*u := by
  have hp := Nat.mem_primeFactors.mp h
  have hx : K*u = c * (K*(u/c)) := by
    rw [mul_left_comm c K, Nat.mul_div_cancel' hp.2.1]
  rw [singlePrimeMarks, Finset.mem_filter, and_iff_right h, hx,
    Nat.mul_dvd_mul_iff_left hp.1.pos]

/-- The low interval and residual both depend on a single shift d.
Use d = 0 for an unsupported mark and d = A for a fully carried mark. -/
def markedLow (z A d : ℕ) : ℚ := vaughanLow z A - vaughanLow z d

def markedHigh (z A d : ℕ) : ℚ := vaughanHigh z A + vaughanLow z d

theorem marked_source_cancellation {u c : ℕ} (hc : c ∈ u.primeFactors) (A d : ℕ) :
    markedLow (u/c) A d + markedHigh (u/c) A d = if u = c then 1 else 0 := by
  obtain ⟨hp,hd,hu⟩ := Nat.mem_primeFactors.mp hc
  have hz := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hd) hp.pos
  have ht : u/c = 1 ↔ u = c := by
    constructor
    · intro h
      simpa [h] using (Nat.mul_div_cancel' hd).symm
    · intro h
      exact h.symm ▸ Nat.div_self hp.pos
  unfold markedLow markedHigh
  have h := vaughan_all_rank_transfer hz A
  simp only [ht] at h
  linarith only [h]

/-- Physical owner marks detect exactly one terminal prime after summing
both pieces with the same coefficient. No squarefree condition on u. -/
theorem marked_terminal_prime_read {K u C : ℕ} (hK : 0 < K) (hC : C < u)
    (hsep : ∀ p ∈ K.primeFactors, p < u) (w : ℕ → ℚ) (A : ℕ) (d : ℕ → ℕ) :
    (∑ c ∈ singlePrimeMarks K u C, w c * markedLow (u/c) A (d c)) +
    (∑ c ∈ singlePrimeMarks K u C, w c * markedHigh (u/c) A (d c)) =
    if u.Prime then w u else 0 := by
  rw [← Finset.sum_add_distrib]
  by_cases hp : u.Prime
  · have hn : ¬ u ∣ K := by
      intro h
      exact (lt_irrefl u) (hsep u (Nat.mem_primeFactors.mpr ⟨hp,h,hK.ne'⟩))
    have hs : singlePrimeMarks K u C = {u} := by
      simp [singlePrimeMarks, hp.primeFactors, hC, Nat.div_self hp.pos, hn]
    rw [ite_eq_left hp, hs, Finset.sum_singleton, ← mul_add,
      marked_source_cancellation (show u ∈ u.primeFactors by rw [hp.primeFactors]; simp),
      ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hm : c ∈ u.primeFactors := (Finset.mem_filter.mp hc).1
    have hne : u ≠ c := by
      intro he
      exact hp (he.symm ▸ (Nat.mem_primeFactors.mp hm).1)
    rw [← mul_add, marked_source_cancellation hm, ite_eq_right hne, mul_zero]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
