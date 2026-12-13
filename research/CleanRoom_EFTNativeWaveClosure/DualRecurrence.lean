module

public import DualRuler

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Count each subset by the first prime added to it. -/
theorem dual_chain_step (T : Finset ℕ) (f : ℕ → ℚ) :
    dualChains T f = (T.card.factorial:ℚ)*f 1 +
      ∑ p ∈ T, dualChains (T.erase p) (fun d => f (p*d)) := by
  let F (t : Finset ℕ) := dualMultiplicity T.card t.card*f (rayProduct t)
  have h0 : (∅ : Finset ℕ) ∈ T.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hh : (∑ p ∈ T,dualChains (T.erase p) (fun d => f (p*d))) =
      ∑ t ∈ T.powerset.erase ∅, F t := by
    rw [Finset.sum_congr rfl fun p h => dual_lift_one h f,Finset.sum_comm,
      ← Finset.sum_erase_add _ _ h0]
    simp only [Finset.notMem_empty,ite_false,Finset.sum_const_zero,add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp ht
    have he := Finset.mem_powerset.mp h
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr he,Finset.sum_const,nsmul_eq_mul,
      ← mul_assoc,dual_multiplier (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))]
  rw [hh,add_comm]
  have he : F ∅=(T.card.factorial:ℚ)*f 1 := by simp [F,dualMultiplicity,rayProduct]
  rw [← he,Finset.sum_erase_add _ F h0]
  rfl

theorem dual_chain_start (T : Finset ℕ) :
    (∑ _p ∈ T, (↑((T.card-1).factorial):ℚ)) ≤ T.card.factorial := by
  rw [Finset.sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos T.card with h|h
  · simp [h]
  have hf := Nat.factorial_succ (T.card-1)
  rw [Nat.sub_add_cancel h] at hf
  rw [hf,Nat.cast_mul]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
