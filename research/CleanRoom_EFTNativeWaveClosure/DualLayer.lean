module

public import DualChain

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def dualOddCredit (T : Finset ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ t ∈ T.powerset, if Even t.card then 0 else f (rayProduct t)

/-- The negative reads survive the estimate. Only even layers compete
for the common bound among all orders of the remaining labels. -/
theorem dual_layer_cap {T : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ t ∈ T.powerset,0 ≤ f (rayProduct t)) :
    (T.card.factorial:ℚ)*(shadowDivisorWeight T f+dualOddCredit T f) ≤
    (dualPeak T.card:ℚ)*dualChains T f := by
  unfold dualChains dualOddCredit shadowDivisorWeight
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have hh := hf t ht
  rcases Nat.even_or_odd t.card with he|ho
  · rw [he.neg_one_pow,ite_eq_left he,one_mul,add_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (dual_level he (Finset.card_le_card (Finset.mem_powerset.mp ht))) hh
  rw [ho.neg_one_pow,ite_eq_right (Nat.not_even_iff_odd.mpr ho),neg_one_mul,rayProduct,neg_add_cancel,mul_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (show 0 ≤ dualMultiplicity T.card t.card by unfold dualMultiplicity; positivity) hh)

theorem dual_peak_bound {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r)
    (T : Finset ℕ) (hmin : ∀ p ∈ T,r ≤ p) :
    shadowDivisorWeight T (dualBond N q r) + dualOddCredit T (dualBond N q r) ≤
      dualPeak T.card * slotBond N q 1 := by
  have hc := dual_chain_bound hn hq hr T hmin (show 0 < 1 by norm_num)
  simp only [one_mul] at hc
  have he := dual_layer_cap (T:=T) (f:=dualBond N q r) fun t ht =>
    (dual_bond_sides hn hq hr (Finset.prod_pos fun _ hv =>
      hr.trans_le (hmin _ (Finset.mem_powerset.mp ht hv)))).1
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.factorial_pos T.card :
    (0:ℚ)<T.card.factorial)
  exact he.trans ((mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq
    (mul_left_comm _ _ _))

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
