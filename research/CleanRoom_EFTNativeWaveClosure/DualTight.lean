module

public import DualSkipped

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem dual_layer_fine {T : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ t ∈ T.powerset,0 ≤ f (rayProduct t)) :
    (T.card.factorial:ℚ)*(shadowDivisorWeight T f+dualOddCredit T f) ≤
    (dualPeak T.card:ℚ)*(dualChains T f-dualOddChains T f) := by
  unfold dualChains dualOddChains dualOddCredit shadowDivisorWeight
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rcases Nat.even_or_odd t.card with he|ho
  · rw [he.neg_one_pow,ite_eq_left he,ite_eq_left he,one_mul,add_zero,sub_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (dual_level he (Finset.card_le_card (Finset.mem_powerset.mp ht))) (hf t ht)
  have nh := Nat.not_even_iff_odd.mpr ho
  rw [ho.neg_one_pow,ite_eq_right nh,ite_eq_right nh,neg_one_mul,rayProduct,
    neg_add_cancel,mul_zero,sub_self,mul_zero]

theorem dual_tight {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r)
    {T : Finset ℕ} (hm : ∀ p ∈ T,r ≤ p) :
    let f := dualBond N q r
    (T.card.factorial:ℚ)*(shadowDivisorWeight T f+dualOddCredit T f) ≤
      (dualPeak T.card:ℚ)*((T.card.factorial:ℚ)*slotBond N q 1 - dualSkip N q r T -
        dualOddChains T f) := by
  intro f
  have he := dual_layer_fine (T:=T) (f:=f) fun t ht =>
    (dual_bond_sides hn hq hr (Finset.prod_pos fun _ hv =>
      hr.trans_le (hm _ (Finset.mem_powerset.mp ht hv)))).1
  exact he.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_sub_iff_add_le.mpr (dual_chain_skip hn hq hr hm)) le_rfl) (Nat.cast_nonneg _))

theorem dual_odd_nonneg {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r)
    {T : Finset ℕ} (hm : ∀ p ∈ T,r ≤ p) :
    0 ≤ dualOddCredit T (dualBond N q r) := by
  unfold dualOddCredit
  refine Finset.sum_nonneg fun t ht => ?_
  split
  · exact le_rfl
  exact (dual_bond_sides hn hq hr (Finset.prod_pos fun _ hv =>
    hr.trans_le (hm _ (Finset.mem_powerset.mp ht hv)))).1

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
