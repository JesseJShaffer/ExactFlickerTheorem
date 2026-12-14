module

public import DualEvenProducts

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def dualSkip (N q r : ℕ) (T : Finset ℕ) : ℚ :=
  ∑ p ∈ T, (↑((T.card-1).factorial):ℚ)*(slotBond N q r-slotBond N q p)

theorem dual_skip_nonneg {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r)
    {T : Finset ℕ} (hm : ∀ p ∈ T,r ≤ p) :
    0 ≤ dualSkip N q r T :=
  Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (dual_stride hn hq hr (hm p hp)))

theorem dual_chain_skip {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r)
    {T : Finset ℕ} (hm : ∀ p ∈ T,r ≤ p) :
    dualChains T (dualBond N q r) + dualSkip N q r T ≤
      (T.card.factorial:ℚ)*slotBond N q 1 := by
  rw [dual_chain_step,dualSkip,add_assoc,← Finset.sum_add_distrib]
  have he := mul_le_mul_of_nonneg_right (dual_chain_start T) (dual_bond_pos hn hq hr)
  rw [Finset.sum_mul] at he
  have hh : (∑ p ∈ T, (dualChains (T.erase p) (fun d => dualBond N q r (p*d)) +
      (↑((T.card-1).factorial):ℚ)*(slotBond N q r-slotBond N q p))) ≤
        (T.card.factorial:ℚ)*slotBond N q r := by
    refine le_trans (Finset.sum_le_sum ?_) he
    intro p hp
    have hs := dual_chain_bound hn hq hr (T.erase p)
      (fun t ht => hm t (Finset.mem_of_mem_erase ht)) (hr.trans_le (hm p hp))
    rw [Finset.card_erase_of_mem hp] at hs
    linarith only [hs]
  rw [dualBond,mul_one,mul_sub]
  linarith only [hh]

def dualOddChains (T : Finset ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ t ∈ T.powerset, if Even t.card then 0
    else dualMultiplicity T.card t.card*f (rayProduct t)

theorem dual_chain_odd_pos {T : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ t ∈ T.powerset,0 ≤ f (rayProduct t)) : 0 ≤ dualOddChains T f := by
  unfold dualOddChains
  refine Finset.sum_nonneg fun t ht => ?_
  split
  · exact le_rfl
  exact mul_nonneg (by unfold dualMultiplicity; positivity) (hf t ht)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
