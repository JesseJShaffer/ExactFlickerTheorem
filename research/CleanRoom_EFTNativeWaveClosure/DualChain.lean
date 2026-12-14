module

public import DualRecurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Along any ordering the next prime is at least r. Its left endpoint
therefore lies at or past the previous right endpoint. -/
theorem dual_chain_bound {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r)
    (T : Finset ℕ) (hmin : ∀ p ∈ T,r ≤ p) {s : ℕ} (hs : 0 < s) :
    dualChains T (fun d => dualBond N q r (s*d)) ≤
      (T.card.factorial:ℚ)*slotBond N q s := by
  induction T using Finset.strongInductionOn generalizing s with
  | _ T ih =>
    rw [dual_chain_step,mul_one]
    have h1 := dual_chain_start T
    have h2 := dual_bond_pos hn hq (Nat.mul_pos hr hs)
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    rw [Finset.sum_mul] at h3
    have hw : (∑ p ∈ T,dualChains (T.erase p) (fun d => dualBond N q r (s*(p*d)))) ≤
        (T.card.factorial:ℚ)*slotBond N q (r*s) := by
      refine le_trans (Finset.sum_le_sum ?_) h3
      intro p hp
      have hp' := hr.trans_le (hmin p hp)
      have hh := ih _ (Finset.erase_ssubset hp)
        (fun i hi => hmin i (Finset.mem_of_mem_erase hi)) (Nat.mul_pos hs hp')
      rw [Finset.card_erase_of_mem hp] at hh
      simp only [mul_assoc] at hh
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact dual_stride hn hq (Nat.mul_pos hr hs)
        (by rw [mul_comm s p]; exact Nat.mul_le_mul_right s (hmin p hp))
    rw [dualBond,mul_sub]
    linarith only [hw]

def dualPeak (n : ℕ) := ((Finset.range (n+1)).filter Even).sup (Nat.choose n)

theorem dual_level {i n : ℕ} (hi : Even i) (hn : i ≤ n) :
    (n.factorial:ℚ) ≤ (dualPeak n:ℚ)*dualMultiplicity n i := by
  have hh : Nat.choose n i ≤ dualPeak n :=
    Finset.le_sup (f:=Nat.choose n) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hi⟩)
  have he := Nat.choose_mul_factorial_mul_factorial hn
  unfold dualMultiplicity
  rw [← mul_assoc]
  exact_mod_cast he.symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
