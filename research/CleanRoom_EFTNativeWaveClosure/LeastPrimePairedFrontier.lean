module

public import FullProperSourceFold
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (smallOmega)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (korialPrimeProdNat korial_rough_smallOmega_le)

/-- Both members of a complementary divisor pair are read on the same
physical row. The sign belongs to the oriented first factor. -/
def pairedFrontierRead (A : Finset ℕ) (N : ℕ) : ℚ :=
  ∑ t ∈ A.powerset, (-1 : ℚ) ^ t.card *
    (if (∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ A \ t, p) ≤ N then 1 else 0)

theorem paired_frontier_complement (A : Finset ℕ) (N : ℕ) :
    pairedFrontierRead A N = (-1 : ℚ) ^ A.card * pairedFrontierRead A N := by
  unfold pairedFrontierRead
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun t _ => A \ t) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro t ht u hu h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)] using
        congrArg (fun v => A \ v) h
  · intro t ht
    exact ⟨A \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    have hcard : (A \ t).card + t.card = A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.sub_add_cancel (Finset.card_le_card hsub)]
    rw [Finset.sdiff_sdiff_eq_self hsub, ← hcard, pow_add]
    have hs : (-1 : ℚ) ^ t.card * (-1 : ℚ) ^ t.card = 1 := by
      rw [← mul_pow]
      norm_num
    by_cases h₁ : (∏ p ∈ t, p) ≤ N <;> by_cases h₂ : (∏ p ∈ A \ t, p) ≤ N <;>
      simp [h₁, h₂, mul_assoc, hs]

/-- Erasing the pivot source leaves a signed, two-factor read at the
sharp square cutoff. Complementary odd-rank cofactors cancel on the row. -/
theorem paired_frontier_eq_full_shadow {S : Finset ℕ} {q N : ℕ}
    (hq : q ∈ S) (hq1 : 1 ≤ q) (hA : (S.erase q).Nonempty)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    pairedFrontierRead (S.erase q) N = fullShadowLow S N := by
  rcases Nat.even_or_odd (S.erase q).card with hEven | hOdd
  · exact (odd_full_shadow_balanced_peel hq hq1 hA hEven hL hU).symm
  · obtain ⟨k, hk⟩ := hOdd
    have hcard : (S.erase q).card + 1 = S.card := by
      rw [Finset.card_erase_of_mem hq]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨q, hq⟩)
    have hEven : Even S.card := ⟨k + 1, by rw [← hcard, hk]; ring⟩
    have hsign : (-1 : ℚ) ^ (S.erase q).card = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    have hzero := paired_frontier_complement (S.erase q) N
    rw [hsign, neg_one_mul] at hzero
    rw [even_full_shadow_square_midpoint ⟨q, hq⟩ hEven hL hU]
    linarith

/-- The pivot divisor and both complementary cofactors have to fit
the shell at its actual integer square boundary. -/
theorem paired_frontier_two_nonunit {q d e N : ℕ} (hq : q ≤ N) (hd : d ≤ N)
    (he : e ≤ N) (hL : N * N < q * d * e) :
    1 < d ∧ 1 < e ∧ N < q * d ∧ N < q * e := by
  have hqd : N < q * d := lt_of_not_ge fun h =>
    (not_le_of_gt hL) (Nat.mul_le_mul h he)
  have hflip : N * N < q * e * d := by simpa [mul_right_comm] using hL
  have hqe : N < q * e := lt_of_not_ge fun h =>
    (not_le_of_gt hflip) (Nat.mul_le_mul h hd)
  refine ⟨lt_of_not_ge ?_, lt_of_not_ge ?_, hqd, hqe⟩
  · intro h
    exact (not_le_of_gt hqd) (by simpa using Nat.mul_le_mul hq h)
  · intro h
    exact (not_le_of_gt hqe) (by simpa using Nat.mul_le_mul hq h)

/-- An active reciprocal cell inherits the exact first birth of each
possible contributor rank on its cofactor. The ruler starts at the first
eligible prime in the residual bank. -/
theorem paired_frontier_korial_rank_cap {m k r v C : ℕ} (hv : 1 ≤ v)
    (hbank : ∀ p ∈ primeSupportFinset v, nativePrimeAt m ≤ p)
    (hcell : r * v ≤ C) (hbirth : C < r * korialPrimeProdNat m (k + 1)) :
    smallOmega v ≤ k := by
  have hlt : v < korialPrimeProdNat m (k + 1) := by
    by_contra! h
    exact not_le_of_gt hbirth ((Nat.mul_le_mul_left r h).trans hcell)
  exact korial_rough_smallOmega_le hv hbank hlt

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
