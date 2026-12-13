module

public import LeastPrimePairedFrontier
public import SharpFullFrontier

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Keep an oriented first factor on the original balanced divisor carrier. -/
def clippedPivotRead (A : Finset ℕ) (N : ℕ) (keep : ℕ → Bool) : ℚ :=
  ∑ t ∈ A.powerset, (-1 : ℚ) ^ t.card *
    (if (∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ A \ t, p) ≤ N ∧ keep (∏ p ∈ t, p) = true then 1 else 0)

theorem clipped_pivot_read_add_complement (A : Finset ℕ) (N : ℕ) (keep : ℕ → Bool) :
    clippedPivotRead A N keep + clippedPivotRead A N (fun d => !keep d) =
      pairedFrontierRead A N := by
  unfold clippedPivotRead pairedFrontierRead
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hd : (∏ p ∈ t, p) ≤ N
  · by_cases he : (∏ p ∈ A \ t, p) ≤ N
    · cases h : keep (∏ p ∈ t, p) <;> simp [hd, he, h]
    · simp [hd, he]
  · simp [hd]

/-- Additive weights on the proper source rows preserve the full score.
The opposite orientations keep their original signed coefficients. -/
theorem weighted_proper_pivot_split {N x : ℕ} (weight : ℕ → ℚ) (keep : ℕ → ℕ → Bool)
    (hN : 1 ≤ N) (hL : N * N < x) (hU : x < (N + 1) * (N + 1))
    (hsq : Squarefree x) (hproper : ∀ q ∈ x.primeFactors, q ≤ N) :
    let S := sharpFrontierSources N x
    (∑ q ∈ S, weight q) * fullShadowLow S N =
      (∑ q ∈ S, weight q * clippedPivotRead (S.erase q) N (keep q)) +
      ∑ q ∈ S, weight q * clippedPivotRead (S.erase q) N (fun d => !keep q d) := by
  have hx : 0 < x := Nat.zero_lt_of_lt hL
  have hs : sharpFrontierSources N x = x.primeFactors := by
    unfold sharpFrontierSources
    rw [← full_fold_proper_support hx hL.le, Finset.filter_eq_self.mpr hproper]
  simp only [hs, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hrest : (x.primeFactors.erase q).Nonempty := by
    by_contra! hempty
    have h := Finset.mul_prod_erase x.primeFactors (fun p => p) hq
    rw [hempty, Finset.prod_empty, mul_one, hprod] at h
    have hqN := hproper q hq
    have hNN : N ≤ N * N := by simpa only [mul_one] using Nat.mul_le_mul_left N hN
    exact (not_le_of_gt hL) (h ▸ hqN.trans hNN)
  have hq1 := (Nat.mem_primeFactors.mp hq).1.one_le
  rw [← mul_add, clipped_pivot_read_add_complement,
    paired_frontier_eq_full_shadow hq hq1 hrest (hprod.symm ▸ hL) (hprod.symm ▸ hU)]

/-- A chosen short first factor has its other orientation on the remaining carrier. -/
theorem pivot_short_arm_separates_other {q d e N D : ℕ}
    (hq : q ≤ N) (hd : d ≤ D) (hD : D * D ≤ N) (hL : N * N < q * d * e) :
    D < e := by
  by_contra! he
  exact (not_le_of_gt hL) (by
    rw [mul_assoc]
    exact Nat.mul_le_mul hq ((Nat.mul_le_mul hd he).trans hD))

theorem pivot_residual_quotient_cap {q d e U D : ℕ} (hq : 0 < q) (hd : D < d)
    (hU : q * d * e ≤ U) : e ≤ U / (q * (D + 1)) := by
  have h := Nat.mul_le_mul_right e (Nat.mul_le_mul_left q (Nat.succ_le_of_lt hd))
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hq (Nat.succ_pos D))).mpr
  rw [mul_comm e]
  exact h.trans hU

/-- Below the next contributor cube, a cleared marked arm has at most
two distinct source labels. -/
theorem pivot_short_arm_two_source_cap {A : Finset ℕ} {Z d : ℕ}
    (hbank : ∀ q ∈ A, Z < q) (hprod : (∏ q ∈ A, q) = d) (hcut : d < (Z + 1) ^ 3) :
    A.card ≤ 2 := by
  by_contra! h
  obtain ⟨B, hBA, hBc⟩ := Finset.exists_subset_card_eq (by linarith : 3 ≤ A.card)
  have hsmall : (Z + 1) ^ 3 ≤ ∏ q ∈ B, q := by
    rw [← hBc, ← Finset.prod_const]
    exact Finset.prod_le_prod fun q hq => Nat.succ_le_of_lt (hbank q (hBA hq))
  apply (not_le_of_gt hcut)
  rw [← hprod]
  exact hsmall.trans (Finset.prod_le_prod_of_subset_of_one_le hBA fun q hq _ =>
    (Nat.zero_le Z).trans_lt (hbank q hq))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
