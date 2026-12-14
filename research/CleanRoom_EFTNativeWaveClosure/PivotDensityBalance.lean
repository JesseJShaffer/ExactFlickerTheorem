module

public import WeightedPivotFrontier

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- At the terminal source threshold, the lifted cofactor of every
proper subset fits the original square clip. -/
private theorem terminal_pivot_proper_face {A t : Finset ℕ} {q N Z : ℕ}
    (ht : t ⊆ A) (hne : t ≠ A) (hbank : ∀ p ∈ A, Z < p)
    (hcut : N + 2 ≤ q * (Z + 1)) (hU : q * (∏ p ∈ A, p) ≤ N * (N + 2)) :
    (∏ p ∈ t, p) ≤ N := by
  obtain ⟨p, hp⟩ := Finset.sdiff_nonempty.mpr fun h =>
    hne (Finset.Subset.antisymm ht h)
  have htail : Z + 1 ≤ ∏ r ∈ A \ t, r := by
    have hp1 : Z + 1 ≤ p := Nat.succ_le_of_lt (hbank p (Finset.mem_sdiff.mp hp).1)
    rw [← Finset.prod_singleton (f := fun p : ℕ => p) p] at hp1
    exact hp1.trans (Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hp) fun r hr _ =>
        (Nat.zero_le Z).trans_lt (hbank r (Finset.mem_sdiff.mp hr).1))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < N + 2)
  calc
    (N + 2) * (∏ p ∈ t, p) ≤ (q * (Z + 1)) * (∏ p ∈ t, p) := Nat.mul_le_mul_right _ hcut
    _ ≤ q * ((∏ p ∈ A \ t, p) * (∏ p ∈ t, p)) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q htail)
    _ = q * (∏ p ∈ A, p) := by rw [Finset.prod_sdiff ht]
    _ ≤ (N + 2) * N := by simpa only [mul_comm (N + 2) N] using hU

/-- The two extreme faces are the only missing balanced terms on a
terminal section of the square-shell divisor hyperbola. -/
theorem terminal_pivot_paired_score {A : Finset ℕ} {q N Z : ℕ}
    (hA : A.Nonempty) (hq : q ≤ N) (hbank : ∀ p ∈ A, Z < p)
    (hcut : N + 2 ≤ q * (Z + 1))
    (hL : N * N < q * (∏ p ∈ A, p)) (hU : q * (∏ p ∈ A, p) ≤ N * (N + 2)) :
    pairedFrontierRead A N = -(1 + (-1 : ℚ) ^ A.card) := by
  have hlarge : N < ∏ p ∈ A, p := by
    by_contra! h
    exact (not_le_of_gt hL) (Nat.mul_le_mul hq h)
  let sign (t : Finset ℕ) : ℚ := (-1 : ℚ) ^ t.card
  have hsum : (∑ t ∈ A.powerset, sign t) = 0 := by
    simpa only [shadowDivisorWeight, sign, mul_one] using shadow_constant_zero hA 1
  have hread :
      pairedFrontierRead A N +
        (∑ t ∈ A.powerset, if t = ∅ then (1 : ℚ) else 0) +
        (∑ t ∈ A.powerset, if t = A then sign A else 0) =
      ∑ t ∈ A.powerset, sign t := by
    unfold pairedFrontierRead
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsub := Finset.mem_powerset.mp ht
    by_cases he : t = ∅
    · subst t
      simp [sign, hA.ne_empty.symm, not_le_of_gt hlarge]
    by_cases hf : t = A
    · subst t
      simp [sign, he, not_le_of_gt hlarge]
    have hush : A \ t ≠ A := by
      intro h
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact (Finset.mem_sdiff.mp (h ▸ hsub hp)).2 hp
    have hd := terminal_pivot_proper_face hsub hf hbank hcut hU
    have hc := terminal_pivot_proper_face Finset.sdiff_subset hush hbank hcut hU
    simp [hd, hc, he, hf, sign]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', hsum] at hread
  simp only [Finset.mem_powerset, Finset.empty_subset, Finset.Subset.refl, ite_true, sign] at hread
  linarith only [hread]

/-- The full proper-pulse contribution of a terminal pivot is nonpositive. -/
theorem proper_terminal_pivot_nonpos {N x q Z : ℕ}
    (hq : q ∈ sharpFrontierSources N x) (hsq : Squarefree x)
    (hL : N * N < x) (hU : x ≤ N * (N + 2))
    (hproper : ∀ p ∈ x.primeFactors, p ≤ N) (hhead : ∀ p ∈ x.primeFactors, Z < p)
    (hcut : N + 2 ≤ q * (Z + 1)) :
    pairedFrontierRead ((sharpFrontierSources N x).erase q) N ≤ 0 := by
  have hx : 0 < x := Nat.zero_lt_of_lt hL
  have hs : sharpFrontierSources N x = x.primeFactors := by
    unfold sharpFrontierSources
    rw [← full_fold_proper_support hx hL.le, Finset.filter_eq_self.mpr hproper]
  rw [hs] at hq ⊢
  let A := x.primeFactors.erase q
  have hp : q * (∏ p ∈ A, p) = x :=
    (Finset.mul_prod_erase x.primeFactors (fun p => p) hq).trans
      (Nat.prod_primeFactors_of_squarefree hsq)
  have hqN := hproper q hq
  have hA : A.Nonempty := by
    by_contra! hempty
    rw [hempty, Finset.prod_empty, mul_one] at hp
    have hq1 : 1 ≤ q := (Nat.mem_primeFactors.mp hq).1.one_le
    have hN : 1 ≤ N := hq1.trans hqN
    have hNN : N ≤ N * N := by simpa only [mul_one] using Nat.mul_le_mul_left N hN
    exact (not_le_of_gt hL) (hp ▸ hqN.trans hNN)
  have hbank (p : ℕ) (h : p ∈ A) : Z < p := hhead p (Finset.mem_of_mem_erase h)
  have heq := terminal_pivot_paired_score hA hqN hbank hcut (hp.symm ▸ hL) (hp.symm ▸ hU)
  change pairedFrontierRead A N ≤ 0
  rw [heq]
  have hsign : |(-1 : ℚ) ^ A.card| = 1 := by simp [abs_pow]
  have hlow := neg_abs_le ((-1 : ℚ) ^ A.card)
  linarith only [hsign, hlow]

/-- A decreasing signed density and an increasing unsigned denominator
give a nonnegative numerator for the paired mask comparison. -/
theorem paired_density_numerator_nonneg {rhoS rhoT massS massT : ℚ}
    (hR : 0 ≤ rhoS) (hM : 0 ≤ massT) (hdec : rhoS ≤ rhoT) (hinc : massT ≤ massS) :
    0 ≤ massS * rhoT - massT * rhoS := by
  apply sub_nonneg.mpr
  exact (mul_le_mul_of_nonneg_left hdec hM).trans
    (mul_le_mul_of_nonneg_right hinc (hR.trans hdec))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
