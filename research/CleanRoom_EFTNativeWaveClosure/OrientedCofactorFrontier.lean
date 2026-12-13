module

public import LeastPrimePairedFrontier
public import OrderedPrefixMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (korialPrimeProdNat korialPrimeProdNat_le_prod_primes)

/-- Each positive balanced face uses even rank on both arms. The exact
birth product bounds the even capacity of each arm independently. -/
theorem paired_frontier_nonpos_above_korial_even_capacity {A : Finset ℕ} {N m k : ℕ}
    (heA : Even A.card) (hlarge : 4 * k < A.card)
    (hbank : ∀ p ∈ A, Nat.Prime p ∧ nativePrimeAt m ≤ p)
    (hbirth : N < korialPrimeProdNat m (2 * (k + 1))) :
    pairedFrontierRead A N ≤ 0 := by
  have cap (t : Finset ℕ) (ht : t ⊆ A) (he : Even t.card) (hval : (∏ p ∈ t, p) ≤ N) :
      t.card ≤ 2 * k := by
    by_contra! hbig
    obtain ⟨u, hu⟩ := he
    have hku : k < u := by
      by_contra! hle
      rw [hu] at hbig
      linarith
    have hnum : 2 * (k + 1) ≤ t.card := by
      rw [hu]
      linarith [Nat.succ_le_of_lt hku]
    obtain ⟨S, hSt, hSc⟩ := Finset.exists_subset_card_eq hnum
    have hS := korialPrimeProdNat_le_prod_primes m (2 * (k + 1)) S
      (fun p hp => hbank p (ht (hSt hp))) hSc
    have hprod : (∏ p ∈ S, p) ≤ ∏ p ∈ t, p :=
      Finset.prod_le_prod_of_subset_of_one_le hSt fun p hp _ => (hbank p (ht hp)).1.pos
    exact (not_le_of_gt hbirth) (hS.trans (hprod.trans hval))
  unfold pairedFrontierRead
  apply Finset.sum_nonpos
  intro t ht
  have hsub := Finset.mem_powerset.mp ht
  by_cases hb : (∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ A \ t, p) ≤ N
  · have had : (A \ t).card + t.card = A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.sub_add_cancel (Finset.card_le_card hsub)]
    rcases Nat.even_or_odd t.card with he | ho
    · have he' : Even (A \ t).card := (Nat.even_add.mp (had.symm ▸ heA)).mpr he
      exfalso
      linarith [cap t hsub he hb.1, cap (A \ t) Finset.sdiff_subset he' hb.2]
    · obtain ⟨u, hu⟩ := ho
      have sign : (-1 : ℚ) ^ t.card = -1 := by
        rw [hu, pow_add, pow_mul]
        norm_num
      simp [hb, sign]
  · simp [hb]

/-- After the physical first-arm modulus crosses the square frontier,
an extra source at least `q` spends too much room on the `d` axis. -/
theorem oriented_buchstab_lift_exceeds_d_axis {N q d j : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hqd : N < q * d) (h5 : N ≤ q ^ 5) (hj : q ≤ j) :
    N ^ 4 * d < (q * d * j) ^ 4 := by
  have hthree : N ^ 3 < (q * d) ^ 3 := Nat.pow_lt_pow_left hqd (by norm_num)
  have hprod : N * N ^ 3 < q ^ 5 * (q * d) ^ 3 :=
    (Nat.mul_lt_mul_of_pos_left hthree hN).trans_le (Nat.mul_le_mul_right _ h5)
  calc
    N ^ 4 * d = (N * N ^ 3) * d := by ring
    _ < (q ^ 5 * (q * d) ^ 3) * d := Nat.mul_lt_mul_of_pos_right hprod hd
    _ = (q * d * q) ^ 4 := by ring
    _ ≤ (q * d * j) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hj) _

/-- Keeping both small source labels on the other axis still exceeds
the carry room. Grouping either label with `d` exceeds the axis length. -/
theorem oriented_buchstab_lift_exceeds_source_axis {N q d j : ℕ}
    (hq : 0 < q) (hqd : N < q * d) (hj : q ≤ j) :
    N ^ 4 * (q * j) < (q * d * j) ^ 4 := by
  have hj0 := hq.trans_le hj
  have hqj : q * j ≤ j ^ 4 := calc
    q * j ≤ j * j := Nat.mul_le_mul_right j hj
    _ ≤ (j * j) * (j * j) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hj0 hj0)
    _ = j ^ 4 := by ring
  have hfour : N ^ 4 < (q * d) ^ 4 := Nat.pow_lt_pow_left hqd (by norm_num)
  calc
    N ^ 4 * (q * j) < (q * d) ^ 4 * (q * j) :=
      Nat.mul_lt_mul_of_pos_right hfour (Nat.mul_pos hq hj0)
    _ ≤ (q * d) ^ 4 * j ^ 4 := Nat.mul_le_mul_left _ hqj
    _ = (q * d * j) ^ 4 := by ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
