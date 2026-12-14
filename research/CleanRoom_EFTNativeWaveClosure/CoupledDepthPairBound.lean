module

public import QuintetPhysicalDebit
public import PivotAxisExchange

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem pair_fiber_card {S : Finset ℕ} (hc : S.card = 5) {p : ℕ} (hp : p ∈ S) :
    ((S.powersetCard 2).filter (fun t => p ∈ t)).card = 4 := by
  have hsize : (S.erase p).card = 4 := by rw [Finset.card_erase_of_mem hp, hc]
  have hbij : ((S.powersetCard 2).filter (fun t => p ∈ t)).card =
      ((S.erase p).powersetCard 1).card := by
    refine Finset.card_bij (fun t _ => t.erase p) ?_ ?_ ?_
    · intro t ht
      obtain ⟨hpair, hpt⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hpt, hcard]⟩
      intro z hz
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨hne, hsub hmem⟩
    · intro t ht u hu h
      have hpt := (Finset.mem_filter.mp ht).2
      have hpu := (Finset.mem_filter.mp hu).2
      simpa only [Finset.insert_erase hpt, Finset.insert_erase hpu] using
        congrArg (insert p) h
    · intro v hv
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hv
      have hnot : p ∉ v := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨insert p v, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self p v⟩, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
        exact Finset.insert_subset_iff.mpr ⟨hp, hsub.trans (Finset.erase_subset p S)⟩
      · exact Finset.erase_insert hnot
  rw [hbij, Finset.card_powersetCard, hsize]
  rfl

/-- The actual two-source faces read each of the five labels four times. -/
theorem quintet_pair_sum_conservation {S : Finset ℕ} (hc : S.card = 5) (w : ℕ → ℚ) :
    (∑ t ∈ S.powersetCard 2, ∑ p ∈ t, w p) = 4 * ∑ p ∈ S, w p := by
  calc
    _ = ∑ t ∈ S.powersetCard 2, ∑ p ∈ S, if p ∈ t then w p else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp ht).1]
    _ = ∑ p ∈ S, ∑ t ∈ S.powersetCard 2, if p ∈ t then w p else 0 := Finset.sum_comm
    _ = ∑ p ∈ S, 4 * w p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pair_fiber_card hc hp]
      norm_num
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Charging the positive part of each affine pair weight pays the
whole five-source row using the conserved pair mean. -/
theorem quintet_pair_positive_part_bound {S : Finset ℕ} (hc : S.card = 5)
    (w : ℕ → ℚ) (T : ℚ) :
    6 * (T - (2 / 5 : ℚ) * ∑ p ∈ S, w p) ≤
      (3 / 5 : ℚ) * ∑ t ∈ S.powersetCard 2, max 0 (T - ∑ p ∈ t, w p) := by
  have hsum : (∑ t ∈ S.powersetCard 2, (T - ∑ p ∈ t, w p)) =
      10 * T - 4 * ∑ p ∈ S, w p := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, hc, quintet_pair_sum_conservation hc w]
    rfl
  have hle : (∑ t ∈ S.powersetCard 2, (T - ∑ p ∈ t, w p)) ≤
      ∑ t ∈ S.powersetCard 2, max 0 (T - ∑ p ∈ t, w p) :=
    Finset.sum_le_sum fun _ _ => le_max_right _ _
  rw [hsum] at hle
  linarith only [hle]

/-- The bank threshold makes the three-source complement too large to
pair with a product beyond the square cutoff. -/
theorem quintet_every_pair_short_of_birth {S : Finset ℕ} {N b : ℕ}
    (hc : S.card = 5) (hbank : ∀ p ∈ S, b ≤ p)
    (hcap : (∏ p ∈ S, p) < (N + 1) * b ^ 3) :
    shortQuintetPairs S N = S.powersetCard 2 := by
  refine Finset.filter_eq_self.mpr fun t ht => ?_
  obtain ⟨hsub, htcard⟩ := Finset.mem_powersetCard.mp ht
  have hcc : (S \ t).card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc, htcard]
  have hbirth : b ^ 3 ≤ ∏ p ∈ S \ t, p := by
    rw [← hcc, ← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => hbank p (Finset.mem_sdiff.mp hp).1
  apply Nat.le_of_not_gt
  intro h
  apply (not_le_of_gt hcap)
  calc
    (N + 1) * b ^ 3 ≤ (∏ p ∈ t, p) * ∏ p ∈ S \ t, p := Nat.mul_le_mul (Nat.succ_le_of_lt h) hbirth
    _ = _ := by rw [mul_comm, Finset.prod_sdiff hsub]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
