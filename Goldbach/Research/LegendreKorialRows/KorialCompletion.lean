import Goldbach.Research.LegendreKorialRows.KorialStep

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {D S B : Finset ℕ} {b x j N U : ℕ}

/-- Every completion keeps the specified contributors. The upper
endpoint is physical. No divisibility test at a future address is used. -/
def completionRank (D : Finset ℕ) (U : ℕ) (S : Finset ℕ) :=
  (D.powerset.filter fun B => S ⊆ B ∧ rayProduct B ≤ U).sup card

theorem completion_step (h : B ⊆ D) (hs : S ⊆ B) (hu : rayProduct B ≤ U) :
    B.card ≤ completionRank D U S :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr h,hs,hu⟩)

theorem completion_hits (hp : ∀ p ∈ D, Nat.Prime p)
    (hx : 0 < x) (hu : x ≤ U) (hs : S ∈ rayHits D j x) :
    (D.filter (· ∣ x)).card ≤ completionRank D U S := by
  rw [ray_hits_exact hp] at hs
  refine completion_step (filter_subset ..) (mem_powersetCard.mp hs).1 (le_trans ?_ hu)
  exact Nat.le_of_dvd hx ((ray_dvd_iff fun _ h => hp _ (mem_filter.mp h).1).mpr
    fun _ h => (mem_filter.mp h).2)

/-- A complementary rank of k or more would require the original ray
times k additional distinct labels, all outside the original bundle. -/
theorem completion_cut (hs : S.card = j) (k : ℕ)
    (he : ∀ B ⊆ D \ S, k ≤ B.card → U < rayProduct B * rayProduct S) :
    completionRank D U S ≤ j+k-1 := by
  refine Finset.sup_le fun B h => ?_
  obtain ⟨hm,hb,hu⟩ := mem_filter.mp h
  have hd : (B \ S).card < k := by
    by_contra! hg
    have ht := he (B \ S) (sdiff_subset_sdiff (mem_powerset.mp hm) Subset.rfl) hg
    exact ht.not_ge (by rwa [rayProduct,rayProduct,prod_sdiff hb])
  have ht := card_sdiff_add_card_eq_card hb
  rw [hs] at ht
  exact Nat.le_sub_one_of_lt (by linarith)

theorem completion_five (hl : ∀ p ∈ D, b < p) (hu : U < (b+1)^6) :
    completionRank D U S ≤ 5 := by
  refine Finset.sup_le fun B h => ?_
  obtain ⟨hm,_,ht⟩ := mem_filter.mp h
  have he : (b+1)^B.card ≤ rayProduct B :=
    (prod_const (s:=B) (b+1)).symm.trans_le
      (prod_le_prod fun p hp => hl p (mem_powerset.mp hm hp))
  by_contra! hg
  exact hu.not_ge (((Nat.pow_le_pow_right (Nat.succ_pos b) hg).trans he).trans ht)

def completionCredit (D : Finset ℕ) (U x : ℕ) : ℚ :=
  ∑ S ∈ rayHits D 2 x, (2:ℚ) / completionRank D U S

theorem completion_refund (hp : ∀ p ∈ D, Nat.Prime p)
    (hx : 0 < x) (hu : x ≤ U) :
    completionCredit D U x ≤ (((D.filter (· ∣ x)).card - 1:ℕ):ℚ) := by
  let R := D.filter (· ∣ x)
  have hh : (rayHits D 2 x).card = R.card.choose 2 := by
    rw [ray_hits_exact hp,card_powersetCard]
  have hs : completionCredit D U x ≤ (R.card.choose 2:ℚ) * (2/R.card) := by
    rw [← hh]
    refine (sum_le_sum fun S h => div_le_div_of_nonneg_left
      (by norm_num : (0:ℚ) ≤ 2) ?_ (Nat.cast_le.mpr (completion_hits hp hx hu h))).trans_eq ?_
    · have ht' := h
      rw [ray_hits_exact hp] at ht'
      exact Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < 2)
        ((mem_powersetCard.mp ht').2.symm.trans_le (card_le_card (mem_powersetCard.mp ht').1)))
    · rw [sum_const,nsmul_eq_mul]
  refine hs.trans_eq ?_
  change _ = ((R.card-1:ℕ):ℚ)
  cases R.card with
  | zero => norm_num
  | succ k =>
    rw [Nat.succ_sub_one,←mul_div_assoc,div_eq_iff (by positivity)]
    have he := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at he
    rw [mul_comm] at he
    exact_mod_cast he.symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
