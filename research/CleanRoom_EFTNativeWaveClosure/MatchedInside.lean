module

public import MatchedInThree

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_cut_height {N q : ℕ} (hn : 5757600 ≤ Nat.log 2 N) (hq : 0 < q)
    (hl : q ≤ liftedCut N) : 40 ≤ slotG (N/q) 1 := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  apply matched_height
  rw [Nat.le_div_iff_mul_le hq]
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  rw [liftedCut,← pow_add]
  exact (Nat.pow_le_pow_right (by norm_num) (show 84+1200*cubeScale N ≤ 2399*cubeScale N
    by linarith only [ht])).trans ho

theorem matched_inside {N D x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hd : 2^64*D ≤ N) (hc : D ≤ liftedCut N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hi : ∀ p ∈ x.primeFactors,p ≤ N) (hk : x.primeFactorsList.length ≤ 4) :
    liftedRest N (liftedCut N) x ≤ (↑N.factorial:ℚ)*N*matchedLow N D x := by
  obtain ⟨hQ,hQ'⟩ := lifted_cut_range hn
  have hN : 0 < N := (Nat.mul_pos (by norm_num : 0 < 2)
    (show 0 < liftedCut N by unfold liftedCut; positivity)).trans_le hQ
  by_cases hf : Squarefree x
  · have hlo : 3 ≤ x.primeFactors.card := by
      by_contra! h
      have hh : (∏ p ∈ x.primeFactors,p) ≤ N^x.primeFactors.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod hi
      rw [Nat.prod_primeFactors_of_squarefree hf] at hh
      exact hl.not_ge (hh.trans ((Nat.pow_le_pow_right hN
        (show x.primeFactors.card ≤ 2 by linarith)).trans_eq (pow_two _)))
    have hh := List.toFinset_card_le x.primeFactorsList
    rw [Nat.toFinset_factors] at hh
    rcases hlo.eq_or_lt with he|he
    · exact matched_in_three hN hc hQ hl hu hk hi hf he.symm
    obtain ⟨q,r,s,t,hS,hqr,hrs,hst⟩ := slot_four_sorted (show x.primeFactors.card = 4 by
      linarith only [he,hh,hk])
    have hq := Nat.prime_of_mem_primeFactors (show q ∈ x.primeFactors by rw [hS]; simp)
    have hr := Nat.prime_of_mem_primeFactors (show r ∈ x.primeFactors by rw [hS]; simp)
    have hs := Nat.prime_of_mem_primeFactors (show s ∈ x.primeFactors by rw [hS]; simp)
    have ht : t ∈ x.primeFactors := by rw [hS]; simp
    have hp := Nat.prod_primeFactors_of_squarefree hf
    rw [hS] at hp
    simp [Finset.prod_insert,hqr.ne,hrs.ne,hst.ne,(hqr.trans hrs).ne,
      (hrs.trans hst).ne,((hqr.trans hrs).trans hst).ne] at hp
    have hb : q*r ≤ N := by
      by_contra! h
      have hv := hp.trans_lt hu
      rw [← mul_assoc q] at hv
      exact hv.not_ge (Nat.mul_le_mul h (h.trans_le
        (Nat.mul_le_mul (hqr.trans hrs).le (hrs.trans hst).le)))
    have hcut : q ≤ liftedCut N := le_of_not_gt fun h =>
      (hb.trans_lt hQ').not_ge (Nat.mul_le_mul h.le (h.trans hqr).le)
    obtain ⟨h1,h2⟩ := matched_interior_four hQ hq hr hs (Nat.prime_of_mem_primeFactors ht)
      hqr hrs hst hcut (matched_cut_height hn hq.pos hcut) (hl.trans_eq hp.symm)
      (hp.trans_lt hu) (hi t ht)
    rw [hp] at h1 h2
    have hz := (matched_credit_pos hN hq.pos
      ((Nat.le_div_iff_mul_le hq.pos).mpr (by rwa [mul_comm] : r*q ≤ N))).trans h1
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hz)).trans
      (h2.trans (mul_nonneg (by positivity) (matched_low_pos _ _ _)))
  exact matched_interior_repeat hN hd hQ hl hu hk hi hf


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
