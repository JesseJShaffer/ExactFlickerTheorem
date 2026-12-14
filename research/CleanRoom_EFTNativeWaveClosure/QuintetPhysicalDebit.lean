module

public import OrientedCofactorFrontier
public import SharpFullFrontier
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_remainder_eq)

/-- The two-source faces whose physical product is below the square cutoff. -/
def shortQuintetPairs (S : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 2).filter (fun t => (∏ p ∈ t, p) ≤ N)

/-- At five distinct proper sources, complementary three-source faces
make the sharp score a function of the ten physical pair products. -/
theorem quintet_short_pair_score {S : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hcard : S.card = 5) (hproper : ∀ p ∈ S, p ≤ N)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N = 2 * ((shortQuintetPairs S N).card : ℚ) - 14 := by
  let low (t : Finset ℕ) : ℚ := if (∏ p ∈ t, p) ≤ N then 1 else 0
  have card_compl {t : Finset ℕ} (ht : t ⊆ S) : (S \ t).card + t.card = 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ht,
      Nat.sub_add_cancel (Finset.card_le_card ht), hcard]
  have compl {t : Finset ℕ} (ht : t ⊆ S) : low (S \ t) = 1 - low t := by
    have hprod : (∏ p ∈ S \ t, p) * (∏ p ∈ t, p) = ∏ p ∈ S, p := Finset.prod_sdiff ht
    have hgate := square_shell_cofactor_gate
      (show N * N < (∏ p ∈ t, p) * (∏ p ∈ S \ t, p) by
        rw [mul_comm (∏ p ∈ t, p), hprod]; exact hlo)
      (show (∏ p ∈ t, p) * (∏ p ∈ S \ t, p) < (N + 1) * (N + 1) by
        rw [mul_comm (∏ p ∈ t, p), hprod]; exact hhi)
    by_cases h : (∏ p ∈ t, p) ≤ N
    · have hn : ¬ (∏ p ∈ S \ t, p) ≤ N := fun hn => (not_lt_of_ge h) (hgate.mp hn)
      simp [low, h, hn]
    · simp [low, h, hgate.mpr (lt_of_not_ge h)]
  have low_small {t : Finset ℕ} (ht : t ⊆ S) (hs : t.card ≤ 1) : low t = 1 := by
    rcases Nat.eq_zero_or_pos t.card with hz | hp
    · simp [Finset.card_eq_zero.mp hz, low, hN]
    · obtain ⟨p, h⟩ := Finset.card_eq_one.mp (le_antisymm hs hp)
      have hmem : p ∈ S := ht (by simp [h])
      simp [low, h, hproper p hmem]
  have low_large {t : Finset ℕ} (ht : t ⊆ S) (hs : 4 ≤ t.card) : low t = 0 := by
    have hsmall : (S \ t).card ≤ 1 := by linarith [card_compl ht]
    have he := (low_small Finset.sdiff_subset hsmall).symm.trans (compl ht)
    linarith
  have hcd (k : ℕ) : (S.powersetCard k).card = Nat.choose 5 k := by
    rw [Finset.card_powersetCard, hcard]
  have rank_sum (k : ℕ) :
      (∑ t ∈ S.powerset, if t.card = k then low t else 0) = ∑ t ∈ S.powersetCard k, low t := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  have rank_low (k : ℕ) (hk : k ≤ 1) : ∑ t ∈ S.powersetCard k, low t = (Nat.choose 5 k : ℚ) := by
    calc
      _ = ∑ _t ∈ S.powersetCard k, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hsub, hr⟩ := Finset.mem_powersetCard.mp ht
        exact low_small hsub (hr ▸ hk)
      _ = _ := by simp [hcd]
  have complement_two_three : (∑ t ∈ S.powersetCard 3, low t) =
      ∑ t ∈ S.powersetCard 2, (1 - low t) := by
    symm
    refine Finset.sum_bij (fun t _ => S \ t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by linarith [card_compl hs]⟩
    · intro t ht u hu h
      have hs := (Finset.mem_powersetCard.mp ht).1
      have hs' := (Finset.mem_powersetCard.mp hu).1
      simpa only [Finset.sdiff_sdiff_eq_self hs, Finset.sdiff_sdiff_eq_self hs'] using
        congrArg (fun v => S \ v) h
    · intro t ht
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ht
      exact ⟨S \ t, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by linarith [card_compl hs]⟩,
        Finset.sdiff_sdiff_eq_self hs⟩
    · intro t ht
      exact (compl (Finset.mem_powersetCard.mp ht).1).symm
  have hsplit : fullShadowLow S N =
      (∑ t ∈ S.powersetCard 0, low t) - (∑ t ∈ S.powersetCard 1, low t) +
        (∑ t ∈ S.powersetCard 2, low t) - (∑ t ∈ S.powersetCard 3, low t) := by
    rw [fullShadowLow, shadowDivisorWeight, ← rank_sum, ← rank_sum, ← rank_sum, ← rank_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hs := Finset.mem_powerset.mp ht
    have hb : t.card ≤ 5 := (Finset.card_le_card hs).trans hcard.le
    change (-1 : ℚ) ^ t.card * low t = _
    interval_cases hc : t.card
    all_goals
      first
      | solve | norm_num
      | have hl := low_large hs (by linarith [hc] : 4 ≤ t.card)
        norm_num [hl]
  have htwo : (∑ t ∈ S.powersetCard 2, low t) = ((shortQuintetPairs S N).card : ℚ) := by
    have hconst : (∑ _t ∈ shortQuintetPairs S N, (1 : ℚ)) = ((shortQuintetPairs S N).card : ℚ) := by simp
    rw [← hconst, shortQuintetPairs, Finset.sum_filter]
  rw [hsplit, rank_low 0 (by norm_num), rank_low 1 (by norm_num), complement_two_three,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcd 2, htwo,
    show Nat.choose 5 2 = 10 from rfl]
  norm_num
  ring

/-- Only the short pair addresses need a positive charge. Their ten-slot
cap gives the sharp linear bound at both zero and complete coverage. -/
theorem quintet_positive_short_pair_debit {S : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hcard : S.card = 5) (hproper : ∀ p ∈ S, p ≤ N)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    5 * max 0 (fullShadowLow S N) ≤ 3 * ((shortQuintetPairs S N).card : ℚ) := by
  have hcap : (shortQuintetPairs S N).card ≤ 10 := by
    have h := Finset.card_filter_le (s := S.powersetCard 2) (fun t => (∏ p ∈ t, p) ≤ N)
    rwa [Finset.card_powersetCard, hcard] at h
  have hcap' : ((shortQuintetPairs S N).card : ℚ) ≤ 10 := by exact_mod_cast hcap
  rw [quintet_short_pair_score hN hcard hproper hlo hhi]
  rcases le_or_gt (2 * ((shortQuintetPairs S N).card : ℚ) - 14) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    positivity
  · rw [max_eq_right h.le]
    linarith

/-- On the actual proper Flicker bank, the pair debit restricts to the
same five distinct source labels, with all valuation depths equal to one. -/
theorem sharp_flicker_quintet_pair_debit {x N : ℕ}
    (hN : 1 ≤ N) (hsquarefree : Squarefree x) (hcard : x.primeFactors.card = 5)
    (hproper : ∀ p ∈ x.primeFactors, p ≤ N)
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    5 * max 0 (fullShadowLow (sharpFrontierSources N x) N) ≤
      3 * ((shortQuintetPairs (sharpFrontierSources N x) N).card : ℚ) := by
  have hs : sharpFrontierSources N x = x.primeFactors := by
    unfold sharpFrontierSources
    rw [← full_fold_proper_support (Nat.zero_lt_of_lt hlo) hlo.le, Finset.filter_eq_self.mpr hproper]
  rw [hs]
  have hx := Nat.prod_primeFactors_of_squarefree hsquarefree
  exact quintet_positive_short_pair_debit hN hcard hproper (by simpa only [hx] using hlo)
    (by simpa only [hx] using hhi)

/-- A retained pair lifts every cofactor-source test to an exact
physical remainder at the original address. -/
theorem sharp_short_pair_quotient_lift {x N : ℕ} {t : Finset ℕ}
    (hx : 0 < x) (hN : N * N ≤ x)
    (ht : t ∈ shortQuintetPairs (sharpFrontierSources N x) N) :
    let m := ∏ p ∈ t, p
    x % m = 0 ∧ ∀ p : ℕ, 0 < p → x % (m * p) = m * ((x / m) % p) := by
  intro m
  have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
  have hsrc : sharpFrontierSources N x ⊆ x.primeFactors := by
    unfold sharpFrontierSources
    rw [← full_fold_proper_support hx hN]
    exact Finset.filter_subset _ _
  have hsub' := hsub.trans hsrc
  have hm : 0 < m := Finset.prod_pos fun p hp =>
    ((Nat.mem_primeFactors_of_ne_zero hx.ne').mp (hsub' hp)).1.pos
  have hdiv : m ∣ x := (Finset.prod_dvd_prod_of_subset t x.primeFactors id hsub').trans
    (Nat.prod_primeFactors_dvd x)
  have hr := Nat.mod_eq_zero_of_dvd hdiv
  refine ⟨hr, fun p hp => ?_⟩
  simpa only [mul_comm m p, hr, zero_add] using lifted_remainder_eq x m p hm hp

set_option exponentiation.threshold 4096 in
private theorem shell_upper_power_le {N : ℕ} (hN : 512 ≤ N) :
    (N * (N + 2)) ^ 1500 ≤ N ^ 3001 := by
  have hmul : 256 * (N + 2) ≤ 257 * N := by linarith
  have hpow : 256 ^ 1500 * (N + 2) ^ 1500 ≤ 257 ^ 1500 * N ^ 1500 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hmul 1500
  have hrat : (257 : ℕ) ^ 1500 ≤ 512 * 256 ^ 1500 := by norm_num
  have hbound : 257 ^ 1500 * N ^ 1500 ≤ 256 ^ 1500 * N ^ 1501 := calc
    _ ≤ (512 * 256 ^ 1500) * N ^ 1500 := Nat.mul_le_mul_right _ hrat
    _ ≤ (N * 256 ^ 1500) * N ^ 1500 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN)
    _ = _ := by ring
  have hc : (N + 2) ^ 1500 ≤ N ^ 1501 :=
    Nat.le_of_mul_le_mul_left (hpow.trans hbound) (by positivity)
  rw [mul_pow, show 3001 = 1500 + 1501 from rfl, pow_add]
  exact Nat.mul_le_mul_left _ hc

set_option exponentiation.threshold 4096 in
/-- The clipped short arm in the fixed upper source band has explicit
divisor room for extra cofactor pulses at every shell from 512 on. -/
theorem quintet_short_arm_uniform_lift_room {N q d j : ℕ}
    (hN : 512 ≤ N) (hd : 0 < d)
    (hq : q ^ 100 ≤ N ^ 39) (hclip : q * d ^ 2 ≤ N * (N + 2))
    (hj : j ^ 1000 ≤ N ^ 4) :
    (q * d * j) ^ 4000 < N ^ 3996 * d ^ 1000 := by
  have hq' : q ^ 2500 ≤ N ^ 975 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hq 25
  have hj' : j ^ 4000 ≤ N ^ 16 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hj 4
  have hclip' : (q * d ^ 2) ^ 1500 ≤ N ^ 3001 :=
    (Nat.pow_le_pow_left hclip 1500).trans (shell_upper_power_le hN)
  have hlt : N ^ 3992 < N ^ 3996 := Nat.pow_lt_pow_right (by linarith) (by norm_num)
  calc
    (q * d * j) ^ 4000 = q ^ 2500 * (q * d ^ 2) ^ 1500 * j ^ 4000 * d ^ 1000 := by ring
    _ ≤ N ^ 975 * N ^ 3001 * N ^ 16 * d ^ 1000 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hq' hclip') hj')
    _ = N ^ 3992 * d ^ 1000 := by ring
    _ < N ^ 3996 * d ^ 1000 := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hd _)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
