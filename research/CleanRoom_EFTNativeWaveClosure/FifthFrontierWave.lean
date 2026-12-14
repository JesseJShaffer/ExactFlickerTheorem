module

public import NativeFlickerWaveTurnover
public import IntegerTerminalLedger

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

private theorem head_product_floor {A : Finset ℕ} {z : ℕ} (h : ∀ a ∈ A, z < a) :
    (z+1)^A.card ≤ ∏ a ∈ A, a := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun a ha => Nat.succ_le_of_lt (h a ha)

/-- Full short support terminates after the pair masks at the fifth-root cut. -/
theorem fifth_frontier_pair_expansion {S : Finset ℕ} {N z : ℕ}
    (hN : 1 ≤ N) (hz : N < (z+1)^3)
    (ha : ∀ p ∈ S, z < p) (hb : ∀ p ∈ S, p ≤ N) :
    fullShadowLow S N = 1 - (S.card : ℚ) + ((shortQuintetPairs S N).card : ℚ) := by
  let f (t : Finset ℕ) : ℚ := if (∏ a ∈ t, a) ≤ N then 1 else 0
  have he (k : ℕ) :
      (∑ t ∈ S.powerset, if t.card = k then f t else 0) = ∑ t ∈ S.powersetCard k, f t := by
    rw [Finset.powersetCard_eq_filter,Finset.sum_filter]
  have hcut : fullShadowLow S N =
      (∑ t ∈ S.powersetCard 0, f t) - (∑ t ∈ S.powersetCard 1, f t) +
        (∑ t ∈ S.powersetCard 2, f t) := by
    rw [fullShadowLow,shadowDivisorWeight,← he,← he,← he,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    change (-1 : ℚ)^t.card * f t = _
    rcases lt_or_ge t.card 3 with hh|hh
    · interval_cases hc : t.card <;> norm_num
    · have hw : ∀ a ∈ t, z < a := fun a h => ha a (Finset.mem_powerset.mp ht h)
      have hl := (hz.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) hh)).trans_le
        (head_product_floor hw)
      simp [f,hl.not_ge]
  have h1 : (∑ t ∈ S.powersetCard 1, f t) = (S.card : ℚ) := by
    calc
      _ = ∑ _t ∈ S.powersetCard 1, (1 : ℚ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
        obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
        simp [f,hb p (hs (Finset.mem_singleton_self _))]
      _ = _ := by simp [Finset.card_powersetCard]
  have h2 : (∑ t ∈ S.powersetCard 2, f t) = ((shortQuintetPairs S N).card : ℚ) := by
    have hw : (∑ _t ∈ shortQuintetPairs S N, (1 : ℚ)) = ((shortQuintetPairs S N).card : ℚ) :=
      by simp
    rw [← hw,shortQuintetPairs,Finset.sum_filter]
  rw [hcut,h1,h2]
  simp only [Finset.powersetCard_zero,Finset.sum_singleton]
  simp [f,hN]

private theorem fifth_source_data {N x z : ℕ} (hL : N*N < x)
    (hcut : ∀ p ∈ sharpFrontierSources N x, z < p) (hz : z ≤ N) :
    (∏ p ∈ sharpFrontierSources N x, p) ∣ x ∧
    (∀ p ∈ sharpFrontierSources N x, p ≤ N) ∧
    (∀ c : ℕ, c.Prime → c ∣ x → z < c) := by
  have hx := Nat.zero_lt_of_lt hL
  have hf : sharpFrontierSources N x = x.primeFactors.filter (fun p => p ≤ N) :=
    (full_fold_proper_support hx hL.le).symm
  refine ⟨?_,?_,?_⟩
  · rw [hf]
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  · rw [hf]
    exact fun _ h => (Finset.mem_filter.mp h).2
  · intro c hc hd
    rcases le_or_gt c N with hn|hn
    · apply hcut c
      rw [hf]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hc,hd,hx.ne'⟩,hn⟩
    · exact hz.trans_lt hn

private theorem three_source_missing_pair {S : Finset ℕ} {N c : ℕ}
    (hs : S.card = 3) (hp : ∀ p ∈ S, 1 ≤ p)
    (hc : c = 1 ∨ c ∈ S) (hl : N*N < c*(∏ p ∈ S, p)) :
    (shortQuintetPairs S N).card ≤ 2 := by
  by_contra! hmany
  have hchoice : ∃ p ∈ S, c ≤ p := by
    rcases hc with h|h
    · obtain ⟨p,hm⟩ := Finset.card_pos.mp (show 0 < S.card by linarith)
      exact ⟨p,hm,h ▸ hp p hm⟩
    · exact ⟨c,h,le_rfl⟩
  obtain ⟨p,hm,hcp⟩ := hchoice
  have hcard : (S.erase p).card = 2 := by rw [Finset.card_erase_of_mem hm,hs]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hcard
  have hpair : ({a,b} : Finset ℕ) ⊆ S := he ▸ Finset.erase_subset _ _
  have havoid : ∀ s ∈ S, s ≠ p → p*s ≤ N := by
    intro s hs' hne
    by_contra! hu
    have hw : (shortQuintetPairs S N).card < (S.powersetCard 2).card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
      have hi : ({p,s} : Finset ℕ) ∈ S.powersetCard 2 := by
        simp [Finset.mem_powersetCard,Finset.insert_subset_iff,hm,hs',hne.symm]
      have hl' := (Finset.mem_filter.mp (h hi)).2
      rw [Finset.prod_pair hne.symm] at hl'
      exact hu.not_ge hl'
    rw [Finset.card_powersetCard,hs] at hw
    rw [show Nat.choose 3 2 = 3 from rfl] at hw
    exact hw.not_ge hmany
  have ha := (Finset.mem_erase.mp (show a ∈ S.erase p by rw [he]; simp)).1
  have hb := (Finset.mem_erase.mp (show b ∈ S.erase p by rw [he]; simp)).1
  have hy : c*(∏ p ∈ S, p) ≤ N*N := by
    calc
      _ = (c*a)*(p*b) := by
        rw [← Finset.mul_prod_erase S (fun i => i) hm,he,Finset.prod_pair hab]
        ring
      _ ≤ N*N := Nat.mul_le_mul ((Nat.mul_le_mul_right a hcp).trans
        (havoid a (hpair (by simp)) ha)) (havoid b (hpair (by simp)) hb)
  exact (hl.not_ge hy).elim

/-- A nonunit leftover of the peeled radical costs another factor above
the head. This also holds if its prime already occurs in the support. -/
private theorem fifth_leftover {N z x c : ℕ}
    (hL : N*N < x) (hU : x < (N+1)*(N+1)) (h5 : x < (z+1)^5)
    (hc : x = c*(∏ p ∈ sharpFrontierSources N x, p))
    (ha : ∀ p ∈ sharpFrontierSources N x, z < p)
    (hall : ∀ p : ℕ, p.Prime → p ∣ x → z < p)
    (h3 : 3 ≤ (sharpFrontierSources N x).card) :
    c = 1 ∨ c ∈ sharpFrontierSources N x ∧ (sharpFrontierSources N x).card = 3 := by
  let S := sharpFrontierSources N x
  have hx := Nat.zero_lt_of_lt hL
  have h0 : 0 < c := Nat.pos_of_mul_pos_right (hx.trans_eq hc)
  have ht : N < (z+1)^3 := by
    by_contra! h
    exact h5.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos z) (by norm_num : 5 ≤ 6)).trans
      ((show (z+1)^6 = (z+1)^3*(z+1)^3 from pow_add _ 3 3).trans_le
        ((Nat.mul_le_mul h h).trans hL.le)))
  have hS : (z+1)^3 ≤ ∏ p ∈ S, p :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) h3).trans (head_product_floor ha)
  have small : c < (z+1)^2 := by
    by_contra! he
    apply h5.not_ge
    rw [show (5:ℕ) = 2+3 by norm_num,pow_add,hc]
    exact Nat.mul_le_mul he hS
  have cd : c ∣ x := ⟨_,hc⟩
  by_cases h1 : c = 1
  · exact .inl h1
  have hp : c.Prime := by
    by_contra hn
    have hmin := hall c.minFac (Nat.minFac_prime h1) ((Nat.minFac_dvd _).trans cd)
    exact small.not_ge ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self h0 hn))
  have hle : c ≤ N := by
    by_contra! h
    exact hU.not_ge ((Nat.mul_le_mul h (ht.trans_le hS)).trans_eq hc.symm)
  have hm : c ∈ sharpFrontierSources N x := by
    rw [sharpFrontierSources,← full_fold_proper_support hx hL.le]
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,cd,hx.ne'⟩,hle⟩
  refine Or.inr ⟨hm,le_antisymm ?_ h3⟩
  by_contra! he
  have hw := (Nat.pow_le_pow_right (Nat.succ_pos z) (show 4 ≤ S.card from he)).trans
    (head_product_floor ha)
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt (ha c hm)) hw
  rw [← pow_succ'] at hh
  exact h5.not_ge (hh.trans_eq hc.symm)

private theorem fifth_composite_score {N x z : ℕ} (hN : 1 ≤ N)
    (hL : N*N < x) (hU : x < (N+1)*(N+1)) (h5 : x < (z+1)^5)
    (hz : z ≤ N) (ht : N < (z+1)^3)
    (ha : ∀ p ∈ sharpFrontierSources N x, z < p) (hc : ¬ x.Prime) :
    fullShadowLow (sharpFrontierSources N x) N ≤ 0 := by
  let S := sharpFrontierSources N x
  obtain ⟨hd,hp,hall⟩ := fifth_source_data hL ha hz
  have he := fifth_frontier_pair_expansion hN ht ha hp
  have hn : S.Nonempty := by
    have hx : 1 < x := lt_of_le_of_lt (by nlinarith) hL
    have hx0 := Nat.zero_lt_of_lt hx
    have hmf : x.minFac ≤ N := by
      by_contra! h
      have hle := Nat.minFac_sq_le_self hx0 hc
      rw [sq] at hle
      exact hU.not_ge ((Nat.mul_le_mul h h).trans hle)
    refine ⟨x.minFac,?_⟩
    rw [show S = x.primeFactors.filter (fun p => p ≤ N) from
      (full_fold_proper_support hx0 hL.le).symm]
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hx.ne',Nat.minFac_dvd _,hx0.ne'⟩,hmf⟩
  change fullShadowLow S N ≤ 0
  have hr : 0 < S.card := Finset.card_pos.mpr hn
  rcases lt_or_ge S.card 3 with hlow|h3
  · have hpair : (shortQuintetPairs S N).card ≤ S.card.choose 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powersetCard _ _)
    rw [he]
    change 1 - (S.card : ℚ) + ((shortQuintetPairs S N).card : ℚ) ≤ 0
    interval_cases hs : S.card <;>
      norm_num [Nat.choose] at hpair ⊢ <;> exact_mod_cast hpair
  obtain ⟨c,hx⟩ := hd
  have hsplit : x = c*∏ p ∈ S, p := hx.trans (mul_comm _ _)
  have hcase := fifth_leftover hL hU h5 hsplit ha hall h3
  rcases h3.eq_or_lt with h|h
  · have hec : c = 1 ∨ c ∈ S := hcase.imp_right And.left
    have hle := three_source_missing_pair h.symm
      (fun p h => Nat.zero_lt_of_lt (ha p h)) hec
      (hL.trans_eq hsplit)
    rw [he]
    change 1 - (S.card : ℚ) + ((shortQuintetPairs S N).card : ℚ) ≤ 0
    have hl' : ((shortQuintetPairs S N).card : ℚ) ≤ 2 := by exact_mod_cast hle
    rw [← h]; norm_num; linarith
  · have h1 := hcase.resolve_right (fun hw => h.ne hw.2.symm)
    rw [h1,one_mul] at hsplit
    have h4 : S.card = 4 := by
      apply le_antisymm _ h
      by_contra! hg
      have hw := (Nat.pow_le_pow_right (Nat.succ_pos z) (show 5 ≤ S.card from hg)).trans
        (head_product_floor ha)
      exact h5.not_ge (hw.trans_eq hsplit.symm)
    have hev : Even S.card := ⟨2,h4⟩
    exact (even_full_shadow_square_midpoint hn hev (hL.trans_eq hsplit)
      (hsplit.symm.trans_lt hU)).le

def fifthFrontierScore (N z x : ℕ) : ℚ :=
  let S := sharpFrontierSources N x
  if ∀ p ∈ S, z < p then
    1 - (S.card : ℚ) + ((shortQuintetPairs S N).card : ℚ)
  else 0

/-- A lower price on every address. It uses just the head, distinct
proper strikes and the pairs whose products are within the square cutoff. -/
theorem fifth_frontier_prime_lower {N z x : ℕ} (hN : 1 ≤ N)
    (hL : N*N < x) (hU : x < (N+1)*(N+1)) (hz : z ≤ N) (h5 : x < (z+1)^5) :
    fifthFrontierScore N z x ≤ if x.Prime then 1 else 0 := by
  have ht : N < (z+1)^3 := by
    by_contra! h
    have hh : (z+1)^5 ≤ (z+1)^3*(z+1)^3 :=
      (Nat.pow_le_pow_right (Nat.succ_pos z) (by norm_num : 5 ≤ 3+3)).trans_eq (pow_add _ 3 3)
    exact h5.not_ge (hh.trans ((Nat.mul_le_mul h h).trans hL.le))
  unfold fifthFrontierScore
  dsimp only
  split
  next ha =>
    rw [← fifth_frontier_pair_expansion hN ht ha (fifth_source_data hL ha hz).2.1]
    by_cases h : x.Prime
    · rw [ite_eq_left h,sharp_frontier_prime_score h hN (by nlinarith)]
    · rw [ite_eq_right h]
      exact fifth_composite_score hN hL hU h5 hz ht ha h
  next => split <;> norm_num

theorem fifth_frontier_clip {N z : ℕ} (hN : 1 ≤ N) (hz : z ≤ N)
    (h5 : N*(N+2) < (z+1)^5) (I : Finset ℕ)
    (hi : ∀ x ∈ I, N*N < x ∧ x < (N+1)*(N+1)) :
    ∑ x ∈ I, fifthFrontierScore N z x ≤ ((I.filter Nat.Prime).card : ℚ) := by
  calc
    _ ≤ ∑ x ∈ I, if x.Prime then (1 : ℚ) else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hl,hu⟩ := hi x hx
      exact fifth_frontier_prime_lower hN hl hu hz ((show x ≤ N*(N+2) by nlinarith).trans_lt h5)
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Apply the two-degree price on the generated wave and convert its
bound to the P-A count of the native ExactFlicker read. -/
theorem fifth_frontier_native_wave {N z n t : ℕ} (hN : 1 ≤ N) (hz : z ≤ N)
    (h5 : N*(N+2) < (z+1)^5) (ht : 1 ≤ t)
    (hi : ∀ r ∈ (generatedStage n).rawUnitCoset,
      N*N < (generatedStage n).primorial*t+r ∧
      (generatedStage n).primorial*t+r < (N+1)*(N+1)) :
    ∑ r ∈ (generatedStage n).rawUnitCoset,
      fifthFrontierScore N z (nativeFullFlickerRead n t r).physical ≤
      ((nativePAWaveLanes n t).card : ℚ) := by
  rw [native_pa_lanes_eq_prime_filter n t ht]
  calc
    _ ≤ ∑ r ∈ (generatedStage n).rawUnitCoset, if Nat.Prime
        ((generatedStage n).primorial*t+r) then (1 : ℚ) else 0 := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hl,hu⟩ := hi r hr
      exact fifth_frontier_prime_lower hN hl hu hz
        ((show (generatedStage n).primorial*t+r ≤ N*(N+2) by nlinarith).trans_lt h5)
    _ = _ := by rw [← Finset.sum_filter]; simp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
