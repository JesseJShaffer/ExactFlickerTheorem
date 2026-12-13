module

public import FirstOwnerPairReserve

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- Twice the signed lower bound with all no-pair marks retained. -/
def retainedHeadPrice (N q y : ℕ) (S : Finset ℕ) : ℤ :=
  2*(futureHeadRow N 0 q y S - (∑ p ∈ S, emptyFutureCost q y S p)
     + noPairCredit N q y S) + earlyPairCount N q y S

/-- Where there is no short pair, first ownership removes the
whole dependence on the intermediate head at every address. -/
theorem retained_empty_edges {N q y : ℕ} {S : Finset ℕ} (hy : y < q)
    (he : shortQuintetPairs (futureLabels q S) N = ∅) :
    retainedHeadPrice N q y S = 2*unliftedPrice N N q S := by
  have ht : terminalPairs N q S = 0 := by
    unfold terminalPairs
    split
    next hall =>
      rw [show futureLabels q S = S from Finset.filter_eq_self.mpr hall] at he
      simp [unliftedEdges,he]
    next => rfl
  rw [medium_row_balance hy,ht]
  simp [retainedHeadPrice,noPairCredit,earlyPairCount,he]

theorem retained_on_edges {N q y : ℕ} {S : Finset ℕ}
    (he : shortQuintetPairs (futureLabels q S) N ≠ ∅) :
    retainedHeadPrice N q y S =
      if ∀ p ∈ S, y < p then
        2*(1-((futureLabels q S).card : ℤ)) +
          ((shortQuintetPairs (futureLabels q S) N).card : ℤ)
      else 0 := by
  have ht : futureLabels q S ≠ ∅ := by
    intro h
    apply he
    simp [h,shortQuintetPairs]
  have hz : (∑ p ∈ S, emptyFutureCost q y S p) = 0 := by
    simp [emptyFutureCost,ht]
  rw [retainedHeadPrice,hz,noPairCredit,ite_eq_right he,earlyPairCount]
  simp only [futureHeadRow,zero_pair_gate,Finset.card_empty,Nat.cast_zero,add_zero,sub_zero]
  by_cases hc : ∀ p ∈ S, y < p
  · rw [ite_eq_left hc,ite_eq_left hc,ite_eq_left hc]
    rfl
  · rw [ite_eq_right hc,ite_eq_right hc,ite_eq_right hc]; ring

/-- Exact change along a fixed future list. Only a short pair
on the newly removed physical row can change the price. -/
theorem retained_step {N q y b : ℕ} {S : Finset ℕ} (hy : y ≤ b) (hb : b < q) :
    let T := futureLabels q S
    let C := shortQuintetPairs T N
    retainedHeadPrice N q b S - retainedHeadPrice N q y S =
      if C ≠ ∅ ∧ (∀ p ∈ S, y < p) ∧ ¬(∀ p ∈ S, b < p)
      then 2*((T.card : ℤ)-1)-(C.card : ℤ) else 0 := by
  intro T C
  by_cases he : C = ∅
  · rw [retained_empty_edges hb he,retained_empty_edges (hy.trans_lt hb) he,sub_self]
    simp [he]
  rw [retained_on_edges he,retained_on_edges he]
  by_cases hc : ∀ p ∈ S, b < p
  · have h : ∀ p ∈ S, y < p := fun p hp => hy.trans_lt (hc p hp)
    rw [ite_eq_left hc,ite_eq_left h,sub_self,ite_eq_right (fun e => e.2.2 hc)]
  by_cases h : ∀ p ∈ S, y < p
  · rw [ite_eq_right hc,ite_eq_left h,ite_eq_left ⟨he,h,hc⟩]
    dsimp only [C,T]
    ring
  rw [ite_eq_right hc,ite_eq_right h,sub_self,ite_eq_right (fun e => h e.2.1)]

theorem retained_gain_and_cap {N q y b : ℕ} {S : Finset ℕ} (hy : y ≤ b) (hb : b < q)
    (hr : (futureLabels q S).card ≤ 4) :
    0 ≤ retainedHeadPrice N q b S - retainedHeadPrice N q y S ∧
    retainedHeadPrice N q b S - retainedHeadPrice N q y S ≤
      5*(earlyPairCount N q y S - earlyPairCount N q b S) := by
  rw [retained_step hy hb]
  have hp : 0 ≤ earlyPairCount N q y S - earlyPairCount N q b S := by
    unfold earlyPairCount
    by_cases h : ∀ p ∈ S, b < p
    · have hh : ∀ p ∈ S, y < p := fun p hp => hy.trans_lt (h p hp)
      rw [ite_eq_left hh,ite_eq_left h,sub_self]
    · rw [ite_eq_right h]
      split <;> simp
  split
  next h =>
    obtain ⟨he,hc,hn⟩ := h
    have he' : 1 ≤ ((shortQuintetPairs (futureLabels q S) N).card : ℤ) := by
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he) :
        1 ≤ (shortQuintetPairs (futureLabels q S) N).card)
    have hn' : futureLabels q S ≠ ∅ := by
      intro h'
      apply he
      simp [h',shortQuintetPairs]
    have hs := mt (reserve_sign_iff N hr).mp hn'
    have hh : ((futureLabels q S).card : ℤ) ≤ 4 := by exact_mod_cast hr
    unfold earlyPairCount
    rw [ite_eq_left hc,ite_eq_right hn]
    constructor <;> linarith
  next => exact ⟨le_rfl,by linarith⟩

/-- No disjointness of different waves is needed on a single
physical carrier. Every intervening head step telescopes. -/
theorem retained_clip_growth {N q y b : ℕ} (I : Finset ℕ)
    (hy : y ≤ b) (hb : b < q) (h5 : N*(N+2) < q^5)
    (hi : ∀ x ∈ I, N*N < x ∧ x < (N+1)*(N+1)) :
    let price := fun j => ∑ x ∈ I, retainedHeadPrice N q j (sharpFrontierSources N x)
    let count := fun j => ∑ x ∈ I, earlyPairCount N q j (sharpFrontierSources N x)
    price y ≤ price b ∧ price b - price y ≤ 5*(count y-count b) := by
  intro price count
  have h := fun x hx => retained_gain_and_cap (N := N) hy hb
    (reserve_future_rank (hi x hx).1 (hi x hx).2 h5)
  constructor
  · exact Finset.sum_le_sum fun x hx => sub_nonneg.mp (h x hx).1
  · dsimp only [price,count]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => (h x hx).2

/-- For the original full-pair price, the net first-owner loss
dominates the initial price minus any partial clear count. -/
theorem forced_head_removal {N C q y x : ℕ} (w : ℕ) (hy : y < q)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    let S := sharpFrontierSources N x
    futureHeadRow N C q y S - (if ∀ p ∈ S, w < p then (1:ℤ) else 0) ≤
      ∑ p ∈ S, headOwnerLoss N C q y S p := by
  intro S
  rw [partial_head_first_owner hy]
  suffices unliftedPrice N C q S ≤ (if ∀ p ∈ S, w < p then (1:ℤ) else 0) by linarith
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he,unliftedPrice,unliftedEdges,shortQuintetPairs]
  have h0 : unliftedPrice N C q S ≤ 0 := by
    unfold unliftedPrice
    split
    next h =>
      have hcap := (Nat.add_le_add_right (Finset.card_le_card (unlifted_safe
        (N := N) (C := C) hu h)) 1).trans (complementary_pair_budget hl hu he)
      have hz : ((unliftedEdges N C q S).card : ℤ)+1 ≤ (S.card : ℤ) := by
        exact_mod_cast hcap
      linarith
    next => exact le_rfl
  exact h0.trans (by split <;> norm_num)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
