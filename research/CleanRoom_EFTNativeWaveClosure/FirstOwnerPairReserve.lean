module

public import MediumOuterQuotient

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- A fifth label would already overflow the physical carrier. -/
theorem reserve_future_rank {N x q : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (h5 : N*(N+2) < q^5) :
    (futureLabels q (sharpFrontierSources N x)).card ≤ 4 := by
  let T := futureLabels q (sharpFrontierSources N x)
  have hx := Nat.zero_lt_of_lt hl
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at h5)
  have hT : T ⊆ x.primeFactors := by
    unfold T futureLabels sharpFrontierSources
    rw [← full_fold_proper_support hx hl.le]
    exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hprod : q^T.card ≤ ∏ a ∈ T, a := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun _ h => (Finset.mem_filter.mp h).2
  by_contra! hn
  have hdiv := (Finset.prod_dvd_prod_of_subset _ _ id hT).trans (Nat.prod_primeFactors_dvd x)
  have hh := (Nat.pow_le_pow_right hq (show 5 ≤ T.card from hn)).trans
    (hprod.trans (Nat.le_of_dvd hx hdiv))
  exact h5.not_ge (hh.trans (by nlinarith))

/-- At the fifth-power cut the lower product test on a pair is automatic. -/
theorem reserve_all_edges {N q : ℕ} {T : Finset ℕ}
    (h5 : N*(N+2) < q^5) (ht : ∀ a ∈ T, q ≤ a) :
    unliftedEdges N N q T = shortQuintetPairs T N := by
  apply Finset.filter_eq_self.mpr
  intro t hm
  obtain ⟨hs,htwo⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hm).1
  have hp : q^2 ≤ ∏ a ∈ t, a := by
    rw [← htwo,← Finset.prod_const]
    exact Finset.prod_le_prod fun a ha => ht a (hs ha)
  refine ⟨(Finset.mem_filter.mp hm).2,h5.trans_le ?_⟩
  rw [show q^5=q^2*q^2*q by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hp)

/-- Uniform even when the entire four-label graph is present. -/
theorem reserve_half_edges {T : Finset ℕ} (N : ℕ) (ht : T.card ≤ 4) :
    (shortQuintetPairs T N).card ≤ 2*(T.card-1) := by
  have hc : (shortQuintetPairs T N).card ≤ T.card.choose 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powersetCard _ _)
  apply hc.trans
  interval_cases h : T.card <;> norm_num [Nat.choose]

/-- Before the final head, charge each short pair once in a score
scaled by two. The price is positive exactly on the empty support. -/
theorem reserve_sign_iff {T : Finset ℕ} (N : ℕ) (ht : T.card ≤ 4) :
    0 < 2*(1-(T.card : ℤ)) + ((shortQuintetPairs T N).card : ℤ) ↔ T = ∅ := by
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty]
    have := Int.natCast_nonneg (shortQuintetPairs ∅ N).card
    simp only [iff_true,Nat.cast_zero]
    linarith
  · have h1 : 1 ≤ T.card := Finset.card_pos.mpr h
    have hh : ((shortQuintetPairs T N).card : ℤ) ≤ 2*((T.card-1 : ℕ) : ℤ) := by
      exact_mod_cast reserve_half_edges N ht
    rw [Nat.cast_sub h1,Nat.cast_one] at hh
    simp only [h.ne_empty,iff_false]
    linarith

/-- This count runs on the partial head, before any medium removal. -/
def earlyPairCount (N q y : ℕ) (S : Finset ℕ) : ℤ :=
  if ∀ a ∈ S, y < a then ((shortQuintetPairs (futureLabels q S) N).card : ℤ) else 0

/-- Preserve the entire signed credit on rows that no short pair sees. -/
def noPairCredit (N q y : ℕ) (S : Finset ℕ) : ℤ :=
  if shortQuintetPairs (futureLabels q S) N = ∅
    then ∑ p ∈ S, multipleFutureCredit q y S p else 0

theorem reserve_credit_split {N q y : ℕ} {S : Finset ℕ}
    (h5 : N*(N+2) < q^5) (hr : (futureLabels q S).card ≤ 4) :
    earlyPairCount N q y S + 2*noPairCredit N q y S ≤
      2*((∑ p ∈ S, multipleFutureCredit q y S p) + terminalPairs N q S) := by
  have h0 : 0 ≤ ∑ p ∈ S, multipleFutureCredit q y S p := by
    apply Finset.sum_nonneg
    intro a _
    unfold multipleFutureCredit
    split <;> simp
  have h1 : 0 ≤ terminalPairs N q S := by unfold terminalPairs; split <;> simp
  unfold earlyPairCount noPairCredit
  by_cases he : shortQuintetPairs (futureLabels q S) N = ∅
  · rw [ite_eq_left he,he,Finset.card_empty,Nat.cast_zero,ite_self]
    linarith
  rw [ite_eq_right he,mul_zero,add_zero]
  split
  next hc =>
    by_cases hf : ∀ a ∈ S, q ≤ a
    · have hT : futureLabels q S = S := Finset.filter_eq_self.mpr hf
      rw [hT,terminalPairs,ite_eq_left hf,reserve_all_edges h5 hf]
      linarith
    obtain ⟨a,ha,haq⟩ : ∃ a ∈ S, a < q := by simpa using hf
    have hne : S.Nonempty := ⟨a,ha⟩
    let p := S.min' hne
    have hp := S.min'_mem hne
    have hm : mediumOwner q y S p :=
      ⟨hc p hp,(S.min'_le a ha).trans_lt haq,fun i hi => S.min'_le i hi⟩
    have ha' : multipleFutureCredit q y S p ≤ ∑ i ∈ S, multipleFutureCredit q y S i := by
      refine Finset.single_le_sum (f := multipleFutureCredit q y S) ?_ hp
      intro i _
      unfold multipleFutureCredit
      split <;> simp
    rw [multipleFutureCredit,ite_eq_left hm] at ha'
    have hcap : ((shortQuintetPairs (futureLabels q S) N).card : ℤ) ≤
        2*(((futureLabels q S).card-1 : ℕ) : ℤ) := by exact_mod_cast reserve_half_edges N hr
    linarith
  next => linarith

theorem reserve_physical_lower {N y : ℕ} (I : Finset ℕ) (j n : ℕ)
    (hy : y < genPrimeAt (j+1)) (h5 : N*(N+2) < (genPrimeAt (j+1))^5)
    (hi : ∀ x ∈ I, N*N < x ∧ x < (N+1)*(N+1)) :
    let q := genPrimeAt (j+1)
    (∑ x ∈ I, let S := sharpFrontierSources N x
      2*(futureHeadRow N 0 q y S - (∑ p ∈ S, emptyFutureCost q y S p)
        + noPairCredit N q y S) + earlyPairCount N q y S) ≤
      2*(∑ x ∈ I, physicalPairRead N (genPrimeAt j) n x) := by
  intro q
  apply le_trans _ (mul_le_mul_of_nonneg_left (medium_physical_lower I j n hy hi)
    (show (0:ℤ) ≤ 2 by norm_num))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hh := reserve_credit_split (y := y) h5 (reserve_future_rank (hi x hx).1 (hi x hx).2 h5)
  dsimp only [q]
  linarith only [hh]

/-- Additional test for a triplet product. The medium label is
required to occur just once. The last factor can still be composite. -/
def ownerTriples (N q y x p : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  if mediumOwner q y S p ∧ ¬p ∣ x/p then
    (shortQuintetPairs (futureLabels q S) N).filter (fun t => p*(∏ a ∈ t, a) ≤ N)
  else ∅

theorem owner_triple_credit {N q x y : ℕ} {S : Finset ℕ}
    (hr : (futureLabels q S).card ≤ 4) :
    (∑ p ∈ S, ((ownerTriples N q y x p S).card : ℤ)) + 2*noPairCredit N q y S ≤
      2*∑ p ∈ S, multipleFutureCredit q y S p := by
  unfold noPairCredit
  by_cases he : shortQuintetPairs (futureLabels q S) N = ∅
  · simp [he,ownerTriples]
  rw [ite_eq_right he,mul_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  unfold ownerTriples multipleFutureCredit
  split
  next h =>
    rw [ite_eq_left h.1]
    have hh := (Finset.card_le_card (Finset.filter_subset
      (fun t : Finset ℕ => p*(∏ a ∈ t, a) ≤ N) (shortQuintetPairs (futureLabels q S) N))).trans
        (reserve_half_edges N hr)
    exact_mod_cast hh
  next => split <;> simp

/-- Convert a column hit back to the exact physical label sets.
A prefix-clear cofactor may have repeated primes above p. -/
theorem owner_triple_entry {N q x y p a b v : ℕ}
    (hl : N*N < x) (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hy : y < p) (hpq : p < q) (hqa : q ≤ a) (hab : a < b)
    (hsize : p*(a*b) ≤ N) (hx : x = p*(a*b)*v)
    (hc : ∀ i : ℕ, i.Prime → i ≤ p → ¬i ∣ v) :
    let S := sharpFrontierSources N x
    N < v ∧ p ∈ S ∧ ({a,b} : Finset ℕ) ∈ ownerTriples N q y x p S := by
  intro S
  have h0 := Nat.zero_lt_of_lt hl
  have hv : N < v := lt_of_not_ge fun hn =>
    hl.not_ge (hx.trans_le (Nat.mul_le_mul hsize hn))
  have hd : x/p = a*b*v := by
    rw [hx,mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have hpa := hpq.trans_le hqa
  have hpb := hpa.trans hab
  have hno : ∀ i : ℕ, i.Prime → i ≤ p → ¬i ∣ a*b*v := by
    intro i hi hip hi'
    rcases hi.dvd_mul.mp hi' with hiab | hiv
    · rcases hi.dvd_mul.mp hiab with hia | hib
      · exact (hip.trans_lt hpa).ne ((Nat.prime_dvd_prime_iff_eq hi ha).mp hia)
      · exact (hip.trans_lt hpb).ne ((Nat.prime_dvd_prime_iff_eq hi hb).mp hib)
    · exact hc i hi hip hiv
  have mem : ∀ i : ℕ, i ∈ S ↔ (i.Prime ∧ i ∣ x) ∧ i ≤ N := by
    intro i
    unfold S sharpFrontierSources
    rw [← full_fold_proper_support h0 hl.le,Finset.mem_filter,
      Nat.mem_primeFactors_of_ne_zero h0.ne']
  have hm : 0 < p*(a*b) := Nat.mul_pos hp.pos (Nat.mul_pos ha.pos hb.pos)
  have small : ∀ i : ℕ, i.Prime → i ∣ p*(a*b) → i ∈ S := by
    intro i hi hdiv
    exact (mem i).mpr ⟨⟨hi,hdiv.trans ⟨v,hx⟩⟩,(Nat.le_of_dvd hm hdiv).trans hsize⟩
  have hp' := small p hp (dvd_mul_right _ _)
  have ha' := small a ha ((dvd_mul_right a b).trans (dvd_mul_left _ _))
  have hb' := small b hb ((dvd_mul_left b a).trans (dvd_mul_left _ _))
  have ho : mediumOwner q y S p := by
    refine ⟨hy,hpq,?_⟩
    intro i hi
    obtain ⟨⟨hi0,hix⟩,_⟩ := (mem i).mp hi
    rw [hx,mul_assoc] at hix
    by_contra! hip
    exact hno i hi0 hip.le ((hi0.dvd_mul.mp hix).resolve_left
      (fun h => hip.ne ((Nat.prime_dvd_prime_iff_eq hi0 hp).mp h)))
  have hvp : ¬p ∣ x/p := by rw [hd]; exact hno p hp le_rfl
  have hsub : ({a,b} : Finset ℕ) ⊆ futureLabels q S :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨ha',hqa⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hb',hqa.trans hab.le⟩))
  have hp2 : (∏ i ∈ ({a,b} : Finset ℕ), i) = a*b := by simp [hab.ne]
  have hs : a*b ≤ N := (Nat.le_of_dvd hm (dvd_mul_left _ _)).trans hsize
  refine ⟨hv,hp',?_⟩
  rw [ownerTriples,ite_eq_left ⟨ho,hvp⟩,Finset.mem_filter,shortQuintetPairs,Finset.mem_filter,
    Finset.mem_powersetCard,hp2]
  exact ⟨⟨⟨hsub,by simp [hab.ne]⟩,hs⟩,hsize⟩

/-- The missing triprime credit is disjoint from both kinds of
short read. This holds for the whole range of q, even below the
fifth-power gate. -/
theorem proper_triprime_no_pair {N q x y p a b : ℕ}
    (hl : N*N < x) (hp : p ∈ sharpFrontierSources N x)
    (ha : a ∈ sharpFrontierSources N x) (hb : b ∈ sharpFrontierSources N x)
    (hy : y < p) (hpq : p < q) (hqa : q ≤ a) (hab : a < b) (hx : x = p*(a*b)) :
    let S := sharpFrontierSources N x
    earlyPairCount N q y S = 0 ∧ noPairCredit N q y S = 1 := by
  intro S
  have hpN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hlong : N < a*b :=
    lt_of_not_ge fun hn => hl.not_ge (hx.trans_le (Nat.mul_le_mul hpN hn))
  have hcases : ∀ t ∈ S, t = p ∨ t = a ∨ t = b := by
    intro t ht
    obtain ⟨htp,hxt,_⟩ := (Finset.mem_filter.mp ht).2
    rw [hx,htp.dvd_mul,htp.dvd_mul] at hxt
    rwa [Nat.prime_dvd_prime_iff_eq htp (Finset.mem_filter.mp hp).2.1,
      Nat.prime_dvd_prime_iff_eq htp (Finset.mem_filter.mp ha).2.1,
      Nat.prime_dvd_prime_iff_eq htp (Finset.mem_filter.mp hb).2.1] at hxt
  have hf : futureLabels q S = {a,b} := by
    ext t
    rw [futureLabels,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact fun ht => (hcases t ht.1).resolve_left (fun e => hpq.not_ge (e ▸ ht.2))
    · rintro (rfl|rfl)
      · exact ⟨ha,hqa⟩
      · exact ⟨hb,hqa.trans hab.le⟩
  have h2 : (futureLabels q S).card = 2 := by rw [hf]; simp [hab.ne]
  have hnil : shortQuintetPairs (futureLabels q S) N = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
    have he := Finset.eq_of_subset_of_card_le hs (h2.trans_le hc.ge)
    have hle := (Finset.mem_filter.mp ht).2
    apply hlong.not_ge
    simpa [he,hf,hab.ne] using hle
  have ho : mediumOwner q y S p := by
    refine ⟨hy,hpq,?_⟩
    intro t ht
    rcases hcases t ht with rfl|rfl|rfl
    · exact le_rfl
    · exact hpq.le.trans hqa
    · exact (hpq.le.trans hqa).trans hab.le
  constructor
  · simp [earlyPairCount,hnil]
  · rw [noPairCredit,ite_eq_left hnil,Finset.sum_eq_single_of_mem p hp]
    · rw [multipleFutureCredit,ite_eq_left ho,h2]
      norm_num
    · intro t ht hne
      unfold multipleFutureCredit
      exact ite_eq_right (fun h => hne (le_antisymm (h.2.2 p hp) (ho.2.2 t ht)))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
