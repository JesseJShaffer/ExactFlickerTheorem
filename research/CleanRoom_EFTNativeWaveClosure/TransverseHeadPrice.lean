module

public import PartialHeadGeode
public import Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
  (primeFactorsList_length_le_of_lt_pow)

@[expose] public section

/-- The first label is below q. Any later hit at or above q survives
the quotient by this label, including when p has large valuation. -/
def futureLabels (q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun a => q ≤ a)

theorem future_label_quotient {N x p a q : ℕ} (hl : N*N < x)
    (hp : p ∈ sharpFrontierSources N x) (hpq : p < q) :
    a ∈ futureLabels q (sharpFrontierSources N x) ↔
      a.Prime ∧ q ≤ a ∧ a ≤ N ∧ a ∣ x/p := by
  have hx : 0 < x := Nat.zero_lt_of_lt hl
  have hd := (Finset.mem_filter.mp hp).2
  have h := Nat.mul_div_cancel' hd.2.1
  rw [futureLabels,sharpFrontierSources,← full_fold_proper_support hx hl.le]
  simp only [Finset.mem_filter,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨ha,hax,_⟩,han⟩,hq⟩
    refine ⟨ha,hq,han,?_⟩
    have ha' : a ∣ p*(x/p) := h.symm ▸ hax
    rcases ha.dvd_mul.mp ha' with hap|hav
    · exact False.elim ((hpq.trans_le hq).not_ge (Nat.le_of_dvd hd.1.pos hap))
    · exact hav
  · rintro ⟨ha,hq,han,hav⟩
    exact ⟨⟨⟨ha,hav.trans (Nat.div_dvd_of_dvd hd.2.1),hx.ne'⟩,han⟩,hq⟩

private theorem owner_subset_product {N x p q : ℕ} {T : Finset ℕ}
    (hl : N*N < x) (hp : p ∈ sharpFrontierSources N x) (hpq : p < q)
    (ht : T ⊆ futureLabels q (sharpFrontierSources N x)) :
    p * (∏ a ∈ T, a) ∣ x := by
  have hx := Nat.zero_lt_of_lt hl
  have hn : p ∉ T := fun h => hpq.not_ge (Finset.mem_filter.mp (ht h)).2
  have hs : insert p T ⊆ sharpFrontierSources N x :=
    Finset.insert_subset hp (ht.trans (Finset.filter_subset _ _))
  rw [sharpFrontierSources,← full_fold_proper_support hx hl.le] at hs
  rw [show p * (∏ a ∈ T, a) = ∏ a ∈ insert p T, a by rw [Finset.prod_insert hn]]
  exact (Finset.prod_dvd_prod_of_subset _ _ id (hs.trans (Finset.filter_subset _ _))).trans
    (Nat.prod_primeFactors_dvd x)

/-- A whole range of head cuts has bounded total depth, with powers
counted at their true multiplicity. -/
theorem partial_head_depth {N x y k : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hy : y ≤ N)
    (hr : N < (y+1)^k) (hc : ∀ p ∈ sharpFrontierSources N x, y < p) :
    x.primeFactorsList.length < k+k := by
  have hx := Nat.zero_lt_of_lt hl
  have hmin : ∀ a : ℕ, a.Prime → a ∣ x → y+1 ≤ a := by
    intro a ha hd
    rcases le_or_gt a N with h|h
    · apply hc a
      rw [sharpFrontierSources,← full_fold_proper_support hx hl.le]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ha,hd,hx.ne'⟩,h⟩
    · exact hy.trans_lt h
  have hbound : x < (y+1)^(k+k) := by
    rw [pow_add]
    exact hu.trans_le (Nat.mul_le_mul hr hr)
  have hk : 1 ≤ k+k := by
    by_contra! h
    have hk0 : k = 0 := by linarith
    rw [hk0,zero_add,pow_zero] at hbound
    linarith
  have ht : x < (y+1)^(k+k-1+1) := by rwa [Nat.sub_add_cancel hk]
  have := primeFactorsList_length_le_of_lt_pow hx hmin ht
  linarith [Nat.sub_add_cancel hk]

/-- Even with a missing medium band, four distinct future labels
leave no unobserved cofactor on a first-owner row. -/
theorem four_future_exact {N x y p q : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hy : y ≤ N)
    (hroom : N < (y+1)*(q*q)) (hp : p ∈ sharpFrontierSources N x)
    (hpq : p < q) (hc : ∀ a ∈ sharpFrontierSources N x, y < a)
    (h4 : 4 ≤ (futureLabels q (sharpFrontierSources N x)).card) :
    (futureLabels q (sharpFrontierSources N x)).card = 4 ∧
    x = p * (∏ a ∈ futureLabels q (sharpFrontierSources N x), a) := by
  let T := futureLabels q (sharpFrontierSources N x)
  have hx := Nat.zero_lt_of_lt hl
  have hp' : y+1 ≤ p := hc p hp
  obtain ⟨b,hb⟩ := owner_subset_product hl hp hpq (Finset.Subset.refl T)
  have hT : q^T.card ≤ ∏ a ∈ T, a := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun a ha => (Finset.mem_filter.mp ha).2
  have hq : y+1 ≤ q := hp'.trans hpq.le
  have hq0 : 0 < q := Nat.zero_lt_of_lt hpq
  have hlow : (y+1)*(q*q)*( (y+1)*(q*q)) ≤ x → False :=
    fun hn => hu.not_ge ((Nat.mul_le_mul hroom hroom).trans hn)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; exact hx.ne' hb)
  have hb1 : b = 1 := by
    by_contra hne
    have hm : y+1 ≤ b.minFac := by
      rcases le_or_gt b.minFac N with h|h
      · apply hc b.minFac
        have hd : b ∣ x := ⟨p * (∏ a ∈ T, a),by rw [hb,mul_comm]⟩
        rw [sharpFrontierSources,← full_fold_proper_support hx hl.le]
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime hne,(Nat.minFac_dvd b).trans hd,hx.ne'⟩,h⟩
      · exact hy.trans_lt h
    apply hlow
    rw [hb,show (y+1)*(q*q)*((y+1)*(q*q)) = (y+1)*q^4*(y+1) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hp' ((Nat.pow_le_pow_right hq0 h4).trans hT))
      (hm.trans (Nat.le_of_dvd hb0 (Nat.minFac_dvd b)))
  rw [hb1,mul_one] at hb
  refine ⟨le_antisymm ?_ h4,hb⟩
  by_contra! h5
  apply hlow
  rw [hb,show (y+1)*(q*q)*((y+1)*(q*q)) = (y+1)*(q^4*(y+1)) by ring]
  exact Nat.mul_le_mul hp' ((Nat.mul_le_mul_left (q^4) hq).trans
    ((Nat.pow_le_pow_right hq0 (show 5 ≤ T.card from h5)).trans hT))


def lowFuture (N : ℕ) (T : Finset ℕ) := T.filter (fun a => a*a ≤ N)
def highFuture (N : ℕ) (T : Finset ℕ) := T.filter (fun b => N < b*b)

/-- Two labels on each side of the square cut would give
p*a*c and b*d both strictly past N on the same row. -/
theorem future_sides_thin {N x p q : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hp : p ∈ sharpFrontierSources N x) (hpq : p < q) (hroom : N < p*(q*q)) :
    let T := futureLabels q (sharpFrontierSources N x)
    (lowFuture N T).card ≤ 1 ∨ (highFuture N T).card ≤ 1 := by
  intro T
  by_contra! h
  obtain ⟨A,ha,h2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (lowFuture N T).card from h.1)
  obtain ⟨B,hb,h3⟩ := Finset.exists_subset_card_eq (show 2 ≤ (highFuture N T).card from h.2)
  have hat : A ⊆ T := ha.trans (Finset.filter_subset _ _)
  have hbt : B ⊆ T := hb.trans (Finset.filter_subset _ _)
  have hab : Disjoint A B := Finset.disjoint_left.mpr fun _ ai bi =>
    (Finset.mem_filter.mp (hb bi)).2.not_ge (Finset.mem_filter.mp (ha ai)).2
  have hv := Nat.le_of_dvd (Nat.zero_lt_of_lt hl)
    (owner_subset_product hl hp hpq (Finset.union_subset hat hbt))
  rw [Finset.prod_union hab,← mul_assoc] at hv
  have hA : q*q ≤ ∏ a ∈ A, a := by
    rw [← pow_two,← h2,← Finset.prod_const]
    exact Finset.prod_le_prod fun a h => (Finset.mem_filter.mp (hat h)).2
  have hB : N < ∏ b ∈ B, b := by
    obtain ⟨b,c,hbc,rfl⟩ := Finset.card_eq_two.mp h3
    have hb' := (Finset.mem_filter.mp (hb (show b ∈ ({b,c} : Finset ℕ) by simp))).2
    have hc' := (Finset.mem_filter.mp (hb (show c ∈ ({b,c} : Finset ℕ) by simp))).2
    rw [Finset.prod_pair hbc]
    rcases le_total b c with h|h
    · exact hb'.trans_le (Nat.mul_le_mul_left _ h)
    · exact hc'.trans_le (Nat.mul_le_mul_right _ h)
  exact hu.not_ge ((Nat.mul_le_mul (hroom.trans_le (Nat.mul_le_mul_left _ hA)) hB).trans hv)

/-- Retain just those short pairs that straddle the square partition. -/
def transverseEdges (N q : ℕ) (T : Finset ℕ) :=
  (unliftedEdges N N q T).filter (fun t =>
    ∃ a ∈ t, a*a ≤ N ∧ ∃ b ∈ t, N < b*b)

theorem transverse_edge_budget {N q : ℕ} {T : Finset ℕ}
    (ht : T.Nonempty)
    (hc : (lowFuture N T).card ≤ 1 ∨ (highFuture N T).card ≤ 1) :
    (transverseEdges N q T).card + 1 ≤ T.card := by
  let A := lowFuture N T
  let B := highFuture N T
  have hsub : transverseEdges N q T ⊆
      (A ×ˢ B).image (fun ab => ({ab.1,ab.2} : Finset ℕ)) := by
    intro t hm
    obtain ⟨he,a,ha,hl,b,hb,hu⟩ := Finset.mem_filter.mp hm
    obtain ⟨hs,h2⟩ := Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hn : a ≠ b := by rintro rfl; exact hu.not_ge hl
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hs ha,hl⟩,Finset.mem_filter.mpr ⟨hs hb,hu⟩⟩,?_⟩
    exact Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb])
      (by simp [h2,hn])
  have hh := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product] at hh
  have hsplit : A.card + B.card = T.card := by
    simpa only [A,B,lowFuture,highFuture,not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun a => a*a ≤ N)
  have hpos := Finset.card_pos.mpr ht
  change A.card ≤ 1 ∨ B.card ≤ 1 at hc
  rcases hc with h|h
  · interval_cases e : A.card <;> simp only [zero_mul,one_mul] at hh <;> linarith
  · interval_cases e : B.card <;> simp only [mul_zero,mul_one] at hh <;> linarith

theorem medium_cross_positive_iff {N x p q : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hp : p ∈ sharpFrontierSources N x) (hpq : p < q) (hroom : N < p*(q*q)) :
    let T := futureLabels q (sharpFrontierSources N x)
    0 < 1 - (T.card : ℤ) + ((transverseEdges N q T).card : ℤ) ↔ T = ∅ := by
  intro T
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h, Finset.card_empty]
    simp only [iff_true, Nat.cast_zero, sub_zero]; positivity
  · have hh := transverse_edge_budget (q := q) h (future_sides_thin hl hu hp hpq hroom)
    exact iff_of_false (by linarith) h.ne_empty


/-- A medium owner is selected only at its first proper hit. -/
abbrev mediumOwner (q y : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  y < p ∧ p < q ∧ ∀ a ∈ S, p ≤ a

def emptyFutureCost (q y : ℕ) (S : Finset ℕ) (p : ℕ) : ℤ :=
  if mediumOwner q y S p ∧ futureLabels q S = ∅ then 1 else 0

def multipleFutureCredit (q y : ℕ) (S : Finset ℕ) (p : ℕ) : ℤ :=
  if mediumOwner q y S p then (((futureLabels q S).card - 1 : ℕ) : ℤ) else 0

def terminalPairs (N q : ℕ) (S : Finset ℕ) : ℤ :=
  if ∀ a ∈ S, q ≤ a then ((unliftedEdges N N q S).card : ℤ) else 0

theorem zero_pair_gate (N q : ℕ) (S : Finset ℕ) :
    unliftedEdges N 0 q S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨_,hle,hlt⟩ := Finset.mem_filter.mp ht
  rw [Nat.eq_zero_of_le_zero hle,zero_mul,zero_mul] at hlt
  exact Nat.not_lt_zero _ hlt

theorem medium_owner_charge (N q y p : ℕ) (S : Finset ℕ) :
    headOwnerLoss N 0 q y S p = emptyFutureCost q y S p - multipleFutureCredit q y S p := by
  unfold emptyFutureCost multipleFutureCredit headOwnerLoss
  unfold mediumOwner
  by_cases h : y < p ∧ p < q ∧ ∀ a ∈ S, p ≤ a
  · have hc : ∀ a ∈ S, y < a := fun a ha => h.1.trans_le (h.2.2 a ha)
    rw [ite_eq_left h,ite_eq_left h,futureHeadRow,ite_eq_left hc,zero_pair_gate,
      Finset.card_empty,Nat.cast_zero,add_zero]
    change 1 - ((futureLabels q S).card : ℤ) = _
    rcases (futureLabels q S).eq_empty_or_nonempty with he|he
    · rw [ite_eq_left ⟨h,he⟩,he]
      norm_num
    · have ht : 1 ≤ (futureLabels q S).card := Finset.card_pos.mpr he
      rw [ite_eq_right (fun e => he.ne_empty e.2),Nat.cast_sub ht]
      norm_num
  · simp [h]

/-- Defer every pair until after the medium-owner subtraction.
Only rows clear through the full head then pay for pairs. -/
theorem medium_row_balance {q y : ℕ} (hy : y < q) (N : ℕ) (S : Finset ℕ) :
    unliftedPrice N N q S =
      futureHeadRow N 0 q y S -
      (∑ p ∈ S, emptyFutureCost q y S p) +
      (∑ p ∈ S, multipleFutureCredit q y S p) + terminalPairs N q S := by
  have h := partial_head_first_owner (N := N) (C := 0) hy S
  have hcharge : (∑ p ∈ S, headOwnerLoss N 0 q y S p) =
      (∑ p ∈ S, emptyFutureCost q y S p) - (∑ p ∈ S, multipleFutureCredit q y S p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => medium_owner_charge N q y p S
  rw [h,hcharge]
  unfold unliftedPrice terminalPairs
  rw [zero_pair_gate]
  simp only [Finset.card_empty,Nat.cast_zero]; split <;> ring

/-- The same physical marks and all assigned credits pass into the
generated-stage prime price, on any clipped set of addresses. -/
theorem medium_physical_lower {N y : ℕ} (I : Finset ℕ) (j n : ℕ)
    (hy : y < genPrimeAt (j+1)) (hi : ∀ x ∈ I, N*N < x ∧ x < (N+1)*(N+1)) :
    let q := genPrimeAt (j+1)
    (∑ x ∈ I, let S := sharpFrontierSources N x
      futureHeadRow N 0 q y S - (∑ p ∈ S, emptyFutureCost q y S p) +
      (∑ p ∈ S, multipleFutureCredit q y S p) + terminalPairs N q S) ≤
      ∑ x ∈ I, physicalPairRead N (genPrimeAt j) n x := by
  intro q
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← medium_row_balance hy]
  exact unlifted_native_lower N j n (hi x hx).1 (hi x hx).2


/-- The decimal cut 9/20 needs only the tenth-root head here. -/
theorem medium_transverse_room {N p q : ℕ} (hN : 0 < N)
    (hp : N < p^10) (hq : N^9 < q^20) : N < p*(q*q) := by
  have hpp : 0 < p^10 := hN.trans hp
  have hs : N^10 < (p*(q*q))^10 := by
    calc
      N^10 = N * N^9 := by ring
      _ ≤ p^10 * N^9 := Nat.mul_le_mul_right _ hp.le
      _ < p^10 * q^20 := Nat.mul_lt_mul_of_pos_left hq hpp
      _ = (p*(q*q))^10 := by ring
  exact lt_of_not_ge (fun h => hs.not_ge (Nat.pow_le_pow_left h 10))

/-- The same row at two partial heads. Their difference retains the
sign of each removed column and is independent of the final pair gate. -/
theorem medium_interval_transfer {q y b : ℕ} (hy : y ≤ b) (hb : b < q) (N : ℕ)
    (S : Finset ℕ) :
    futureHeadRow N 0 q y S - futureHeadRow N 0 q b S =
      ∑ p ∈ S, if p ≤ b then
        emptyFutureCost q y S p - multipleFutureCredit q y S p else 0 := by
  rw [partial_head_first_owner (hy.trans_lt hb),partial_head_first_owner hb,
    add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← medium_owner_charge N]
  by_cases h : p ≤ b
  · rw [ite_eq_left h]
    simp [headOwnerLoss,h.not_gt]
  · rw [ite_eq_right h]
    have hbp := lt_of_not_ge h
    have hpy := hy.trans_lt hbp
    by_cases hmin : ∀ t ∈ S, p ≤ t
    · have hc : ∀ a ∈ S, b < a := fun a ha => hbp.trans_le (hmin a ha)
      have hc' : ∀ a ∈ S, y < a := fun a ha => hy.trans_lt (hc a ha)
      simp only [headOwnerLoss,ite_eq_left hc,ite_eq_left hc',hbp,hpy,true_and,
        futureHeadRow,sub_self]
    · simp [headOwnerLoss,hmin]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
