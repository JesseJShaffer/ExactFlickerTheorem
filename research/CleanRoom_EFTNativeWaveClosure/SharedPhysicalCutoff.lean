module

public import SmoothedShadowPairing

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def bankProductThrough (S : Finset ℕ) (r : ℕ) : ℕ :=
  ∏ p ∈ S.filter (fun p => p ≤ r), p

def bankProductBefore (S : Finset ℕ) (r : ℕ) : ℕ :=
  ∏ p ∈ S.filter (fun p => p < r), p

def firstBankProductCrossing (S : Finset ℕ) (T r : ℕ) : Prop :=
  r ∈ S ∧ bankProductBefore S r ≤ T ∧ T < bankProductThrough S r

/-- The prefix before the crossing label omits exactly that label. -/
theorem bank_product_through_eq {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) :
    bankProductThrough S r = r * bankProductBefore S r := by
  unfold bankProductThrough bankProductBefore
  have h : S.filter (fun p => p ≤ r) = insert r (S.filter (fun p => p < r)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun hp => hp.2.lt_or_eq.elim (fun hl => Or.inr ⟨hp.1, hl⟩) Or.inl,
      fun hp => hp.elim (fun he => ⟨he.symm ▸ hr, he.le⟩) (fun hl => ⟨hl.1, hl.2.le⟩)⟩
  rw [h, Finset.prod_insert (by simp)]

/-- The first prefix crossing a positive threshold is uniquely
determined by the ordered bank support. -/
theorem first_bank_product_crossing_exists_unique {S : Finset ℕ} {T : ℕ}
    (hT : 1 ≤ T) (hpos : ∀ p ∈ S, 1 ≤ p) (hfull : T < ∏ p ∈ S, p) :
    ∃! r, firstBankProductCrossing S T r := by
  have hS : S.Nonempty := by
    by_contra! he
    rw [he, Finset.prod_empty] at hfull
    exact (not_lt_of_ge hT) hfull
  let A := S.filter (fun p => T < bankProductThrough S p)
  have hA : A.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩⟩
    have hfilter : S.filter (fun p => p ≤ S.max' hS) = S :=
      Finset.filter_true_of_mem fun p hp => Finset.le_max' S p hp
    simpa only [bankProductThrough, hfilter] using hfull
  let r := A.min' hA
  obtain ⟨hrS, hr⟩ := Finset.mem_filter.mp (Finset.min'_mem A hA)
  have hpre : bankProductBefore S r ≤ T := by
    by_contra! he
    let S₀ := S.filter (fun p => p < r)
    have hS₀ : S₀.Nonempty := by
      by_contra! hnil
      change T < ∏ p ∈ S₀, p at he
      rw [hnil, Finset.prod_empty] at he
      exact (not_lt_of_ge hT) he
    let s := S₀.max' hS₀
    have hs : s ∈ S₀ := Finset.max'_mem S₀ hS₀
    have hsr : s < r := (Finset.mem_filter.mp hs).2
    have hfilter : S.filter (fun p => p ≤ s) = S₀ := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpS, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpS, hle.trans_lt hsr⟩
      · intro hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, Finset.le_max' S₀ p hp⟩
    have hsA : s ∈ A := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
      by simpa only [bankProductThrough, hfilter, bankProductBefore, S₀] using he⟩
    exact (not_lt_of_ge (Finset.min'_le A s hsA)) hsr
  refine ⟨r, ⟨hrS, hpre, hr⟩, fun s hs => ?_⟩
  have hrs : r ≤ s := Finset.min'_le A s (Finset.mem_filter.mpr ⟨hs.1, hs.2.2⟩)
  by_contra! hsr
  have hsub : S.filter (fun p => p ≤ r) ⊆ S.filter (fun p => p < s) := by
    intro p hp
    obtain ⟨hpS, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, hle.trans_lt (hrs.lt_of_ne hsr.symm)⟩
  have hmul : bankProductThrough S r ≤ bankProductBefore S s :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp _ => hpos p (Finset.mem_filter.mp hp).1)
  exact (not_lt_of_ge (hmul.trans hs.2.1)) hr

/-- The first factor in the rectangular product is bounded by the
crossing label times the threshold. Every factor of the second
product is strictly later in the same support. -/
theorem first_bank_product_crossing_split {S : Finset ℕ} {T K r : ℕ}
    (hK : ∀ p ∈ S, p ≤ K) (hr : firstBankProductCrossing S T r) :
    T < bankProductThrough S r ∧ bankProductThrough S r ≤ K * T ∧
      bankProductThrough S r * (∏ p ∈ S.filter (fun p => r < p), p) = ∏ p ∈ S, p := by
  refine ⟨hr.2.2, ?_, ?_⟩
  · rw [bank_product_through_eq hr.1]
    exact Nat.mul_le_mul (hK r hr.1) hr.2.1
  · simpa only [bankProductThrough, not_le, id_eq] using
      Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ r) id

def nonbankPrimeLabels (K x : ℕ) : Finset ℕ :=
  x.primeFactors.filter (fun p => K < p)

private theorem short_quotient_label_card {v K : ℕ} (hv : 0 < v)
    (hshort : v < (K + 1) ^ 2) : (nonbankPrimeLabels K v).card ≤ 1 := by
  let R := nonbankPrimeLabels K v
  have hp : (K + 1) ^ R.card ≤ ∏ p ∈ R, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hmem => (Finset.mem_filter.mp hmem).2
  have hr : (∏ p ∈ R, p) ∣ v :=
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd v)
  by_contra! htwo
  exact (not_lt_of_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos K) htwo).trans
      (hp.trans (Nat.le_of_dvd hv hr)))) hshort

/-- The shared physical cutoff confines higher prime labels by
counting them on the actual quotient fibre. -/
theorem shared_cutoff_nonbank_labels_le {K m v : ℕ} (hm : 0 < m) (hv : 0 < v)
    (hshort : v < (K + 1) ^ 2) :
    (nonbankPrimeLabels K (m * v)).card ≤ (nonbankPrimeLabels K m).card + 1 := by
  unfold nonbankPrimeLabels
  rw [Nat.primeFactors_mul hm.ne' hv.ne', Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (short_quotient_label_card hv hshort) _)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
