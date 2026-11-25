import MURClosure.ShortCreditUnion

/-!
# Disjoint veto owners and grouped short-window credit

Each excluded physical cofactor has one least selected veto owner.
A chosen block of earlier sources is handled jointly before the remaining
sources are charged. The grouped floor preserves the previous floor and
retains exact small-period windows; no positive target margin is assumed.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (mem_derivedGeneratorFinset_iff_prime)

/-- All actual earlier-source vetoes on one raw physical credit row. -/
def shortVetoUnion (E L U p ell : ℕ) : Finset ℕ :=
  (shortCreditVetoSources E p ell).biUnion (shortCreditVeto E L U p ell)

/-- One exclusion is charged to its least selected earlier veto source. -/
def firstSelectedVetoRow (E L U p ell t : ℕ) : Finset ℕ :=
  shortCreditVeto E L U p ell t \
    ((shortCreditVetoSources E p ell).filter (fun u => u < t)).biUnion
      (shortCreditVeto E L U p ell)

/-- Distinct earlier sources have disjoint first-veto rows. -/
theorem firstSelectedVetoRows_disjoint (E L U p ell : ℕ) {t u : ℕ}
    (ht : t ∈ shortCreditVetoSources E p ell)
    (hu : u ∈ shortCreditVetoSources E p ell) (hne : t ≠ u) :
    Disjoint (firstSelectedVetoRow E L U p ell t)
      (firstSelectedVetoRow E L U p ell u) := by
  apply Finset.disjoint_left.mpr
  intro k hkt hku
  obtain ⟨hktV, hnotT⟩ := Finset.mem_sdiff.mp hkt
  obtain ⟨hkuV, hnotU⟩ := Finset.mem_sdiff.mp hku
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnotU (Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩, hktV⟩)
  · exact hnotT (Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hu, hgt⟩, hkuV⟩)

/-- Least-veto ownership is an exact partition of the physical exclusion union. -/
theorem shortVetoUnion_eq_firstVetoRows (E L U p ell : ℕ) :
    shortVetoUnion E L U p ell =
      (shortCreditVetoSources E p ell).biUnion (firstSelectedVetoRow E L U p ell) := by
  ext k
  constructor
  · intro hk
    obtain ⟨t, ht, hkt⟩ := Finset.mem_biUnion.mp hk
    let H := (shortCreditVetoSources E p ell).filter
      (fun u => k ∈ shortCreditVeto E L U p ell u)
    have hH : H.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hkt⟩⟩
    let u := H.min' hH
    obtain ⟨hu, hku⟩ := Finset.mem_filter.mp (Finset.min'_mem H hH)
    refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_sdiff.mpr ⟨hku, ?_⟩⟩
    intro hbad
    obtain ⟨v, hv, hkv⟩ := Finset.mem_biUnion.mp hbad
    obtain ⟨hvT, hvu⟩ := Finset.mem_filter.mp hv
    have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hvT, hkv⟩
    exact hvu.not_ge (Finset.min'_le H v hvH)
  · intro hk
    obtain ⟨t, ht, hkt⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨t, ht, (Finset.mem_sdiff.mp hkt).1⟩

/-- The sum charges every removed address exactly once. -/
theorem card_shortVetoUnion_eq_sum (E L U p ell : ℕ) :
    (shortVetoUnion E L U p ell).card =
      ∑ t ∈ shortCreditVetoSources E p ell, (firstSelectedVetoRow E L U p ell t).card := by
  rw [shortVetoUnion_eq_firstVetoRows]
  exact Finset.card_biUnion (fun t ht u hu hne =>
    firstSelectedVetoRows_disjoint E L U p ell ht hu hne)

private theorem shortVetoUnion_subset_raw (E L U p ell : ℕ) :
    shortVetoUnion E L U p ell ⊆ shortCreditRaw E L U p ell := by
  intro k hk
  obtain ⟨t, _, hkt⟩ := Finset.mem_biUnion.mp hk
  exact (Finset.mem_filter.mp hkt).1

/-- Exact owned-credit and exclusion-owner conservation on the original raw row. -/
theorem jointProperCredit_firstVeto_balance (E L U p ell : ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    (jointProperCredit E L U p ell).card +
      ∑ t ∈ shortCreditVetoSources E p ell, (firstSelectedVetoRow E L U p ell t).card =
        (shortCreditRaw E L U p ell).card := by
  rw [← card_shortVetoUnion_eq_sum,
    jointProperCredit_eq_shortCreditRaw_sdiff E L U p ell hp5 hell]
  exact Finset.card_sdiff_add_card_eq_card (shortVetoUnion_subset_raw E L U p ell)

/-- Only true veto sources from the chosen block are incorporated. -/
def shortBlockSources (E p ell : ℕ) (B : Finset ℕ) : Finset ℕ :=
  shortCreditVetoSources E p ell ∩ B

/-- Raw incidence after the chosen earlier-source block is removed jointly. -/
def shortBlockRaw (E L U p ell : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (shortCreditRaw E L U p ell).filter
    (fun k => ∀ t ∈ shortBlockSources E p ell B, ¬ t ∣ k)

/-- A remaining source is charged only on block-cleared positions. -/
def shortBlockVeto (E L U p ell : ℕ) (B : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (shortBlockRaw E L U p ell B).filter (fun k => t ∣ k)

/-- Grouped credit lower bound, with one-sided truncation after the remaining veto sum. -/
def shortBlockLowerBound (E L U p ell : ℕ) (B : Finset ℕ) : ℕ :=
  (shortBlockRaw E L U p ell B).card -
    ∑ t ∈ shortCreditVetoSources E p ell \ B, (shortBlockVeto E L U p ell B t).card

/-- The grouped filter removes exactly the union of its physical veto rows. -/
theorem shortBlockRaw_eq_sdiff (E L U p ell : ℕ) (B : Finset ℕ) :
    shortBlockRaw E L U p ell B =
      shortCreditRaw E L U p ell \
        (shortBlockSources E p ell B).biUnion (shortCreditVeto E L U p ell) := by
  ext k
  simp only [shortBlockRaw, shortCreditVeto, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨hk, hclear⟩
    refine ⟨hk, ?_⟩
    rintro ⟨t, ht, _, hdiv⟩
    exact hclear t ht hdiv
  · rintro ⟨hk, hnot⟩
    refine ⟨hk, ?_⟩
    intro t ht hdiv
    exact hnot ⟨t, ht, hk, hdiv⟩

/-- All actual owned credit survives each chosen block. -/
theorem jointProperCredit_subset_shortBlockRaw (E L U p ell : ℕ) (B : Finset ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    jointProperCredit E L U p ell ⊆ shortBlockRaw E L U p ell B := by
  rw [jointProperCredit_eq_shortCreditRaw_sdiff E L U p ell hp5 hell,
    shortBlockRaw_eq_sdiff]
  intro k hk
  obtain ⟨hkR, hnot⟩ := Finset.mem_sdiff.mp hk
  refine Finset.mem_sdiff.mpr ⟨hkR, ?_⟩
  intro hbad
  obtain ⟨t, ht, hkt⟩ := Finset.mem_biUnion.mp hbad
  exact hnot (Finset.mem_biUnion.mpr ⟨t, (Finset.mem_inter.mp ht).1, hkt⟩)

/-- Exact decomposition after the grouped block; no source is dropped. -/
theorem jointProperCredit_eq_shortBlockRaw_sdiff (E L U p ell : ℕ) (B : Finset ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    jointProperCredit E L U p ell =
      shortBlockRaw E L U p ell B \
        (shortCreditVetoSources E p ell \ B).biUnion (shortBlockVeto E L U p ell B) := by
  rw [jointProperCredit_eq_shortCreditRaw_sdiff E L U p ell hp5 hell]
  ext k
  constructor
  · intro hk
    obtain ⟨hkR, hnot⟩ := Finset.mem_sdiff.mp hk
    have hkG : k ∈ shortBlockRaw E L U p ell B := by
      refine Finset.mem_filter.mpr ⟨hkR, ?_⟩
      intro t ht hdiv
      exact hnot (Finset.mem_biUnion.mpr
        ⟨t, (Finset.mem_inter.mp ht).1, Finset.mem_filter.mpr ⟨hkR, hdiv⟩⟩)
    refine Finset.mem_sdiff.mpr ⟨hkG, ?_⟩
    intro hbad
    obtain ⟨t, ht, hkt⟩ := Finset.mem_biUnion.mp hbad
    exact hnot (Finset.mem_biUnion.mpr ⟨t, (Finset.mem_sdiff.mp ht).1,
      Finset.mem_filter.mpr ⟨hkR, (Finset.mem_filter.mp hkt).2⟩⟩)
  · intro hk
    obtain ⟨hkG, hnot⟩ := Finset.mem_sdiff.mp hk
    have hkR := (Finset.mem_filter.mp hkG).1
    refine Finset.mem_sdiff.mpr ⟨hkR, ?_⟩
    intro hbad
    obtain ⟨t, ht, hkt⟩ := Finset.mem_biUnion.mp hbad
    have hdiv := (Finset.mem_filter.mp hkt).2
    by_cases htB : t ∈ B
    · exact (Finset.mem_filter.mp hkG).2 t (Finset.mem_inter.mpr ⟨ht, htB⟩) hdiv
    · exact hnot (Finset.mem_biUnion.mpr ⟨t, Finset.mem_sdiff.mpr ⟨ht, htB⟩,
        Finset.mem_filter.mpr ⟨hkG, hdiv⟩⟩)

/-- Grouping earlier vetoes gives a valid lower bound on the same owned credit. -/
theorem shortBlockLowerBound_le_jointProperCredit (E L U p ell : ℕ) (B : Finset ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    shortBlockLowerBound E L U p ell B ≤ (jointProperCredit E L U p ell).card := by
  have hsub : (shortCreditVetoSources E p ell \ B).biUnion
      (shortBlockVeto E L U p ell B) ⊆ shortBlockRaw E L U p ell B := by
    intro k hk
    obtain ⟨t, _, hkt⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hkt).1
  rw [jointProperCredit_eq_shortBlockRaw_sdiff E L U p ell B hp5 hell,
    Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_le_sub_left Finset.card_biUnion_le _

/-- Grouping cannot weaken the preceding one-veto-at-a-time floor. -/
theorem shortCreditLowerBound_le_shortBlockLowerBound (E L U p ell : ℕ) (B : Finset ℕ) :
    shortCreditLowerBound E L U p ell ≤ shortBlockLowerBound E L U p ell B := by
  let V := (shortBlockSources E p ell B).biUnion (shortCreditVeto E L U p ell)
  have hsub : V ⊆ shortCreditRaw E L U p ell := by
    intro k hk
    obtain ⟨t, _, hkt⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hkt).1
  have hG : (shortBlockRaw E L U p ell B).card =
      (shortCreditRaw E L U p ell).card - V.card := by
    rw [shortBlockRaw_eq_sdiff, Finset.card_sdiff_of_subset hsub]
  have hrem : (∑ t ∈ shortCreditVetoSources E p ell \ B,
      (shortBlockVeto E L U p ell B t).card) ≤
      ∑ t ∈ shortCreditVetoSources E p ell \ B, (shortCreditVeto E L U p ell t).card := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hkG, hdiv⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hkG).1, hdiv⟩
  have hv : V.card ≤ ∑ t ∈ shortBlockSources E p ell B,
      (shortCreditVeto E L U p ell t).card := Finset.card_biUnion_le
  have hsplit := Finset.sum_inter_add_sum_sdiff (shortCreditVetoSources E p ell) B
    (fun t => (shortCreditVeto E L U p ell t).card)
  have htotal : V.card + (∑ t ∈ shortCreditVetoSources E p ell \ B,
      (shortBlockVeto E L U p ell B t).card) ≤
      ∑ t ∈ shortCreditVetoSources E p ell, (shortCreditVeto E L U p ell t).card := by
    change V.card ≤ ∑ t ∈ shortCreditVetoSources E p ell ∩ B,
      (shortCreditVeto E L U p ell t).card at hv
    linarith
  unfold shortCreditLowerBound shortBlockLowerBound
  rw [hG, Nat.sub_sub]
  exact Nat.sub_le_sub_left htotal _

/-- The empty block is exactly the original lower bound. -/
theorem shortBlockLowerBound_empty (E L U p ell : ℕ) :
    shortBlockLowerBound E L U p ell ∅ = shortCreditLowerBound E L U p ell := by
  simp [shortBlockLowerBound, shortBlockRaw, shortBlockSources,
    shortBlockVeto, shortCreditLowerBound, shortCreditVeto]

/-- Handling every earlier source jointly recovers the exact actual credit. -/
theorem shortBlockLowerBound_full (E L U p ell : ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    shortBlockLowerBound E L U p ell (shortCreditVetoSources E p ell) =
      (jointProperCredit E L U p ell).card := by
  have h := jointProperCredit_eq_shortBlockRaw_sdiff E L U p ell
    (shortCreditVetoSources E p ell) hp5 hell
  simp only [Finset.sdiff_self, Finset.biUnion_empty, Finset.sdiff_empty] at h
  simp only [shortBlockLowerBound, Finset.sdiff_self, Finset.sum_empty, Nat.sub_zero, ← h]

end FiveUP.MUR.ReciprocalCofactor

