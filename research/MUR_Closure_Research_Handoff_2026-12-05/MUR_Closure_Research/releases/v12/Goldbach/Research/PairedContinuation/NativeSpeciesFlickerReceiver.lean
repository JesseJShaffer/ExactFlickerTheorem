module

public import Goldbach.Research.PairedContinuation.NativeExactGroupedAdmission
public import Goldbach.Research.PairedContinuation.NativeSparseClockConjunction
public import Goldbach.Research.PairedContinuation.NativeSpeciesOwnerQuota

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open PrimePulseGenerator.FTDMPrimeSourceGenerator
  (FTDMPrimeSource UnifiedPrimeCarrier tdmEndpointPulse tdmEndpointPulse_eq_primeIndicator)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)

noncomputable section

/-- Exact native square-onset pulse mass on physical addresses in a finite support. -/
def nativePhysicalPulseMass (C : Finset ℕ) (f : ℕ → ℕ) (H : ℕ) : ℕ :=
  ∑ t ∈ C, tdmEndpointPulse H.sqrt (f t)

theorem nativePhysicalPulseMass_eq_prime_card (C : Finset ℕ) (f : ℕ → ℕ) (H : ℕ)
    (hC : ∀ t ∈ C, 2 ≤ f t ∧ f t ≤ H) :
    nativePhysicalPulseMass C f H = (C.filter (fun t => (f t).Prime)).card := by
  classical
  unfold nativePhysicalPulseMass
  calc
    (∑ t ∈ C, tdmEndpointPulse H.sqrt (f t)) =
        ∑ t ∈ C, if (f t).Prime then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have hpulse := tdmEndpointPulse_eq_primeIndicator (hC t ht).1
        ((hC t ht).2.trans_lt (Nat.lt_succ_sqrt H))
      by_cases hp : (f t).Prime
      · have hm : f t ∈ UnifiedPrimeCarrier := hp
        simpa only [ite_eq_left hp, ite_eq_left hm] using hpulse
      · have hm : f t ∉ UnifiedPrimeCarrier := hp
        simpa only [ite_eq_right hp, ite_eq_right hm] using hpulse
    _ = (C.filter (fun t => (f t).Prime)).card := by simp

theorem nativePhysicalPulseMass_mono_support (C D : Finset ℕ) (f : ℕ → ℕ) (H : ℕ)
    (hCD : C ⊆ D) : nativePhysicalPulseMass C f H ≤ nativePhysicalPulseMass D f H :=
  Finset.sum_le_sum_of_subset hCD

theorem nativePhysicalPulseMass_horizon_independent (C : Finset ℕ) (f : ℕ → ℕ)
    (H J : ℕ) (hH : ∀ t ∈ C, 2 ≤ f t ∧ f t ≤ H)
    (hJ : ∀ t ∈ C, 2 ≤ f t ∧ f t ≤ J) :
    nativePhysicalPulseMass C f H = nativePhysicalPulseMass C f J := by
  rw [nativePhysicalPulseMass_eq_prime_card C f H hH,
    nativePhysicalPulseMass_eq_prime_card C f J hJ]

/-- Successful retained donors counted by the actual reflected native pulse. -/
def nativePromotionPulseSupply (M q : ℕ) : ℕ :=
  nativePhysicalPulseMass (concretePromotionDonors M q) (fun g => 2 * M - g) (M - 1)

theorem nativePromotionPulseSupply_eq_successful_card (M q : ℕ) (hM : 3 ≤ M) :
    nativePromotionPulseSupply M q =
      ((concretePromotionDonors M q).filter (fun g => (2 * M - g).Prime)).card := by
  apply nativePhysicalPulseMass_eq_prime_card
  intro g hg
  have hb := concrete_upper_reflection_bounds hM (Finset.mem_sdiff.mp hg).1
  exact ⟨by linarith [hb.2.2.1], hb.2.2.2⟩

theorem nativePromotionPulseSupply_subsupport_bound (M q : ℕ) (D : Finset ℕ)
    (hD : D ⊆ concretePromotionDonors M q) :
    nativePhysicalPulseMass D (fun g => 2 * M - g) (M - 1) ≤
      nativePromotionPulseSupply M q :=
  nativePhysicalPulseMass_mono_support D (concretePromotionDonors M q) _ _ hD

/-- The physical support keeps native species, both owner bounds and full endpoint registers. -/
def nativeSpeciesOwnerPulseQuota (M q ell : ℕ) : ℕ :=
  nativePhysicalPulseMass (nativeSpeciesOwnerQuotaSupport M q ell) id ((2 * M - 3) / ell)

theorem nativeSpeciesOwnerPulseQuota_eq_quota (M q ell : ℕ) (hell : ell.Prime) :
    nativeSpeciesOwnerPulseQuota M q ell = nativeSpeciesOwnerQuota M q ell := by
  apply nativePhysicalPulseMass_eq_prime_card
  intro k hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp
    (nativeSpeciesOwnerQuotaSupport_subset_window M q ell hk)
  exact ⟨hell.two_le.trans ((le_max_left _ _).trans hlo), hhi⟩

def nativeSpeciesOwnerCellPulseQuota (M q ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) : ℕ :=
  nativePhysicalPulseMass (nativeSpeciesOwnerQuotaCell M q ell z) id ((2 * M - 3) / ell)

theorem nativeSpeciesOwnerCellPulseQuota_eq_card (M q ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) (hell : ell.Prime) :
    nativeSpeciesOwnerCellPulseQuota M q ell z =
      ((nativeSpeciesOwnerQuotaCell M q ell z).filter Nat.Prime).card := by
  apply nativePhysicalPulseMass_eq_prime_card
  intro k hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp
    (nativeSpeciesOwnerQuotaSupport_subset_window M q ell (Finset.mem_filter.mp hk).1)
  exact ⟨hell.two_le.trans ((le_max_left _ _).trans hlo), hhi⟩

/-- Every full-register cell contributes once to the exact native pulse total. -/
theorem nativeSpeciesOwnerPulseQuota_eq_cell_sum (M q ell : ℕ) (hell : ell.Prime) :
    nativeSpeciesOwnerPulseQuota M q ell =
      ∑ z ∈ nativeSpeciesOwnerQuotaKeys M q ell, nativeSpeciesOwnerCellPulseQuota M q ell z := by
  rw [nativeSpeciesOwnerPulseQuota_eq_quota M q ell hell, nativeSpeciesOwnerQuota_eq_cell_sum]
  exact Finset.sum_congr rfl (fun z _ =>
    (nativeSpeciesOwnerCellPulseQuota_eq_card M q ell z hell).symm)

theorem nativeSpeciesOwnerCellPulseQuota_le_clipped_pi (M q ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) (hell : ell.Prime) :
    nativeSpeciesOwnerCellPulseQuota M q ell z ≤
      Nat.primeCounting (nativeRSCUpperClip M ell z.1 z.2.2.1) -
        Nat.primeCounting (nativeRSCLowerClip M ell z.2.1 z.2.2.1) := by
  rw [nativeSpeciesOwnerCellPulseQuota_eq_card M q ell z hell]
  exact nativeQuotaCell_card_le_clipped_pi M q ell z

def nativeSpeciesOwnerJointPulseQuota (M u : ℕ) : ℕ :=
  ∑ ell ∈ concreteUpperTailOwners M u,
    nativeSpeciesOwnerPulseQuota M (canonicalSquareHorizonPrime M + 1) ell

theorem nativeSpeciesOwnerJointPulseQuota_eq_jointQuota (M u : ℕ) :
    nativeSpeciesOwnerJointPulseQuota M u = nativeSpeciesOwnerJointQuota M u := by
  apply Finset.sum_congr rfl
  intro ell hell
  exact nativeSpeciesOwnerPulseQuota_eq_quota M _ ell
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2

theorem nativeOwnerSpeciesBudget_eq_jointPulseQuota (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    nativeOwnerSpeciesBudget M u = nativeSpeciesOwnerJointPulseQuota M u := by
  rw [nativeSpeciesOwnerJointPulseQuota_eq_jointQuota]
  exact nativeOwnerSpeciesBudget_eq_jointQuota M u hM hqu

/-- Both sides of this receiver are exact native pulse counts; strict surplus is a premise. -/
theorem concrete_native_pulse_quota_prime_pair (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M)
    (hmargin : nativeSpeciesOwnerJointPulseQuota M u <
      nativePromotionPulseSupply M (canonicalSquareHorizonPrime M)) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_native_owner_species_screened_prime_pair M u hM hqu huM
  rw [nativeOwnerSpeciesBudget_eq_jointPulseQuota M u hM hqu,
    ← nativePromotionPulseSupply_eq_successful_card M _ (by linarith : 3 ≤ M)]
  exact hmargin

theorem concrete_native_pulse_quota_ftdm_pair (A M u : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M)
    (hmargin : nativeSpeciesOwnerJointPulseQuota M u <
      nativePromotionPulseSupply M (canonicalSquareHorizonPrime M)) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧ tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, hMg⟩ :=
    concrete_native_pulse_quota_prime_pair M u hM hqu huM hmargin
  exact physical_prime_pair_native_ftdm A hA hap hgp hsum ha3 haM hMg

/-- A certified finite donor sub-support can supply a sufficient lower bound. -/
theorem concrete_native_pulse_subsupport_ftdm_pair (A M u : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) (D : Finset ℕ)
    (hD : D ⊆ concretePromotionDonors M (canonicalSquareHorizonPrime M))
    (hmargin : nativeSpeciesOwnerJointPulseQuota M u <
      nativePhysicalPulseMass D (fun g => 2 * M - g) (M - 1)) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧ tdmEndpointPulse (2 * M).sqrt R.p = 1 :=
  concrete_native_pulse_quota_ftdm_pair A M u hA hM hqu huM
    (hmargin.trans_le (nativePromotionPulseSupply_subsupport_bound M _ D hD))

theorem nativeSpeciesOwnerJointPulseQuota_le_bound (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    nativeSpeciesOwnerJointPulseQuota M u ≤ nativeSpeciesOwnerJointBound M u := by
  rw [← nativeOwnerSpeciesBudget_eq_jointPulseQuota M u hM hqu]
  exact nativeOwnerSpeciesBudget_le_jointBound M u hM hqu

/-- An upper quota and a certified pulse sub-support suffice on the physical FTDM grid. -/
theorem concrete_native_owner_bound_ftdm_pair (A M u : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) (D : Finset ℕ)
    (hD : D ⊆ concretePromotionDonors M (canonicalSquareHorizonPrime M))
    (hmargin : nativeSpeciesOwnerJointBound M u <
      nativePhysicalPulseMass D (fun g => 2 * M - g) (M - 1)) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧ tdmEndpointPulse (2 * M).sqrt R.p = 1 :=
  concrete_native_pulse_subsupport_ftdm_pair A M u hA hM hqu huM D hD
    ((nativeSpeciesOwnerJointPulseQuota_le_bound M u hM hqu).trans_lt hmargin)

/-- Sparse exact admission retains the original physical phase mask and both signed arms. -/
def nativeSparseExactPhaseNovelty (E p r : ℕ) (S L₀ B : Finset ℕ) (a n : ℕ) : ℕ :=
  nativeSparseClearMass (groupedPhaseMask E p r S L₀ B) a
    (reducedGroupedPeriod r L₀ B) n p
    (nativeSparseSourceList
      (nativeMixedClockSources p (earlierPrimeSources p \ L₀) (earlierPrimeSources r \ B))
      (nativeMixedClockMod p) (nativeMixedClockOffset E p)) (some (1, 0))

theorem nativeSparseExactPhaseNovelty_eq_nativeExact (E p r : ℕ) (S L₀ B : Finset ℕ)
    (a n : ℕ) (hr : r.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    nativeSparseExactPhaseNovelty E p r S L₀ B a n =
      nativeExactPhaseNovelty E p r S L₀ B a n := by
  apply nativeSparseClearMass_eq_nativeGroupedClear
  · exact reducedGroupedPeriod_pos r L₀ B hr.pos
      (fun t ht => (Finset.mem_filter.mp (hL₀ ht)).2.pos)
      (fun t ht => (Finset.mem_filter.mp (hB ht)).2.pos)
  · exact reducedGroupedPeriod_periodic E p r S L₀ B
  · exact nativeMixedClock_mod_pos p _ _
      (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1)
      (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos)
      (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.pos)

theorem nativeSparseExactPhaseNovelty_eq_count (E p r : ℕ) (S L₀ B : Finset ℕ)
    (a n : ℕ) (hr : r.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    nativeSparseExactPhaseNovelty E p r S L₀ B a n =
      phaseWindowCount
        (groupedPhaseMask E p r S (earlierPrimeSources p) (earlierPrimeSources r)) a n := by
  rw [nativeSparseExactPhaseNovelty_eq_nativeExact E p r S L₀ B a n hr hL₀ hB]
  exact nativeExactPhaseNovelty_eq_count E p r S L₀ B a n hr hL₀ hB

/-- Reciprocal upper clipping and the proper reflected square onset stay in the count. -/
theorem physical_clean_card_eq_native_sparse (E L U p r : ℕ) (S L₀ B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hE : r * r ≤ E) (hUE : U ≤ E)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    (groupedCleanCredit
      (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) (fun t k => t ∣ E - p * k)).card =
        nativeSparseExactPhaseNovelty E p r S L₀ B a n := by
  dsimp only
  rw [nativeSparseExactPhaseNovelty_eq_nativeExact E p r S L₀ B _ _ hr hL₀ hB]
  exact physical_clean_card_eq_native_exact E L U p r S L₀ B hp hr hE hUE hL₀ hB

def concreteSparseClockRowGain (M p r : ℕ) (L₀ B : Finset ℕ) : ℕ :=
  if 5 ≤ p ∧ r * r ≤ 2 * M then
    let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    let a := groupedCofactorLower 3 p
    let n := groupedCofactorUpper (2 * M) (M - 1) p r + 1 - a
    nativeSparseExactPhaseNovelty (2 * M) p r (concreteCollisionResidues (2 * M) p) L₀ A a n
  else 0

theorem concreteSparseClockRowGain_eq_exact (M p r : ℕ) (L₀ B : Finset ℕ)
    (hr : r.Prime) (hL₀ : L₀ ⊆ earlierPrimeSources p)
    (hB : B ⊆ earlierPrimeSources r) :
    concreteSparseClockRowGain M p r L₀ B = concreteExactClockRowGain M p r L₀ B := by
  unfold concreteSparseClockRowGain concreteExactClockRowGain
  split_ifs with h
  · exact nativeSparseExactPhaseNovelty_eq_nativeExact _ _ _ _ _ _ _ _ hr hL₀
      ((activeReflectedBlock_subset _ _ _ _).trans hB)
  · rfl

theorem concrete_sparse_clock_row_gain_eq_lpf (M p r : ℕ) (L₀ B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hp5 : 5 ≤ p)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r) :
    concreteSparseClockRowGain M p r L₀ B =
      ((concreteProperCredit M p r).filter (fun k => (2 * M - p * k).minFac = r)).card := by
  rw [concreteSparseClockRowGain_eq_exact M p r L₀ B hr hL₀ hB]
  exact concrete_exact_clock_row_gain_eq_lpf M p r L₀ B hp hr hp5 hL₀ hB

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
