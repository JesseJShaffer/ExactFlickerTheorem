module

public import Goldbach.Research.PairedContinuation.NativeSpeciesSelectedObstruction

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf classify5Tuple)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open LimitsAndBounds.GPFownershipRules
  (gpfOf speciesMinBirth speciesGPFMaxBound speciesGPFMaxBound_sound mem_primeSupportFinset_iff)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset)

noncomputable section

/-- The next native prime is below every larger prime source. -/
theorem native_next_source_le {p r : ℕ} (hr : r.Prime) (hpr : p < r) :
    nextReflectedPrime p ≤ r := by
  by_contra h
  exact (nextReflectedPrime_spec p).2.2 r hpr (lt_of_not_ge h) hr

/-- Source eligibility follows from actual first ownership and native progression. -/
theorem native_owner_source_eligibility {n p : ℕ} (hn : 2 ≤ n) (howner : n.minFac = p) :
    ∀ r ∈ primeSupportFinset n,
      r = p ∨ r = nextReflectedPrime p ∨ nextReflectedPrime (nextReflectedPrime p) ≤ r := by
  intro r hr
  obtain ⟨hrp, hrd⟩ := (mem_primeSupportFinset_iff (by linarith : 1 ≤ n)).mp hr
  have hpr : p ≤ r := by
    rw [← howner]
    exact Nat.minFac_le_of_dvd hrp.two_le hrd
  rcases eq_or_lt_of_le hpr with h | h
  · exact Or.inl h.symm
  · have hnextr := native_next_source_le hrp h
    rcases eq_or_lt_of_le hnextr with heq | hlt
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr (native_next_source_le hrp hlt))

def nativeOwnerFirstBirth (s : ExactSpecies14) (p : ℕ) : ℕ :=
  speciesMinBirth s p (nextReflectedPrime p) (nextReflectedPrime (nextReflectedPrime p))

def nativeOwnerGPFCap (s : ExactSpecies14) (p X : ℕ) : ℕ :=
  speciesGPFMaxBound s p (nextReflectedPrime p) (nextReflectedPrime (nextReflectedPrime p)) X

/-- All lower ranks use the exact owner's eligible source triple. -/
theorem native_owner_species_bounds {n p X : ℕ} (hn : 2 ≤ n) (hnX : n ≤ X)
    (howner : n.minFac = p) :
    nativeOwnerFirstBirth (exactSpeciesOf n) p ≤ n ∧
      gpfOf n ≤ nativeOwnerGPFCap (exactSpeciesOf n) p X := by
  have hp : p.Prime := howner ▸ Nat.minFac_prime (by linarith : n ≠ 1)
  exact speciesGPFMaxBound_sound
    ⟨hp.two_le, (nextReflectedPrime_spec p).2.1,
      (nextReflectedPrime_spec (nextReflectedPrime p)).2.1⟩ hn hnX
    (native_owner_source_eligibility hn howner)

theorem nativeOwnerFirstBirth_square (p : ℕ) : nativeOwnerFirstBirth .SQ_A p = p ^ 2 := rfl

theorem nativeOwnerFirstBirth_distinct (p : ℕ) :
    nativeOwnerFirstBirth .P_B p = p * nextReflectedPrime p := rfl

theorem nativeOwnerFirstBirth_cube (p : ℕ) : nativeOwnerFirstBirth .C_A p = p ^ 3 := rfl

/-- Lower owner fibers refine an existing selected native species fiber. -/
def nativeOwnerCofactorFiber (M q ell p : ℕ) : Finset ℕ :=
  (concreteSelectedTailCofactors M q ell).filter (fun k => (2 * M - ell * k).minFac = p)

def nativeOwnerSpeciesCofactorFiber (M q ell p : ℕ)
    (s : ExactSpecies14 × ExactSpecies14) : Finset ℕ :=
  (nativeSelectedCofactorFiber M q ell s).filter (fun k => (2 * M - ell * k).minFac = p)

/-- Full endpoint registers remain attached to the same physical cofactor. -/
def nativeOwnerRSCCofactorFiber (M q ell p : ℕ)
    (z : IndexedRSC5Tuple × IndexedRSC5Tuple) : Finset ℕ :=
  (concreteSelectedTailCofactors M q ell).filter
    (fun k => selectedRSCPair M (ell * k) = z ∧ (2 * M - ell * k).minFac = p)

theorem nativeOwnerRSCCofactorFiber_subset_species (M q ell p : ℕ)
    (z : IndexedRSC5Tuple × IndexedRSC5Tuple) :
    nativeOwnerRSCCofactorFiber M q ell p z ⊆
      nativeOwnerSpeciesCofactorFiber M q ell p (classify5Tuple z.1, classify5Tuple z.2) := by
  intro k hk
  obtain ⟨hk, hz, hp⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hk, ?_⟩, hp⟩
  rw [← selectedRSCPair_refines_species, hz]

theorem native_owner_cofactor_card_eq_species (M q ell p : ℕ) :
    (nativeOwnerCofactorFiber M q ell p).card =
      ∑ s ∈ (nativeOwnerCofactorFiber M q ell p).image (fun k => selectedSpeciesPair M (ell * k)),
        (nativeOwnerSpeciesCofactorFiber M q ell p s).card := by
  classical
  rw [Finset.card_eq_sum_card_image (fun k => selectedSpeciesPair M (ell * k))]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg Finset.card
  ext k
  simp only [nativeOwnerCofactorFiber, nativeOwnerSpeciesCofactorFiber,
    nativeSelectedCofactorFiber, Finset.mem_filter]
  tauto

theorem native_owner_cofactor_card_eq_rsc (M q ell p : ℕ) :
    (nativeOwnerCofactorFiber M q ell p).card =
      ∑ z ∈ (nativeOwnerCofactorFiber M q ell p).image (fun k => selectedRSCPair M (ell * k)),
        (nativeOwnerRSCCofactorFiber M q ell p z).card := by
  classical
  rw [Finset.card_eq_sum_card_image (fun k => selectedRSCPair M (ell * k))]
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg Finset.card
  ext k
  simp only [nativeOwnerCofactorFiber, nativeOwnerRSCCofactorFiber, Finset.mem_filter]
  tauto

theorem nativeOwnerSpeciesCofactorFiber_disjoint (M q ell : ℕ)
    (s : ExactSpecies14 × ExactSpecies14) {p r : ℕ} (hpr : p ≠ r) :
    Disjoint (nativeOwnerSpeciesCofactorFiber M q ell p s)
      (nativeOwnerSpeciesCofactorFiber M q ell r s) :=
  Finset.disjoint_filter.mpr (fun _ _ hp hr => hpr (hp.symm.trans hr))

theorem nativeSelectedCofactorFiber_card_eq_owner_fibers (M q ell : ℕ)
    (s : ExactSpecies14 × ExactSpecies14) :
    (nativeSelectedCofactorFiber M q ell s).card =
      ∑ p ∈ (nativeSelectedCofactorFiber M q ell s).image (fun k => (2 * M - ell * k).minFac),
        (nativeOwnerSpeciesCofactorFiber M q ell p s).card :=
  Finset.card_eq_sum_card_image (fun k => (2 * M - ell * k).minFac) _

theorem native_selected_lower_endpoint_bounds {M q ell k : ℕ} (hM : 26 ≤ M)
    (hell : ell.Prime) (hk : k ∈ concreteSelectedTailCofactors M q ell) :
    3 ≤ 2 * M - ell * k ∧ 2 * M - ell * k ≤ M - 1 := by
  obtain ⟨_, _, hlo, hhi, _⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hk
  have hE : 3 ≤ 2 * M := by linarith
  have hgE : ell * k ≤ 2 * M := hhi.trans (Nat.sub_le _ _)
  have hbal := Nat.sub_add_cancel hgE
  have hUbal := Nat.sub_add_cancel hE
  have hMbal := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  constructor <;> linarith

/-- The owner is recovered from the selected physical row; its primality is not supplied. -/
theorem native_owner_species_fiber_owner {M q ell p k : ℕ} (hM : 26 ≤ M)
    (hell : ell.Prime) (s : ExactSpecies14 × ExactSpecies14)
    (hk : k ∈ nativeOwnerSpeciesCofactorFiber M q ell p s) :
    p.Prime ∧ 5 ≤ p ∧ p < q := by
  obtain ⟨hksp, howner⟩ := Finset.mem_filter.mp hk
  have hkrow := (Finset.mem_filter.mp hksp).1
  have hlo := (native_selected_lower_endpoint_bounds hM hell hkrow).1
  obtain ⟨_, _, _, _, _, hmin, hq⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hkrow
  rw [howner] at hmin hq
  exact ⟨howner ▸ Nat.minFac_prime (by linarith), hmin, hq⟩

theorem native_selected_owner_species_clip {M q ell p k : ℕ} (hM : 26 ≤ M)
    (hell : ell.Prime) (hk : k ∈ concreteSelectedTailCofactors M q ell)
    (howner : (2 * M - ell * k).minFac = p) :
    let sp := exactSpeciesOf (2 * M - ell * k)
    nativeOwnerFirstBirth sp p ≤ 2 * M - ell * k ∧
      k ≤ (2 * M - nativeOwnerFirstBirth sp p) / ell ∧
      gpfOf (2 * M - ell * k) ≤ nativeOwnerGPFCap sp p (M - 1) := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := native_selected_lower_endpoint_bounds hM hell hk
  obtain ⟨hbirth, hgpf⟩ := native_owner_species_bounds (by linarith) hhi howner
  refine ⟨hbirth, ?_, hgpf⟩
  apply (Nat.le_div_iff_mul_le hell.pos).mpr
  have hprodE : ell * k ≤ 2 * M :=
    ((mem_concreteSelectedTailCofactors hell.pos).mp hk).2.2.2.1.trans (Nat.sub_le _ _)
  have hbal := Nat.sub_add_cancel hprodE
  have hsum : ell * k + nativeOwnerFirstBirth (exactSpeciesOf (2 * M - ell * k)) p ≤
      2 * M := by linarith
  simpa only [Nat.mul_comm] using Nat.le_sub_of_add_le hsum

/-- Retaining the preceding clip makes the strengthening monotone without dropping masks. -/
def nativeOwnerSpeciesUpper (M ell p : ℕ) (s : ExactSpecies14) : ℕ :=
  min (min ((2 * M - 3) / ell) ((2 * M - speciesMinBirth s 5 7 11) / ell))
    ((2 * M - nativeOwnerFirstBirth s p) / ell)

theorem nativeOwnerSpeciesUpper_le_previous (M ell p : ℕ) (s : ExactSpecies14) :
    nativeOwnerSpeciesUpper M ell p s ≤
      min ((2 * M - 3) / ell) ((2 * M - speciesMinBirth s 5 7 11) / ell) := min_le_left _ _

theorem native_owner_pi_quota_le_previous (M ell p : ℕ) (s : ExactSpecies14) :
    Nat.primeCounting (nativeOwnerSpeciesUpper M ell p s) -
        Nat.primeCounting (max ell (M / ell + 1) - 1) ≤
      Nat.primeCounting
        (min ((2 * M - 3) / ell) ((2 * M - speciesMinBirth s 5 7 11) / ell)) -
          Nat.primeCounting (max ell (M / ell + 1) - 1) :=
  Nat.sub_le_sub_right (Nat.monotone_primeCounting (nativeOwnerSpeciesUpper_le_previous M ell p s)) _

def nativeOwnerClippedCofactors (M q ell p : ℕ)
    (s : ExactSpecies14 × ExactSpecies14) : Finset ℕ :=
  (purePrimeWindow (max ell (M / ell + 1) - 1) (nativeOwnerSpeciesUpper M ell p s.1)).filter
    (fun k => ¬ (2 * M - ell * k).Prime ∧
      5 ≤ (2 * M - ell * k).minFac ∧ (2 * M - ell * k).minFac < q ∧
      selectedSpeciesPair M (ell * k) = s ∧
      gpfOf (2 * M - ell * k) ≤
        min (speciesGPFMaxBound s.1 5 7 11 (M - 1)) (nativeOwnerGPFCap s.1 p (M - 1)) ∧
      (2 * M - ell * k).minFac = p)

theorem nativeOwnerSpeciesCofactorFiber_eq_clipped (M q ell p : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) (s : ExactSpecies14 × ExactSpecies14) :
    nativeOwnerSpeciesCofactorFiber M q ell p s = nativeOwnerClippedCofactors M q ell p s := by
  ext k
  constructor
  · intro hk
    obtain ⟨hksp, howner⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkrow, hsp⟩ := Finset.mem_filter.mp hksp
    have hlow : exactSpeciesOf (2 * M - ell * k) = s.1 := congrArg Prod.fst hsp
    obtain ⟨_, hclip, hgpf⟩ := native_selected_owner_species_clip hM hell hkrow howner
    rw [hlow] at hclip hgpf
    rw [nativeSelectedCofactorFiber_eq_clipped M q ell hM hell s] at hksp
    obtain ⟨hwin, hc, hmin, hq, hsp, hprevious⟩ := Finset.mem_filter.mp hksp
    obtain ⟨hlo, hhi, hkp⟩ := mem_purePrimeWindow.mp hwin
    exact Finset.mem_filter.mpr
      ⟨mem_purePrimeWindow.mpr ⟨hlo, le_min hhi hclip, hkp⟩,
        hc, hmin, hq, hsp, le_min hprevious hgpf, howner⟩
  · intro hk
    obtain ⟨hwin, hc, hmin, hq, hsp, hgpf, howner⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi, hkp⟩ := mem_purePrimeWindow.mp hwin
    apply Finset.mem_filter.mpr
    refine ⟨?_, howner⟩
    rw [nativeSelectedCofactorFiber_eq_clipped M q ell hM hell s]
    exact Finset.mem_filter.mpr
      ⟨mem_purePrimeWindow.mpr
        ⟨hlo, hhi.trans (nativeOwnerSpeciesUpper_le_previous M ell p s.1), hkp⟩,
        hc, hmin, hq, hsp, hgpf.trans (min_le_left _ _)⟩

theorem nativeOwnerSpeciesCofactorFiber_le_clipped_pi (M q ell p : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) (s : ExactSpecies14 × ExactSpecies14) :
    (nativeOwnerSpeciesCofactorFiber M q ell p s).card ≤
      Nat.primeCounting (nativeOwnerSpeciesUpper M ell p s.1) -
        Nat.primeCounting (max ell (M / ell + 1) - 1) := by
  rw [nativeOwnerSpeciesCofactorFiber_eq_clipped M q ell p hM hell s]
  exact (Finset.card_filter_le _ _).trans_eq (card_purePrimeWindow _ _)

theorem nativeOwnerSpeciesCofactorFiber_empty_of_birth (M q ell p : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) (s : ExactSpecies14 × ExactSpecies14)
    (hbirth : M - 1 < nativeOwnerFirstBirth s.1 p) :
    nativeOwnerSpeciesCofactorFiber M q ell p s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hksp, howner⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkrow, hsp⟩ := Finset.mem_filter.mp hksp
  have hb := (native_selected_owner_species_clip hM hell hkrow howner).1
  have hlow : exactSpeciesOf (2 * M - ell * k) = s.1 := congrArg Prod.fst hsp
  rw [hlow] at hb
  exact hbirth.not_ge (hb.trans (native_selected_lower_endpoint_bounds hM hell hkrow).2)

/-- Native species and actual owner refinement leave the joint physical count unchanged. -/
theorem canonical_joint_card_eq_native_owner_species_fibers (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    let q := canonicalSquareHorizonPrime M + 1
    (jointScreenedObstruction M (canonicalSquareHorizonPrime M) u).card =
      ∑ ell ∈ concreteUpperTailOwners M u,
        ∑ s ∈ (concreteSelectedTailCofactors M q ell).image
          (fun k => selectedSpeciesPair M (ell * k)),
          ∑ p ∈ (nativeSelectedCofactorFiber M q ell s).image
            (fun k => (2 * M - ell * k).minFac),
            (nativeOwnerSpeciesCofactorFiber M q ell p s).card := by
  dsimp only
  rw [canonical_joint_card_eq_native_selected_fibers M u hM hqu]
  apply Finset.sum_congr rfl
  intro ell _
  apply Finset.sum_congr rfl
  intro s _
  exact nativeSelectedCofactorFiber_card_eq_owner_fibers M _ ell s

/-- The final lower owner is retained by the native joint cutoff plus one. -/
def nativeOwnerSpeciesBudget (M u : ℕ) : ℕ :=
  let q := canonicalSquareHorizonPrime M + 1
  ∑ ell ∈ concreteUpperTailOwners M u,
    ∑ s ∈ (concreteSelectedTailCofactors M q ell).image
      (fun k => selectedSpeciesPair M (ell * k)),
      ∑ p ∈ (nativeSelectedCofactorFiber M q ell s).image
        (fun k => (2 * M - ell * k).minFac),
        (nativeOwnerSpeciesCofactorFiber M q ell p s).card

theorem canonical_joint_card_eq_native_owner_species_budget (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    (jointScreenedObstruction M (canonicalSquareHorizonPrime M) u).card =
      nativeOwnerSpeciesBudget M u :=
  canonical_joint_card_eq_native_owner_species_fibers M u hM hqu

theorem canonical_native_owner_species_budget_balance (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) =
        (concreteEarlierLosses M q).card +
          (squareHorizonFailureSet M (concretePromotionDonors M q)).card +
            nativeOwnerSpeciesBudget M u := by
  dsimp only
  rw [← canonical_joint_card_eq_native_owner_species_budget M u hM hqu]
  exact canonical_joint_budget_balance M u hM hqu huM

/-- The exact owner and species budget still requires a strict comparison with actual successes. -/
theorem canonical_native_owner_species_margin_iff (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M ↔
          nativeOwnerSpeciesBudget M u <
            ((concretePromotionDonors M q).filter (fun g => (2 * M - g).Prime)).card := by
  have h := canonical_joint_margin_iff M u hM hqu huM
  dsimp only at h ⊢
  rwa [canonical_joint_card_eq_native_owner_species_budget M u hM hqu] at h

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
