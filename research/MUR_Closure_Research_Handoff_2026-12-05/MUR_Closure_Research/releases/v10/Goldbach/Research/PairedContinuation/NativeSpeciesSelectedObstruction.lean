module

public import Goldbach.Research.PairedContinuation.JointScreenedObstruction
public import LimitsAndBounds.UniversalExactSpeciesDensities

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 exactSpeciesOf classify5Tuple)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of IsPurePk)
open LimitsAndBounds.GPFownershipRules
  (gpfOf speciesMinBirth speciesGPFMaxBound speciesGPFMaxBound_sound
    minFac_and_gpfOf_semiprime isPurePk_two_iff mem_primeSupportFinset_iff)
open LimitsAndBounds.UniversalExactSpeciesDensities (single_prime_power_species_iff)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset)

noncomputable section

/-- The two native species at the unchanged physical addresses. -/
def selectedSpeciesPair (M g : ℕ) : ExactSpecies14 × ExactSpecies14 :=
  (exactSpeciesOf (2 * M - g), exactSpeciesOf g)

/-- All seven native registers are retained at each endpoint. -/
def selectedRSCPair (M g : ℕ) : IndexedRSC5Tuple × IndexedRSC5Tuple :=
  (indexedRSC5Of (2 * M - g), indexedRSC5Of g)

def nativeJointSpeciesFiber (M q u : ℕ) (s : ExactSpecies14 × ExactSpecies14) : Finset ℕ :=
  (jointScreenedObstruction M q u).filter (fun g => selectedSpeciesPair M g = s)

def nativeJointRSCFiber (M q u : ℕ) (s : IndexedRSC5Tuple × IndexedRSC5Tuple) : Finset ℕ :=
  (jointScreenedObstruction M q u).filter (fun g => selectedRSCPair M g = s)

def nativeSelectedCofactorFiber (M q ell : ℕ)
    (s : ExactSpecies14 × ExactSpecies14) : Finset ℕ :=
  (concreteSelectedTailCofactors M q ell).filter
    (fun k => selectedSpeciesPair M (ell * k) = s)

theorem selectedRSCPair_refines_species (M g : ℕ) :
    (classify5Tuple (selectedRSCPair M g).1,
      classify5Tuple (selectedRSCPair M g).2) = selectedSpeciesPair M g := rfl

theorem nativeJointRSCFiber_subset_species (M q u : ℕ)
    (s : IndexedRSC5Tuple × IndexedRSC5Tuple) :
    nativeJointRSCFiber M q u s ⊆
      nativeJointSpeciesFiber M q u (classify5Tuple s.1, classify5Tuple s.2) := by
  intro g hg
  obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hg
  refine Finset.mem_filter.mpr ⟨hg, ?_⟩
  rw [← selectedRSCPair_refines_species, hs]

theorem nativeJointSpeciesFiber_disjoint (M q u : ℕ)
    {s t : ExactSpecies14 × ExactSpecies14} (hst : s ≠ t) :
    Disjoint (nativeJointSpeciesFiber M q u s) (nativeJointSpeciesFiber M q u t) :=
  Finset.disjoint_filter.mpr (fun _ _ hs ht => hst (hs.symm.trans ht))

theorem nativeJointRSCFiber_disjoint (M q u : ℕ)
    {s t : IndexedRSC5Tuple × IndexedRSC5Tuple} (hst : s ≠ t) :
    Disjoint (nativeJointRSCFiber M q u s) (nativeJointRSCFiber M q u t) :=
  Finset.disjoint_filter.mpr (fun _ _ hs ht => hst (hs.symm.trans ht))

/-- This is an exact partition of the selected physical remainder. -/
theorem joint_card_eq_native_species_fibers (M q u : ℕ) :
    (jointScreenedObstruction M q u).card =
      ∑ s ∈ (jointScreenedObstruction M q u).image (selectedSpeciesPair M),
        (nativeJointSpeciesFiber M q u s).card :=
  Finset.card_eq_sum_card_image (selectedSpeciesPair M) _

theorem joint_card_eq_native_rsc_fibers (M q u : ℕ) :
    (jointScreenedObstruction M q u).card =
      ∑ s ∈ (jointScreenedObstruction M q u).image (selectedRSCPair M),
        (nativeJointRSCFiber M q u s).card :=
  Finset.card_eq_sum_card_image (selectedRSCPair M) _

theorem selected_cofactor_card_eq_native_species_fibers (M q ell : ℕ) :
    (concreteSelectedTailCofactors M q ell).card =
      ∑ s ∈ (concreteSelectedTailCofactors M q ell).image
        (fun k => selectedSpeciesPair M (ell * k)),
        (nativeSelectedCofactorFiber M q ell s).card :=
  Finset.card_eq_sum_card_image (fun k => selectedSpeciesPair M (ell * k)) _

/-- A native P-B endpoint can have any squarefree rank. This implication uses rank two. -/
theorem pure_two_has_native_PB {n : ℕ} (hn : IsPurePk 2 n) :
    exactSpeciesOf n = .P_B := by
  obtain ⟨_, hk, hj, hc⟩ := hn
  simp only [exactSpeciesOf, classify5Tuple, hk, hj, hc]
  rfl

theorem native_square_species {p : ℕ} (hp : p.Prime) :
    exactSpeciesOf (p * p) = .SQ_A :=
  single_prime_power_species_iff.2.1.mpr ⟨p, hp, by ring⟩

/-- The square diagonal is separate from the distinct-source rank-two branch. -/
theorem ordered_prime_product_species {ell k : ℕ}
    (hell : ell.Prime) (hk : k.Prime) (hle : ell ≤ k) :
    (k = ell ∧ exactSpeciesOf (ell * k) = .SQ_A) ∨
      (ell < k ∧ IsPurePk 2 (ell * k) ∧ exactSpeciesOf (ell * k) = .P_B) := by
  rcases eq_or_lt_of_le hle with h | h
  · subst k
    exact Or.inl ⟨rfl, native_square_species hell⟩
  · have hpure : IsPurePk 2 (ell * k) :=
      (isPurePk_two_iff (by nlinarith [hell.two_le, hk.two_le])).mpr
        ⟨ell, k, hell, hk, h, rfl⟩
    exact Or.inr ⟨h, hpure, pure_two_has_native_PB hpure⟩

theorem selected_cofactor_native_upper_cases {M q ell k : ℕ} (hell : ell.Prime)
    (hk : k ∈ concreteSelectedTailCofactors M q ell) :
    gpfOf (ell * k) = k ∧ (ell * k).minFac = ell ∧
      ((k = ell ∧ exactSpeciesOf (ell * k) = .SQ_A) ∨
        (ell < k ∧ IsPurePk 2 (ell * k) ∧ exactSpeciesOf (ell * k) = .P_B)) := by
  obtain ⟨hkprime, horder, _⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hk
  obtain ⟨hlpf, hgpf⟩ := minFac_and_gpfOf_semiprime hell hkprime horder
  exact ⟨hgpf, hlpf, ordered_prime_product_species hell hkprime horder⟩

theorem selected_cofactor_upper_square_iff {M q ell k : ℕ} (hell : ell.Prime)
    (hk : k ∈ concreteSelectedTailCofactors M q ell) :
    exactSpeciesOf (ell * k) = .SQ_A ↔ k = ell := by
  rcases (selected_cofactor_native_upper_cases hell hk).2.2 with hs | hd
  · exact ⟨fun _ => hs.1, fun _ => hs.2⟩
  · constructor
    · intro h
      rw [hd.2.2] at h
      cases h
    · intro h
      exact False.elim (hd.1.ne h.symm)

theorem selected_cofactor_upper_distinct_iff {M q ell k : ℕ} (hell : ell.Prime)
    (hk : k ∈ concreteSelectedTailCofactors M q ell) :
    exactSpeciesOf (ell * k) = .P_B ↔ ell < k := by
  rcases (selected_cofactor_native_upper_cases hell hk).2.2 with hs | hd
  · constructor
    · intro h
      rw [hs.2] at h
      cases h
    · intro h
      exact False.elim (h.ne hs.1.symm)
  · exact ⟨fun _ => hd.1, fun _ => hd.2.2⟩

theorem selected_cofactor_card_square_add_distinct (M q ell : ℕ) (hell : ell.Prime) :
    (concreteSelectedTailCofactors M q ell).card =
      ((concreteSelectedTailCofactors M q ell).filter
        (fun k => exactSpeciesOf (ell * k) = .SQ_A)).card +
      ((concreteSelectedTailCofactors M q ell).filter
        (fun k => IsPurePk 2 (ell * k))).card := by
  have heq : (concreteSelectedTailCofactors M q ell).filter
      (fun k => ¬ exactSpeciesOf (ell * k) = .SQ_A) =
      (concreteSelectedTailCofactors M q ell).filter
        (fun k => IsPurePk 2 (ell * k)) := by
    apply Finset.filter_congr
    intro k hk
    rcases (selected_cofactor_native_upper_cases hell hk).2.2 with hs | hd
    · simp only [hs.2, not_true_eq_false, false_iff]
      intro h
      have hp := pure_two_has_native_PB h
      rw [hs.2] at hp
      cases hp
    · have hneq : exactSpeciesOf (ell * k) ≠ .SQ_A := by rw [hd.2.2]; intro h; cases h
      exact iff_of_true hneq hd.2.1
  rw [← heq]
  exact (Finset.card_filter_add_card_filter_not
    (s := concreteSelectedTailCofactors M q ell) _).symm

private theorem selected_joint_endpoint_bounds {M q u g : ℕ} (hM : 26 ≤ M)
    (hg : g ∈ jointScreenedObstruction M q u) :
    3 ≤ 2 * M - g ∧ 2 * M - g ≤ M - 1 := by
  obtain ⟨hlo, hhi, _⟩ := (mem_jointScreenedObstruction M q u g).mp hg
  have hU : 3 ≤ 2 * M := by linarith
  have hgE : g ≤ 2 * M := hhi.trans (Nat.sub_le _ _)
  have hbal := Nat.sub_add_cancel hgE
  have hUbal := Nat.sub_add_cancel hU
  have hMbal := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  constructor <;> linarith

theorem native_joint_lower_prime_fiber_empty (M q u : ℕ) (s : ExactSpecies14) :
    nativeJointSpeciesFiber M q u (.P_A, s) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hg
  have hc := (mem_jointScreenedObstruction M q u g).mp hg |>.2.2.2.2.1
  have hspecies : exactSpeciesOf (2 * M - g) = .P_A := congrArg Prod.fst hs
  obtain ⟨p, hp, heq⟩ := single_prime_power_species_iff.1.mp hspecies
  apply hc
  simpa only [heq, pow_one] using hp

/-- The upper species restriction uses the proved native horizon, never the lower rank. -/
theorem canonical_joint_native_upper_cases {M u g : ℕ} (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u)
    (hg : g ∈ jointScreenedObstruction M (canonicalSquareHorizonPrime M) u) :
    exactSpeciesOf g = .SQ_A ∨ (IsPurePk 2 g ∧ exactSpeciesOf g = .P_B) := by
  obtain ⟨ell, k, hell, hk, _, horder, rfl⟩ := canonical_joint_upper_factors hM hqu hg
  rcases ordered_prime_product_species hell hk horder with hs | hd
  · exact Or.inl hs.2
  · exact Or.inr hd.2

theorem canonical_joint_other_upper_species_empty (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (s t : ExactSpecies14)
    (htsq : t ≠ .SQ_A) (htpb : t ≠ .P_B) :
    nativeJointSpeciesFiber M (canonicalSquareHorizonPrime M) u (s, t) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hg
  have ht : exactSpeciesOf g = t := congrArg Prod.snd hs
  rcases canonical_joint_native_upper_cases hM hqu hg with h | h
  · exact htsq (ht.symm.trans h)
  · exact htpb (ht.symm.trans h.2)

/-- Every prime source in the selected lower endpoint lies in its actual rough carrier. -/
private theorem selected_lower_eligible_sources {n : ℕ} (hn : 2 ≤ n) (hmin : 5 ≤ n.minFac) :
    ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  intro p hp
  obtain ⟨hpp, hpd⟩ := (mem_primeSupportFinset_iff (by linarith : 1 ≤ n)).mp hp
  have hp5 : 5 ≤ p := hmin.trans (Nat.minFac_le_of_dvd hpp.two_le hpd)
  rcases lt_or_ge p 11 with hp11 | hp11
  · interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | norm_num at hpp
  · exact Or.inr (Or.inr hp11)

theorem native_joint_lower_species_bounds {M q u g : ℕ} (hM : 26 ≤ M)
    (hg : g ∈ jointScreenedObstruction M q u) :
    speciesMinBirth (exactSpeciesOf (2 * M - g)) 5 7 11 ≤ 2 * M - g ∧
      gpfOf (2 * M - g) ≤
        speciesGPFMaxBound (exactSpeciesOf (2 * M - g)) 5 7 11 (M - 1) := by
  obtain ⟨hlo, hhi⟩ := selected_joint_endpoint_bounds hM hg
  have hmin := (mem_jointScreenedObstruction M q u g).mp hg |>.2.2.2.2.2.1
  exact speciesGPFMaxBound_sound (by norm_num) (by linarith) hhi
    (selected_lower_eligible_sources (by linarith) hmin)

/-- A native lower species first birth tightens the upper cofactor clip in the same row. -/
theorem native_selected_cofactor_species_clip {M q ell k : ℕ}
    (hM : 26 ≤ M) (hell : ell.Prime) (hk : k ∈ concreteSelectedTailCofactors M q ell) :
    let sp := exactSpeciesOf (2 * M - ell * k)
    speciesMinBirth sp 5 7 11 ≤ 2 * M - ell * k ∧
      k ≤ (2 * M - speciesMinBirth sp 5 7 11) / ell ∧
      gpfOf (2 * M - ell * k) ≤ speciesGPFMaxBound sp 5 7 11 (M - 1) := by
  dsimp only
  obtain ⟨_, _, hlo, hhi, hc, hmin, hq⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hk
  have hg : ell * k ∈ jointScreenedObstruction M q 0 :=
    (mem_jointScreenedObstruction M q 0 (ell * k)).mpr
      ⟨hlo, hhi, Nat.not_prime_mul hell.ne_one
        ((mem_concreteSelectedTailCofactors hell.pos).mp hk).1.ne_one,
        by rw [(selected_cofactor_native_upper_cases hell hk).2.1]; exact hell.pos,
        hc, hmin, hq.le⟩
  obtain ⟨hbirth, hgpf⟩ := native_joint_lower_species_bounds hM hg
  refine ⟨hbirth, ?_, hgpf⟩
  apply (Nat.le_div_iff_mul_le hell.pos).mpr
  have hprodE : ell * k ≤ 2 * M := hhi.trans (Nat.sub_le _ _)
  have hbal := Nat.sub_add_cancel hprodE
  have hsum : ell * k + speciesMinBirth (exactSpeciesOf (2 * M - ell * k)) 5 7 11 ≤
      2 * M := by linarith
  simpa only [Nat.mul_comm] using (Nat.le_sub_of_add_le hsum)

/-- The original row masks remain in force after the native species clips are inserted. -/
def nativeClippedSelectedCofactors (M q ell : ℕ)
    (s : ExactSpecies14 × ExactSpecies14) : Finset ℕ :=
  (purePrimeWindow (max ell (M / ell + 1) - 1)
    (min ((2 * M - 3) / ell) ((2 * M - speciesMinBirth s.1 5 7 11) / ell))).filter
    (fun k => ¬ (2 * M - ell * k).Prime ∧
      5 ≤ (2 * M - ell * k).minFac ∧ (2 * M - ell * k).minFac < q ∧
      selectedSpeciesPair M (ell * k) = s ∧
      gpfOf (2 * M - ell * k) ≤ speciesGPFMaxBound s.1 5 7 11 (M - 1))

/-- Native first birth and GPF pruning remove no member of a selected species fiber. -/
theorem nativeSelectedCofactorFiber_eq_clipped (M q ell : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) (s : ExactSpecies14 × ExactSpecies14) :
    nativeSelectedCofactorFiber M q ell s = nativeClippedSelectedCofactors M q ell s := by
  ext k
  constructor
  · intro hk
    obtain ⟨hkrow, hsp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hwin, hc, hmin, hq⟩ := Finset.mem_filter.mp hkrow
    obtain ⟨hlo, hhi, hkp⟩ := mem_purePrimeWindow.mp hwin
    have hlow : exactSpeciesOf (2 * M - ell * k) = s.1 := congrArg Prod.fst hsp
    obtain ⟨_, hclip, hgpf⟩ := native_selected_cofactor_species_clip hM hell hkrow
    rw [hlow] at hclip hgpf
    exact Finset.mem_filter.mpr
      ⟨mem_purePrimeWindow.mpr ⟨hlo, le_min hhi hclip, hkp⟩, hc, hmin, hq, hsp, hgpf⟩
  · intro hk
    obtain ⟨hwin, hc, hmin, hq, hsp, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi, hkp⟩ := mem_purePrimeWindow.mp hwin
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_purePrimeWindow.mpr ⟨hlo, hhi.trans (min_le_left _ _), hkp⟩, hc, hmin, hq⟩, hsp⟩

theorem nativeSelectedCofactorFiber_le_clipped_pi (M q ell : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) (s : ExactSpecies14 × ExactSpecies14) :
    (nativeSelectedCofactorFiber M q ell s).card ≤
      Nat.primeCounting
        (min ((2 * M - 3) / ell) ((2 * M - speciesMinBirth s.1 5 7 11) / ell)) -
          Nat.primeCounting (max ell (M / ell + 1) - 1) := by
  rw [nativeSelectedCofactorFiber_eq_clipped M q ell hM hell s]
  exact (Finset.card_filter_le _ _).trans_eq (card_purePrimeWindow _ _)

theorem native_joint_species_fiber_empty_of_birth {M q u : ℕ} (hM : 26 ≤ M)
    (s t : ExactSpecies14) (hbirth : M - 1 < speciesMinBirth s 5 7 11) :
    nativeJointSpeciesFiber M q u (s, t) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hg
  have hb := (native_joint_lower_species_bounds hM hg).1
  have hsp : exactSpeciesOf (2 * M - g) = s := congrArg Prod.fst hs
  rw [hsp] at hb
  exact hbirth.not_ge (hb.trans (selected_joint_endpoint_bounds hM hg).2)

/-- The native fibers preserve the exact selected reciprocal cardinality. -/
theorem canonical_joint_card_eq_native_selected_fibers (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    (jointScreenedObstruction M (canonicalSquareHorizonPrime M) u).card =
      ∑ ell ∈ concreteUpperTailOwners M u,
        ∑ s ∈ (concreteSelectedTailCofactors M (canonicalSquareHorizonPrime M + 1) ell).image
          (fun k => selectedSpeciesPair M (ell * k)),
          (nativeSelectedCofactorFiber M (canonicalSquareHorizonPrime M + 1) ell s).card := by
  rw [canonical_joint_card_eq_selected_reciprocal_sum M u hM hqu]
  exact Finset.sum_congr rfl (fun ell _ => selected_cofactor_card_eq_native_species_fibers M _ ell)

theorem canonical_native_species_budget_balance (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) =
        (concreteEarlierLosses M q).card +
          (squareHorizonFailureSet M (concretePromotionDonors M q)).card +
            ∑ s ∈ (jointScreenedObstruction M q u).image (selectedSpeciesPair M),
              (nativeJointSpeciesFiber M q u s).card := by
  dsimp only
  rw [← joint_card_eq_native_species_fibers]
  exact canonical_joint_budget_balance M u hM hqu huM

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
