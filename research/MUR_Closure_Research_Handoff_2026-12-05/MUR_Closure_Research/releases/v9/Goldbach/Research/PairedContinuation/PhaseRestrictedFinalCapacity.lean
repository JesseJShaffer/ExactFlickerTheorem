module

public import Goldbach.Research.PairedContinuation.ConcreteGroupedTailLedger

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open Goldbach.Research.PrimorialContinuation (finalPrimeCofactors finalPrimeCofactors_eq_singleton)
open Topologies.PrimeModularSignatures (mod12UnitRailsFinset prime_mod_twelve_mem_unitRails)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)
open ExactSpecies.FourRailPrimeSpecies (rough_purePk_mod12_rail_determined_by_factors)

noncomputable section

/-- Exact prime cofactors whose upper reflections survive the native rail and finite screen. -/
def phaseRestrictedFinalCofactors (M q : ℕ) (T : Finset ℕ) : Finset ℕ :=
  if q ∣ 2 * M then ∅ else
    (finalPrimeCofactors q (M - 1)).filter
      (fun k => (2 * M - q * k) % 12 ∈ mod12UnitRailsFinset ∧
        ∀ t ∈ T, ¬ t ∣ 2 * M - q * k)

def phaseRestrictedFinalCapacity (M q : ℕ) (T : Finset ℕ) : ℕ :=
  (phaseRestrictedFinalCofactors M q T).card

def phaseRestrictedFinalSlackCofactors (M q : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (phaseRestrictedFinalCofactors M q T).filter (fun k => ¬ (2 * M - q * k).Prime)

def phaseRestrictedFinalSlackImage (M q : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (phaseRestrictedFinalSlackCofactors M q T).image (fun k => 2 * M - q * k)

theorem mem_phaseRestrictedFinalCofactors (M q k : ℕ) (T : Finset ℕ) :
    k ∈ phaseRestrictedFinalCofactors M q T ↔
      ¬ q ∣ 2 * M ∧ k ∈ finalPrimeCofactors q (M - 1) ∧
        (2 * M - q * k) % 12 ∈ mod12UnitRailsFinset ∧
          ∀ t ∈ T, ¬ t ∣ 2 * M - q * k := by
  classical
  by_cases h : q ∣ 2 * M <;> simp [phaseRestrictedFinalCofactors, h]

theorem phaseRestrictedFinalCofactors_subset (M q : ℕ) (T : Finset ℕ) :
    phaseRestrictedFinalCofactors M q T ⊆ finalPrimeCofactors q (M - 1) := by
  intro k hk
  exact ((mem_phaseRestrictedFinalCofactors M q k T).mp hk).2.1

theorem phaseRestrictedFinalCapacity_le_guarded (M q : ℕ) (hq : 0 < q) (T : Finset ℕ) :
    phaseRestrictedFinalCapacity M q T ≤ guardedLastSourcePrimeCapacity M q := by
  by_cases h : q ∣ 2 * M
  · simp [phaseRestrictedFinalCapacity, phaseRestrictedFinalCofactors,
      guardedLastSourcePrimeCapacity, h]
  · rw [guardedLastSourcePrimeCapacity, ite_eq_right h]
    change _ ≤ Nat.primeCounting ((M - 1) / q) - Nat.primeCounting (q - 1)
    rw [← card_finalPrimeCofactors_exact q (M - 1) hq]
    exact Finset.card_le_card (phaseRestrictedFinalCofactors_subset M q T)

theorem phaseRestrictedFinalCofactors_antitone (M q : ℕ) {T U : Finset ℕ} (hTU : T ⊆ U) :
    phaseRestrictedFinalCofactors M q U ⊆ phaseRestrictedFinalCofactors M q T := by
  intro k hk
  obtain ⟨hq, hk, hrail, hclear⟩ := (mem_phaseRestrictedFinalCofactors M q k U).mp hk
  exact (mem_phaseRestrictedFinalCofactors M q k T).mpr
    ⟨hq, hk, hrail, fun t ht => hclear t (hTU ht)⟩

theorem phaseRestrictedFinalCapacity_antitone (M q : ℕ) {T U : Finset ℕ} (hTU : T ⊆ U) :
    phaseRestrictedFinalCapacity M q U ≤ phaseRestrictedFinalCapacity M q T :=
  Finset.card_le_card (phaseRestrictedFinalCofactors_antitone M q hTU)

/-- The inclusive lower endpoint retains the square exactly once. -/
theorem phaseRestrictedFinalCapacity_exact_window (M q : ℕ) (T : Finset ℕ) :
    phaseRestrictedFinalCapacity M q T = if q ∣ 2 * M then 0 else
      ((Finset.Icc q ((M - 1) / q)).filter (fun k => k.Prime ∧
        (2 * M - q * k) % 12 ∈ mod12UnitRailsFinset ∧
          ∀ t ∈ T, ¬ t ∣ 2 * M - q * k)).card := by
  classical
  by_cases h : q ∣ 2 * M
  · simp [phaseRestrictedFinalCapacity, phaseRestrictedFinalCofactors, h]
  · simp only [phaseRestrictedFinalCapacity, phaseRestrictedFinalCofactors,
      ite_eq_right h, finalPrimeCofactors, Finset.filter_filter]

/-- Every final cofactor is placed in the original physical upper bank interval. -/
theorem finalCofactor_reflection_bounds {M q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hk : k ∈ finalPrimeCofactors q (M - 1)) :
    q * k ≤ 2 * M ∧ M < 2 * M - q * k ∧ 2 * M - q * k ≤ 2 * M - 3 ∧
      3 ≤ q * k ∧ q * k ≤ M - 1 := by
  obtain ⟨hI, _⟩ := Finset.mem_filter.mp hk
  obtain ⟨hqk, hkhi⟩ := Finset.mem_Icc.mp hI
  have hupper : q * k ≤ M - 1 := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq.pos).mp hkhi
  have hlower : 3 ≤ q * k := by nlinarith
  have hM : 1 ≤ M := by
    by_contra h
    have hz : M = 0 := Nat.eq_zero_of_not_pos h
    rw [hz] at hupper
    simp only [Nat.zero_sub] at hupper
    linarith
  have hpred := Nat.sub_add_cancel hM
  have hphys : q * k ≤ 2 * M := hupper.trans ((Nat.sub_le M 1).trans (by linarith))
  have hbal := Nat.sub_add_cancel hphys
  refine ⟨hphys, by linarith, ?_, hlower, hupper⟩
  exact Nat.sub_le_sub_left hlower (2 * M)

theorem finalCofactor_reflection_injective {M q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Set.InjOn (fun k => 2 * M - q * k) (↑(finalPrimeCofactors q (M - 1)) : Set ℕ) := by
  intro k hk j hj heq
  have hkbal := Nat.sub_add_cancel (finalCofactor_reflection_bounds hq hq5 hk).1
  have hjbal := Nat.sub_add_cancel (finalCofactor_reflection_bounds hq hq5 hj).1
  exact Nat.mul_left_cancel hq.pos (by linarith : q * k = q * j)

theorem phaseRestrictedFinalSlackImage_card {M q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (T : Finset ℕ) :
    (phaseRestrictedFinalSlackImage M q T).card =
      (phaseRestrictedFinalSlackCofactors M q T).card := by
  apply Finset.card_image_of_injOn
  intro k hk j hj heq
  exact finalCofactor_reflection_injective hq hq5
    (phaseRestrictedFinalCofactors_subset M q T (Finset.mem_filter.mp hk).1)
    (phaseRestrictedFinalCofactors_subset M q T (Finset.mem_filter.mp hj).1) heq

theorem upperPrime_avoids_bounded_screen {M g : ℕ} (hg : g.Prime) (hMg : M < g)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M) :
    ∀ t ∈ T, ¬ t ∣ g := by
  intro t ht hd
  have heq := (Nat.prime_dvd_prime_iff_eq (hT t ht).1 hg).mp hd
  exact hMg.not_ge (heq ▸ (hT t ht).2)

/-- The new capacity bounds actual failures without a positive-surplus premise. -/
theorem physicalDonor_failure_card_le_phase (s : PnPlusOneEvolutionStep)
    {M : ℕ} (D : Finset ℕ) (hM : 3 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M) :
    (squareHorizonFailureSet M D).card ≤ phaseRestrictedFinalCapacity M s.p_next T := by
  by_cases hres : s.p_next ∣ 2 * M
  · rw [physicalDonor_failures_eq_empty_of_target_divisor s D hM hq hstop hD hclear hres,
      Finset.card_empty]
    exact Nat.zero_le _
  · apply Finset.card_le_card_of_injOn (fun g => (2 * M - g) / s.p_next)
    · intro g hg
      obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
      obtain ⟨k, hk, hprod⟩ :=
        (physicalDonor_failure_cofactor_iff s hM hq hstop (hD hgD)
          (hclear g hgD)).mp hfail
      have hgdata := mem_purePrimeWindow.mp (hD hgD)
      have hgE : g ≤ 2 * M := hgdata.2.1.trans (Nat.sub_le _ _)
      have href : 2 * M - s.p_next * k = g := by
        rw [← hprod, Nat.sub_sub_self hgE]
      change (2 * M - g) / s.p_next ∈ phaseRestrictedFinalCofactors M s.p_next T
      rw [hprod, Nat.mul_div_cancel_left k s.hp_next.pos]
      apply (mem_phaseRestrictedFinalCofactors M s.p_next k T).mpr
      refine ⟨hres, hk, ?_, ?_⟩
      · rw [href]
        apply prime_mod_twelve_mem_unitRails hgdata.2.2
        have hbound := finalCofactor_reflection_bounds s.hp_next hq hk
        rw [href] at hbound
        have hMbig : 4 ≤ M := by
          have := hbound.2.2.2.2
          have := hbound.2.2.2.1
          have hpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
          nlinarith
        linarith
      · rw [href]
        exact upperPrime_avoids_bounded_screen hgdata.2.2 hgdata.1 T hT
    · exact physicalDonor_failure_injective s D hM hq hstop hD hclear

theorem canonicalSquareHorizon_failure_card_le_phase
    (M : ℕ) (D : Finset ℕ) (hM : 26 ≤ M)
    (hD : D ⊆ purePrimeWindow M (2 * M - 3))
    (hclear : ∀ g ∈ D, ∀ p < canonicalSquareHorizonPrime M,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M) :
    (squareHorizonFailureSet M D).card ≤
      phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  have hclear' : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g := by simpa only [hq] using hclear
  simpa only [hq] using
    physicalDonor_failure_card_le_phase s D (by linarith) hq5 hstop hD hclear' T hT

/-- A prime upper reflection of a final cofactor is an actual final-owner failure. -/
theorem finalCofactor_prime_reflection_mem_failure {M q k : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hk : k ∈ finalPrimeCofactors q (M - 1))
    (hg : (2 * M - q * k).Prime) :
    2 * M - q * k ∈ squareHorizonFailureSet M (concretePromotionDonors M q) := by
  have hb := finalCofactor_reflection_bounds hq hq5 hk
  have hkprime := (Finset.mem_filter.mp hk).2
  have hqk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hn : 2 * M - (2 * M - q * k) = q * k := Nat.sub_sub_self hb.1
  have hnmin : (2 * M - (2 * M - q * k)).minFac = q := by
    rw [hn]
    exact (minFac_and_gpfOf_semiprime hq hkprime hqk).1
  have hcomp : ¬ (2 * M - (2 * M - q * k)).Prime := by
    rw [hn]
    exact Nat.not_prime_mul hq.ne_one hkprime.ne_one
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨mem_purePrimeWindow.mpr ⟨hb.2.1, hb.2.2.1, hg⟩, ?_⟩, hcomp⟩
  intro hbad
  obtain ⟨p, hp, hgp⟩ := Finset.mem_biUnion.mp hbad
  have hpq := (Finset.mem_filter.mp hp).2.1
  have heq := (Finset.mem_filter.mp hgp).2.2
  rw [hnmin] at heq
  exact hpq.ne heq.symm

/-- Every actual final failure is represented by exactly the prime-reflecting screened cofactor. -/
theorem canonical_phase_prime_image_eq_failures (M : ℕ) (hM : 26 ≤ M)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M) :
    ((phaseRestrictedFinalCofactors M (canonicalSquareHorizonPrime M) T).filter
      (fun k => (2 * M - canonicalSquareHorizonPrime M * k).Prime)).image
        (fun k => 2 * M - canonicalSquareHorizonPrime M * k) =
      squareHorizonFailureSet M (concretePromotionDonors M (canonicalSquareHorizonPrime M)) := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  rw [← hq]
  let D := concretePromotionDonors M s.p_next
  have hD : D ⊆ purePrimeWindow M (2 * M - 3) := Finset.sdiff_subset
  have hclear : ∀ g ∈ D, ∀ p < s.p_next,
      p.Prime → p ∣ (2 * M - g) → p = 2 * M - g :=
    fun g hg => concrete_promotion_proper_clear (by linarith : 3 ≤ M) hg
  ext g
  constructor
  · intro hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hkC, hkprime⟩ := Finset.mem_filter.mp hk
    exact finalCofactor_prime_reflection_mem_failure s.hp_next hq5
      (phaseRestrictedFinalCofactors_subset M s.p_next T hkC) hkprime
  · intro hg
    have hgF : g ∈ squareHorizonFailureSet M D := hg
    obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hgF
    have hgdata := mem_purePrimeWindow.mp (hD hgD)
    have hgE : g ≤ 2 * M := hgdata.2.1.trans (Nat.sub_le _ _)
    have hres : ¬ s.p_next ∣ 2 * M := by
      intro hd
      have hempty := physicalDonor_failures_eq_empty_of_target_divisor s D
        (by linarith : 3 ≤ M) hq5 hstop hD hclear hd
      rw [hempty] at hgF
      exact Finset.notMem_empty g hgF
    obtain ⟨k, hk, hprod⟩ :=
      (physicalDonor_failure_cofactor_iff s (by linarith : 3 ≤ M) hq5 hstop
        (hD hgD) (hclear g hgD)).mp hfail
    have href : 2 * M - s.p_next * k = g := by
      rw [← hprod, Nat.sub_sub_self hgE]
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨?_, ?_⟩, href⟩
    · apply (mem_phaseRestrictedFinalCofactors M s.p_next k T).mpr
      rw [href]
      exact ⟨hres, hk, prime_mod_twelve_mem_unitRails hgdata.2.2 (by linarith),
        upperPrime_avoids_bounded_screen hgdata.2.2 hgdata.1 T hT⟩
    · simpa only [href] using hgdata.2.2

/-- The screened capacity is actual failure count plus precisely its composite upper image. -/
theorem canonical_phase_capacity_eq_failures_add_slack (M : ℕ) (hM : 26 ≤ M)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M) :
    let q := canonicalSquareHorizonPrime M
    phaseRestrictedFinalCapacity M q T =
      (squareHorizonFailureSet M (concretePromotionDonors M q)).card +
        (phaseRestrictedFinalSlackImage M q T).card := by
  dsimp only
  obtain ⟨hq, hq5, _, _⟩ := canonicalSquareHorizonPrime_spec M hM
  have himage := congrArg Finset.card (canonical_phase_prime_image_eq_failures M hM T hT)
  rw [Finset.card_image_of_injOn] at himage
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := phaseRestrictedFinalCofactors M (canonicalSquareHorizonPrime M) T)
      (fun k => (2 * M - canonicalSquareHorizonPrime M * k).Prime)
    rw [himage] at hsplit
    rw [phaseRestrictedFinalSlackImage_card hq hq5 T]
    exact hsplit.symm
  · intro k hk j hj heq
    exact finalCofactor_reflection_injective hq hq5
      (phaseRestrictedFinalCofactors_subset M _ T (Finset.mem_filter.mp hk).1)
      (phaseRestrictedFinalCofactors_subset M _ T (Finset.mem_filter.mp hj).1) heq

/-- At a complete bank, slack has the final lower owner and an upper owner beyond the bank. -/
theorem canonical_phase_slack_image_at_cutoff (M u g : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    g ∈ phaseRestrictedFinalSlackImage M (canonicalSquareHorizonPrime M)
        (derivedGeneratorFinset u) ↔
      M < g ∧ g ≤ 2 * M - 3 ∧ ¬ g.Prime ∧ u < g.minFac ∧
        ¬ (2 * M - g).Prime ∧ (2 * M - g).minFac = canonicalSquareHorizonPrime M := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  rw [← hq] at hqu ⊢
  constructor
  · intro hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hkC, hcomp⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkF, _, hclear⟩ :=
      (mem_phaseRestrictedFinalCofactors M s.p_next k (derivedGeneratorFinset u)).mp hkC
    have hb := finalCofactor_reflection_bounds s.hp_next hq5 hkF
    have hkprime := (Finset.mem_filter.mp hkF).2
    have horder := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkF).1).1
    refine ⟨hb.2.1, hb.2.2.1, hcomp, ?_, ?_, ?_⟩
    · by_contra h
      have hp := Nat.minFac_prime (show 2 * M - s.p_next * k ≠ 1 by linarith [hb.2.1])
      exact hclear _ (mem_derivedGeneratorFinset_iff_prime.mpr ⟨le_of_not_gt h, hp⟩)
        (Nat.minFac_dvd _)
    · rw [Nat.sub_sub_self hb.1]
      exact Nat.not_prime_mul s.hp_next.ne_one hkprime.ne_one
    · rw [Nat.sub_sub_self hb.1]
      exact (minFac_and_gpfOf_semiprime s.hp_next hkprime horder).1
  · rintro ⟨hMg, hghi, hgc, hmin, hnc, hnmin⟩
    have hgE : g ≤ 2 * M := hghi.trans (Nat.sub_le _ _)
    have hbal := Nat.sub_add_cancel hgE
    have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
    have hEpred := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
    have hn3 : 3 ≤ 2 * M - g := by linarith
    have hnhi : 2 * M - g ≤ M - 1 := by linarith
    have hclear : ∀ p < s.p_next, p.Prime → p ∣ (2 * M - g) → p = 2 * M - g := by
      intro p hpq hp hd
      have hle := Nat.minFac_le_of_dvd hp.two_le hd
      rw [hnmin] at hle
      exact False.elim (hpq.not_ge hle)
    obtain ⟨_, k, hk, hprod⟩ := nativeLastSourceComposite_factor s hq5 hstop
      (by linarith : 2 ≤ 2 * M - g) hnhi hclear hnc
    have href : 2 * M - s.p_next * k = g := by
      rw [← hprod, Nat.sub_sub_self hgE]
    have hres : ¬ s.p_next ∣ 2 * M := by
      intro hd
      have hdn : s.p_next ∣ 2 * M - g := by
        rw [← hnmin]
        exact Nat.minFac_dvd _
      have hdg := Nat.dvd_sub hd hdn
      rw [Nat.sub_sub_self hgE] at hdg
      exact hmin.not_ge ((Nat.minFac_le_of_dvd s.hp_next.two_le hdg).trans hqu)
    have hcop2 : g.Coprime 2 := Nat.coprime_of_lt_minFac (by norm_num) (by linarith)
    have hcop3 : g.Coprime 3 := Nat.coprime_of_lt_minFac (by norm_num) (by linarith)
    have hrail : g % 12 ∈ mod12UnitRailsFinset :=
      rough_purePk_mod12_rail_determined_by_factors (hcop2.mul_right hcop3)
    have hscreen : ∀ t ∈ derivedGeneratorFinset u, ¬ t ∣ g := by
      intro t ht hd
      obtain ⟨htu, htp⟩ := mem_derivedGeneratorFinset_iff_prime.mp ht
      exact hmin.not_ge ((Nat.minFac_le_of_dvd htp.two_le hd).trans htu)
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨?_, ?_⟩, href⟩
    · apply (mem_phaseRestrictedFinalCofactors M s.p_next k (derivedGeneratorFinset u)).mpr
      rw [href]
      exact ⟨hres, hk, hrail, hscreen⟩
    · simpa only [href] using hgc

/-- Completing the upper square horizon removes the composite part of the screened catalog. -/
theorem canonical_phase_slack_empty_at_upper_horizon (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (hu : (2 * M - 3).sqrt ≤ u) :
    phaseRestrictedFinalSlackImage M (canonicalSquareHorizonPrime M)
      (derivedGeneratorFinset u) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨hMg, hghi, hgc, hmin, _⟩ :=
    (canonical_phase_slack_image_at_cutoff M u g hM hqu).mp hg
  have hsq : g.minFac * g.minFac ≤ g := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < g by linarith) hgc
  exact hmin.not_ge ((Nat.le_sqrt.mpr (hsq.trans hghi)).trans hu)

theorem canonical_phase_capacity_exact_at_upper_horizon (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (hu : (2 * M - 3).sqrt ≤ u)
    (huM : u ≤ M) :
    phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u) =
      (squareHorizonFailureSet M
        (concretePromotionDonors M (canonicalSquareHorizonPrime M))).card := by
  rw [canonical_phase_capacity_eq_failures_add_slack M hM _
    (fun t ht => ⟨(mem_derivedGeneratorFinset_iff_prime.mp ht).2,
      (mem_derivedGeneratorFinset_iff_prime.mp ht).1.trans huM⟩),
    canonical_phase_slack_empty_at_upper_horizon M u hM hqu hu,
    Finset.card_empty, Nat.add_zero]

/-- A hit on the sole remaining square eliminates the entire final-source catalog. -/
theorem phaseRestrictedFinalCapacity_zero_of_singleton_hit (s : PnPlusOneEvolutionStep)
    (M : ℕ) (T : Finset ℕ) (hon : s.p_next ^ 2 ≤ M - 1)
    (hoff : M - 1 < s.p_next * s.p_after)
    (hhit : ∃ t ∈ T, t ∣ 2 * M - s.p_next ^ 2) :
    phaseRestrictedFinalCapacity M s.p_next T = 0 := by
  have hsingle := finalPrimeCofactors_eq_singleton s.hp_next
    ⟨s.hp_after, s.h_lt, s.h_adj⟩ hon hoff
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨_, hkF, _, hclear⟩ := (mem_phaseRestrictedFinalCofactors M s.p_next k T).mp hk
  rw [hsingle, Finset.mem_singleton] at hkF
  subst k
  obtain ⟨t, ht, hd⟩ := hhit
  exact hclear t ht (by simpa only [pow_two] using hd)

theorem phaseRestrictedFinalCapacity_zero_of_singleton_off_rail (s : PnPlusOneEvolutionStep)
    (M : ℕ) (T : Finset ℕ) (hon : s.p_next ^ 2 ≤ M - 1)
    (hoff : M - 1 < s.p_next * s.p_after)
    (hoffrail : (2 * M - s.p_next ^ 2) % 12 ∉ mod12UnitRailsFinset) :
    phaseRestrictedFinalCapacity M s.p_next T = 0 := by
  have hsingle := finalPrimeCofactors_eq_singleton s.hp_next
    ⟨s.hp_after, s.h_lt, s.h_adj⟩ hon hoff
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨_, hkF, hrail, _⟩ := (mem_phaseRestrictedFinalCofactors M s.p_next k T).mp hk
  rw [hsingle, Finset.mem_singleton] at hkF
  subst k
  exact hoffrail (by simpa only [pow_two] using hrail)

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
