module

public import Goldbach.Research.PairedContinuation.PhaseRestrictedFinalCapacity
public import Goldbach.Research.PairedContinuation.ShortPeriodVetoRefinement

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)

noncomputable section

/-- One physical remainder includes the earlier-owner excess and the final-owner slack. -/
def jointScreenedObstruction (M q u : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2 * M - 3)).filter (fun g =>
    ¬ g.Prime ∧ u < g.minFac ∧ ¬ (2 * M - g).Prime ∧
      5 ≤ (2 * M - g).minFac ∧ (2 * M - g).minFac ≤ q)

theorem mem_jointScreenedObstruction (M q u g : ℕ) :
    g ∈ jointScreenedObstruction M q u ↔
      M < g ∧ g ≤ 2 * M - 3 ∧ ¬ g.Prime ∧ u < g.minFac ∧
        ¬ (2 * M - g).Prime ∧ 5 ≤ (2 * M - g).minFac ∧
          (2 * M - g).minFac ≤ q := by
  simp only [jointScreenedObstruction, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

theorem jointScreenedObstruction_antitone (M q : ℕ) {u v : ℕ} (huv : u ≤ v) :
    jointScreenedObstruction M q v ⊆ jointScreenedObstruction M q u := by
  intro g hg
  obtain ⟨hlo, hhi, hc, hmin, hn⟩ := (mem_jointScreenedObstruction M q v g).mp hg
  exact (mem_jointScreenedObstruction M q u g).mpr
    ⟨hlo, hhi, hc, lt_of_le_of_lt huv hmin, hn⟩

theorem jointScreenedObstruction_empty_upper_horizon (M q u : ℕ)
    (hu : (2 * M - 3).sqrt ≤ u) : jointScreenedObstruction M q u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨hlo, hhi, hc, hmin, _⟩ := (mem_jointScreenedObstruction M q u g).mp hg
  have hsquare : g.minFac * g.minFac ≤ g := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (Nat.zero_le M |>.trans_lt hlo) hc
  exact hmin.not_ge ((Nat.le_sqrt.mpr (hsquare.trans hhi)).trans hu)

/-- The strict cube horizon excludes a composite cofactor by direct least-factor arithmetic. -/
theorem roughComposite_prime_factors {g r : ℕ} (hg : 2 ≤ g) (hc : ¬ g.Prime)
    (hrough : r ≤ g.minFac) (hcube : g < r ^ 3) :
    ∃ ell k : ℕ, ell.Prime ∧ k.Prime ∧ r ≤ ell ∧ ell ≤ k ∧ g = ell * k := by
  let ell := g.minFac
  let k := g / ell
  have hell : ell.Prime := Nat.minFac_prime (by linarith)
  have hprod : ell * k = g := Nat.mul_div_cancel' (Nat.minFac_dvd g)
  have hsquare : ell * ell ≤ g := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < g by linarith) hc
  have horder : ell ≤ k := Nat.le_of_mul_le_mul_left
    (by simpa only [hprod] using hsquare) hell.pos
  have hkprime : k.Prime := by
    by_contra hkc
    have hk2 : 2 ≤ k := hell.two_le.trans horder
    have hkp := Nat.minFac_prime (show k ≠ 1 by linarith)
    have hkg : k ∣ g := by
      rw [← hprod]
      exact dvd_mul_left k ell
    have hlarge : ell ≤ k.minFac :=
      Nat.minFac_le_of_dvd hkp.two_le ((Nat.minFac_dvd k).trans hkg)
    have hksquare : k.minFac * k.minFac ≤ k := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < k by linarith) hkc
    have hthird : ell ^ 3 ≤ g := calc
      ell ^ 3 = ell * (ell * ell) := by ring
      _ ≤ ell * (k.minFac * k.minFac) :=
        Nat.mul_le_mul_left ell (Nat.mul_le_mul hlarge hlarge)
      _ ≤ ell * k := Nat.mul_le_mul_left ell hksquare
      _ = g := hprod
    exact hcube.not_ge ((Nat.pow_le_pow_left hrough 3).trans hthird)
  exact ⟨ell, k, hell, hkprime, hrough, horder, hprod.symm⟩

theorem canonical_joint_upper_factors {M u g : ℕ} (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u)
    (hg : g ∈ jointScreenedObstruction M (canonicalSquareHorizonPrime M) u) :
    ∃ ell k : ℕ, ell.Prime ∧ k.Prime ∧ u < ell ∧ ell ≤ k ∧ g = ell * k := by
  obtain ⟨hlo, hhi, hc, hmin, _⟩ := (mem_jointScreenedObstruction _ _ _ _).mp hg
  obtain ⟨s, hq, _, _, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  have hrough : s.p_after ≤ g.minFac := by
    by_contra h
    have hqmin : s.p_next < g.minFac := by rw [hq]; exact hqu.trans_lt hmin
    exact s.h_adj g.minFac hqmin (lt_of_not_ge h) (Nat.minFac_prime (by linarith))
  have hcube := hhi.trans_lt (concrete_upper_horizon_lt_native_cube s (by linarith) hstop)
  obtain ⟨ell, k, hell, hk, _, horder, hprod⟩ :=
    roughComposite_prime_factors (by linarith : 2 ≤ g) hc hrough hcube
  have heq : g.minFac = ell := by
    rw [hprod]
    exact (minFac_and_gpfOf_semiprime hell hk horder).1
  exact ⟨ell, k, hell, hk, by simpa only [heq] using hmin, horder, hprod⟩

/-- The successor in the lower filter changes its strict endpoint to an inclusive owner cutoff. -/
def jointScreenedSemiprimeCatalog (M q u : ℕ) : Finset ℕ :=
  (concreteUpperTailOwners M u).biUnion (concreteSelectedSemiprimeRow M (q + 1))

theorem canonical_joint_eq_semiprime_catalog (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    jointScreenedObstruction M (canonicalSquareHorizonPrime M) u =
      jointScreenedSemiprimeCatalog M (canonicalSquareHorizonPrime M) u := by
  ext g
  constructor
  · intro hg
    obtain ⟨ell, k, hell, hk, hue, horder, rfl⟩ := canonical_joint_upper_factors hM hqu hg
    obtain ⟨hlo, hhi, _, _, hnc, hn5, hnq⟩ := (mem_jointScreenedObstruction _ _ _ _).mp hg
    have hsquare : ell * ell ≤ 2 * M - 3 := (Nat.mul_le_mul_left ell horder).trans hhi
    refine Finset.mem_biUnion.mpr ⟨ell, Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr hsquare, hell⟩, hue⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, (mem_concreteSelectedTailCofactors hell.pos).mpr
      ⟨hk, horder, hlo, hhi, hnc, hn5, Nat.lt_succ_iff.mpr hnq⟩, rfl⟩
  · intro hg
    obtain ⟨ell, hellO, hgell⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hellP, hellu⟩ := Finset.mem_filter.mp hellO
    have hell := (Nat.mem_primesLE.mp hellP).2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hgell
    obtain ⟨hkprime, horder, hlo, hhi, hnc, hn5, hnq⟩ :=
      (mem_concreteSelectedTailCofactors hell.pos).mp hk
    exact (mem_jointScreenedObstruction _ _ _ _).mpr
      ⟨hlo, hhi, Nat.not_prime_mul hell.ne_one hkprime.ne_one,
        by simpa only [(minFac_and_gpfOf_semiprime hell hkprime horder).1] using hellu,
        hnc, hn5, Nat.lt_succ_iff.mp hnq⟩

theorem jointScreenedSemiprimeCatalog_card (M q u : ℕ) :
    (jointScreenedSemiprimeCatalog M q u).card =
      ∑ ell ∈ concreteUpperTailOwners M u, (concreteSelectedTailCofactors M (q + 1) ell).card := by
  unfold jointScreenedSemiprimeCatalog
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro ell hell
    exact concrete_selected_semiprime_row_card M (q + 1) ell
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2.pos
  · intro ell hell t ht hne
    exact concrete_selected_semiprime_rows_disjoint M (q + 1)
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp ht).1).2 hne

theorem jointScreenedSemiprimeCatalog_le_reciprocal_pi_sum (M q u : ℕ) :
    (jointScreenedSemiprimeCatalog M q u).card ≤
      ∑ ell ∈ concreteUpperTailOwners M u,
        (Nat.primeCounting ((2 * M - 3) / ell) -
          Nat.primeCounting (max ell (M / ell + 1) - 1)) := by
  rw [jointScreenedSemiprimeCatalog_card]
  apply Finset.sum_le_sum
  intro ell _
  exact (Finset.card_filter_le _ _).trans_eq (card_purePrimeWindow _ _)

/-- The earlier and final lower owners partition the common-screen composite remainder. -/
theorem canonical_joint_eq_tail_union_final_slack (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    jointScreenedObstruction M (canonicalSquareHorizonPrime M) u =
      concreteSelectedCreditTail M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u) ∪
        phaseRestrictedFinalSlackImage M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u) := by
  ext g
  rw [mem_jointScreenedObstruction, Finset.mem_union,
    concrete_selected_tail_at_bank_cutoff (by linarith : 6 ≤ M) hqu,
    canonical_phase_slack_image_at_cutoff M u g hM hqu]
  constructor
  · rintro ⟨hlo, hhi, hgc, hgu, hnc, hn5, hnq⟩
    rcases lt_or_eq_of_le hnq with hlt | heq
    · exact Or.inl ⟨hlo, hhi, hgc, hgu, hnc, hn5, hlt⟩
    · exact Or.inr ⟨hlo, hhi, hgc, hgu, hnc, heq⟩
  · rintro (⟨hlo, hhi, hgc, hgu, hnc, hn5, hlt⟩ | ⟨hlo, hhi, hgc, hgu, hnc, heq⟩)
    · exact ⟨hlo, hhi, hgc, hgu, hnc, hn5, hlt.le⟩
    · exact ⟨hlo, hhi, hgc, hgu, hnc,
        by rw [heq]; exact (canonicalSquareHorizonPrime_spec M hM).2.1, heq.le⟩

theorem canonical_tail_disjoint_final_slack (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    Disjoint
      (concreteSelectedCreditTail M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u))
      (phaseRestrictedFinalSlackImage M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u)) := by
  apply Finset.disjoint_left.mpr
  intro g ht hs
  obtain ⟨_, _, _, _, _, _, hlt⟩ :=
    (concrete_selected_tail_at_bank_cutoff (by linarith : 6 ≤ M) hqu).mp ht
  obtain ⟨_, _, _, _, _, heq⟩ := (canonical_phase_slack_image_at_cutoff M u g hM hqu).mp hs
  exact hlt.ne heq

theorem canonical_joint_card_eq_tail_add_slack (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    (jointScreenedObstruction M (canonicalSquareHorizonPrime M) u).card =
      (concreteSelectedCreditTail M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u)).card +
        (phaseRestrictedFinalSlackImage M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u)).card := by
  rw [canonical_joint_eq_tail_union_final_slack M u hM hqu,
    Finset.card_union_of_disjoint (canonical_tail_disjoint_final_slack M u hM hqu)]

theorem bounded_native_screen (M u : ℕ) (hu : u ≤ M) :
    ∀ t ∈ derivedGeneratorFinset u, t.Prime ∧ t ≤ M := by
  intro t ht
  have h := mem_derivedGeneratorFinset_iff_prime.mp ht
  exact ⟨h.2, h.1.trans hu⟩

/-- The two budgets share one disjoint composite excess; actual losses and failures stay exact. -/
theorem canonical_joint_budget_balance (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) =
        (concreteEarlierLosses M q).card +
          (squareHorizonFailureSet M (concretePromotionDonors M q)).card +
            (jointScreenedObstruction M q u).card := by
  dsimp only
  rw [concrete_grouped_cap_eq_loss_add_tail (by linarith : 6 ≤ M) _
      (fun t ht => (mem_derivedGeneratorFinset_iff_prime.mp ht).2),
    canonical_phase_capacity_eq_failures_add_slack M hM _ (bounded_native_screen M u huM),
    canonical_joint_card_eq_tail_add_slack M u hM hqu]
  ac_rfl

/-- The common-screen strict margin is exactly one selected remainder versus actual successes. -/
theorem canonical_joint_margin_iff (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huM : u ≤ M) :
    let q := canonicalSquareHorizonPrime M
    let D := concretePromotionDonors M q
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M ↔
          (jointScreenedObstruction M q u).card <
            (D.filter (fun g => (2 * M - g).Prime)).card := by
  dsimp only
  have hbudget := canonical_joint_budget_balance M u hM hqu huM
  have hsup := concrete_promotion_balance M (canonicalSquareHorizonPrime M)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := concretePromotionDonors M (canonicalSquareHorizonPrime M))
    (fun g => (2 * M - g).Prime)
  change _ + (squareHorizonFailureSet M _).card = _ at hsplit
  constructor <;> intro h <;> linarith

/-- Increasing the common cutoff spends exactly the removed part of this one remainder. -/
theorem canonical_joint_exact_budget_drop (M u v : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huv : u ≤ v) (hvM : v ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset v) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset v) +
        ((jointScreenedObstruction M q u).card - (jointScreenedObstruction M q v).card) =
      concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
        phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) := by
  dsimp only
  rw [canonical_joint_budget_balance M v hM (hqu.trans huv) hvM,
    canonical_joint_budget_balance M u hM hqu (huv.trans hvM)]
  have hcard := Finset.card_le_card (jointScreenedObstruction_antitone M (canonicalSquareHorizonPrime M) huv)
  have hbal := Nat.sub_add_cancel hcard
  linarith

theorem canonical_joint_card_eq_selected_reciprocal_sum (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    (jointScreenedObstruction M (canonicalSquareHorizonPrime M) u).card =
      ∑ ell ∈ concreteUpperTailOwners M u,
        (concreteSelectedTailCofactors M (canonicalSquareHorizonPrime M + 1) ell).card := by
  rw [canonical_joint_eq_semiprime_catalog M u hM hqu,
    jointScreenedSemiprimeCatalog_card]

theorem jointScreenedSemiprimeCatalog_card_split (M q u v : ℕ) (huv : u ≤ v) :
    (jointScreenedSemiprimeCatalog M q v).card +
      ∑ ell ∈ (concreteUpperTailOwners M u).filter (fun ell => ell ≤ v),
        (concreteSelectedTailCofactors M (q + 1) ell).card =
      (jointScreenedSemiprimeCatalog M q u).card := by
  classical
  have hfilter : (concreteUpperTailOwners M u).filter (fun ell => ¬ ell ≤ v) =
      concreteUpperTailOwners M v := by
    ext ell
    constructor
    · intro h
      obtain ⟨howner, hcut⟩ := Finset.mem_filter.mp h
      obtain ⟨hprime, _⟩ := Finset.mem_filter.mp howner
      exact Finset.mem_filter.mpr ⟨hprime, lt_of_not_ge hcut⟩
    · intro h
      obtain ⟨hprime, hcut⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hprime, huv.trans_lt hcut⟩, hcut.not_ge⟩
  rw [jointScreenedSemiprimeCatalog_card, jointScreenedSemiprimeCatalog_card, ← hfilter]
  exact Finset.sum_filter_not_add_sum_filter _ _ _

/-- A bank increase removes exactly the selected cofactor rows of the newly screened upper owners. -/
theorem canonical_joint_budget_drop_eq_reciprocal_rows (M u v : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) (huv : u ≤ v) (hvM : v ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset v) +
      phaseRestrictedFinalCapacity M q (derivedGeneratorFinset v) +
        (∑ ell ∈ (concreteUpperTailOwners M u).filter (fun ell => ell ≤ v),
          (concreteSelectedTailCofactors M (q + 1) ell).card) =
      concreteEarlierGroupedCap M q (derivedGeneratorFinset u) +
        phaseRestrictedFinalCapacity M q (derivedGeneratorFinset u) := by
  dsimp only
  rw [canonical_joint_budget_balance M v hM (hqu.trans huv) hvM,
    canonical_joint_budget_balance M u hM hqu (huv.trans hvM),
    canonical_joint_eq_semiprime_catalog M v hM (hqu.trans huv),
    canonical_joint_eq_semiprime_catalog M u hM hqu]
  have hsplit := jointScreenedSemiprimeCatalog_card_split M (canonicalSquareHorizonPrime M) u v huv
  linarith

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
