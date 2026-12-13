module

public import Goldbach.Research.PronicPairBudget.GoldbachPronicPairBudgetCapstone
public import Goldbach.Research.PronicPairBudget.ExtremisPairBudget
public import Goldbach.Research.PronicPairBudget.PronicRungBracket
public import Goldbach.Research.PronicPairBudget.ResidueAverageDecoupling
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachCovariant163

@[expose] public section

open Finset GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions

def armFirstMoment (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, (2 * (S.card:ℚ) - q) * armRightCount S E q

def covariantExcessRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  pairMassRat S E Q - armFirstMoment S E Q

def covariantCeilingRat (s D : ℕ) (Q : Finset ℕ) (h : ℚ) : ℚ :=
  (s:ℚ)^2 * (marginRat s D h ^ 2 / h - harmonicSumRat Q)

def pronicCeiling (E : ℕ) : ℚ :=
  let Q := extremisLateUnshieldedBank E
  covariantCeilingRat (extremisCarrierV E).card (extremisDivisorHits E).card Q (pronicHarmonicUpper Q)

def pronicExcess (E : ℕ) : ℚ :=
  covariantExcessRat (extremisCarrierV E) E (extremisLateUnshieldedBank E)

variable {S Q : Finset ℕ} {E F D : ℕ} {h : ℚ}

/-- Removing the first moment leaves the exact #169 centered energy, with one
    phase-independent translation. In particular no density prediction enters here. -/
theorem covariant_gram_identity (hs : 0 < S.card) (hq : ∀ q ∈ Q, 0 < q) (E : ℕ) :
    covariantExcessRat S E Q + (S.card:ℚ)^2 * harmonicSumRat Q =
      (S.card:ℚ)^2 * weightedGramEnergyRat S E Q := by
  have hs' : (0:ℚ) < S.card := Nat.cast_pos.mpr hs
  rw [covariantExcessRat,pairMassRat,armFirstMoment,harmonicSumRat,weightedGramEnergyRat,
    mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq' => ?_
  have hp : (0:ℚ) < q := Nat.cast_pos.mpr (hq q hq')
  rw [orderedMass_cast,armRightDiscrepancy]
  field_simp
  ring

/-- Equal slack, including arbitrarily small positive outer brackets. -/
theorem covariant_slack (hh : 0 < h) (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) (D : ℕ) :
    covariantCeilingRat S.card D Q h - covariantExcessRat S E Q =
      budgetAt S E Q D h - pairMassRat S E Q := by
  rcases S.eq_empty_or_nonempty with he|hn
  · subst S
    simp [covariantCeilingRat,covariantExcessRat,armFirstMoment,armRightCount,armRightHits,
      budgetAt,hh.ne',pairBaseline]
  rw [budget_first_moment (card_pos.mpr hn) Q E D hh,covariantCeilingRat,covariantExcessRat,
    armFirstMoment]
  ring

theorem covariant_iff_budget (hh : 0 < h) :
    covariantExcessRat S E Q < covariantCeilingRat S.card D Q h ↔
    pairMassRat S E Q < budgetAt S E Q D h := by
  rw [← sub_pos,covariant_slack hh,sub_pos]

/-- Division-free zero-bracket branch follows the sealed budget definition. -/
theorem covariant_budget_all_brackets (hh : 0 ≤ h) :
    pairMassRat S E Q < budgetAt S E Q D h ↔
    if h = 0 then pairMassRat S E Q < marginRat S.card D h ^ 2
    else covariantExcessRat S E Q < covariantCeilingRat S.card D Q h := by
  split
  · rename_i hz
    rw [budgetAt,ite_eq_left hz]
  · rename_i hn
    exact (covariant_iff_budget (lt_of_le_of_ne hh (Ne.symm hn))).symm

theorem pronic_positive_of_late (hn : (extremisLateUnshieldedBank E).Nonempty) :
    0 < pronicHarmonicUpper (extremisLateUnshieldedBank E) :=
  lt_of_lt_of_le (sum_pos (fun _ h =>
    one_div_pos.mpr (Nat.cast_pos.mpr (late_prime_bounds h).1.pos)) hn) (late_pronic_bounds E).1

theorem pronic_covariant_slack (hn : (extremisLateUnshieldedBank E).Nonempty) :
    pronicCeiling E - pronicExcess E = pronicPairBudgetRat E - actualMass E :=
  covariant_slack (pronic_positive_of_late hn) _ _ _ _

/-- GB-SEAM-KAPPA still requires the strict signed inequality for each target.
    The positive CS margin is a separate hypothesis because the energy uses its square. -/
theorem covariant_centered_pair_excess_receiver (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 0 < (extremisCarrierV E).card) (hh : pronicHead E < 1)
    (hpass : pronicExcess E < pronicCeiling E) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E ∧ IsPurePk 1 p ∧ IsPurePk 1 q := by
  rcases (extremisLateUnshieldedBank E).eq_empty_or_nonempty with hz|hn
  · simp [pronicExcess,pronicCeiling,hz,pronicHarmonicUpper,covariantCeilingRat,
      harmonicSumRat,covariantExcessRat,pairMassRat,armFirstMoment] at hpass
  have hgap := sub_pos.mpr hpass
  rw [pronic_covariant_slack hn] at hgap
  obtain ⟨p,q,hp,hq,hl,heq⟩ := goldbach_of_pronic_pairBudget he hev hs hh (sub_pos.mp hgap)
  exact ⟨p,q,hp,hq,hl,heq,indexed_singleton hp,indexed_singleton hq⟩

/-- The equal cube-root rung is needed for the old residue mean only. -/
theorem same_rung_ceiling_invariance
    (hq : extremisLateUnshieldedBank E = extremisLateUnshieldedBank F)
    (hs : (extremisCarrierV E).card = (extremisCarrierV F).card)
    (hd : (extremisDivisorHits E).card = (extremisDivisorHits F).card) :
    pronicCeiling E = pronicCeiling F := by
  simp only [pronicCeiling,hq,hs,hd]

/-- A single common ceiling tests both targets exactly even when the multiplicative
    interval for the old target-blind factor is empty. -/
theorem obstructed_rung_exact_test (hc : icbrtNat E = icbrtNat F)
    (hq : extremisLateUnshieldedBank E = extremisLateUnshieldedBank F)
    (hs : (extremisCarrierV E).card = (extremisCarrierV F).card)
    (hd : (extremisDivisorHits E).card = (extremisDivisorHits F).card)
    (hn : (extremisLateUnshieldedBank E).Nonempty)
    (hcross : pronicPairBudgetRat F ≤ actualMass E) :
    (¬ ∃ c, DecoupledPairBudgetPass E c ∧ DecoupledPairBudgetPass F c) ∧
    (max (pronicExcess E) (pronicExcess F) < pronicCeiling E ↔
      actualMass E < pronicPairBudgetRat E ∧ actualMass F < pronicPairBudgetRat F) := by
  refine ⟨same_rung_obstruction hc hq hs hcross,?_⟩
  have hn' : (extremisLateUnshieldedBank F).Nonempty := hq ▸ hn
  rw [max_lt_iff,← sub_pos,pronic_covariant_slack hn,sub_pos,
    same_rung_ceiling_invariance hq hs hd,← sub_pos (a := pronicCeiling F),
    pronic_covariant_slack hn',sub_pos]

end

end ExactFlickerTheorem.Research.GoldbachCovariant163
