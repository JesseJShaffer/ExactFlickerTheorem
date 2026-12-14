module

public import Goldbach.Research.PronicPairBudget.ResidueAverageDecoupling
public import Goldbach.Research.PronicPairBudget.ExtremisPairBudget
public import Goldbach.Research.PronicPairBudget.PronicRungBracket
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachPronicPairBudget

@[expose] public section

open Finset
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions

def carrierDensity (E : ℕ) : ℚ := (extremisCarrierV E).card / ((P_ext E).card:ℚ)
def scaledAverage (E : ℕ) : ℚ :=
  carrierDensity E ^ 2 * residueAverageRat (P_ext E) (extremisLateUnshieldedBank E)
def actualMass (E : ℕ) := pairMassRat (extremisCarrierV E) E (extremisLateUnshieldedBank E)
def pronicHead (E : ℕ) : ℚ := pronicHarmonicUpper (extremisLateUnshieldedBank E) +
  ((extremisDivisorHits E).card:ℚ)/(extremisCarrierV E).card

/-- Signed deviations. Fix the residue first, then restrict both addresses to the carrier. -/
def filterError (E : ℕ) := actualMass E - carrierDensity E ^ 2 *
  pairMassRat (P_ext E) E (extremisLateUnshieldedBank E)
def phaseError (E : ℕ) := pairMassRat (P_ext E) E (extremisLateUnshieldedBank E) -
  residueAverageRat (P_ext E) (extremisLateUnshieldedBank E)

/-- A fixed rational factor must satisfy both inequalities at the same target.
    The default two tests the v3.31 proposal. Uniform large-target control remains open. -/
def DecoupledPairBudgetPass (E : ℕ) (c : ℚ := 2) : Prop :=
  50 ≤ E ∧ E % 2 = 0 ∧ 0 < (extremisCarrierV E).card ∧ pronicHead E < 1 ∧
  actualMass E ≤ c * scaledAverage E ∧ c * scaledAverage E < pronicPairBudgetRat E

variable {E : ℕ}

theorem density_bounds (h : 0 < (extremisCarrierV E).card) :
    0 < carrierDensity E ∧ carrierDensity E ≤ 1 := by
  have hc := card_le_card (extremis_subset_P_ext E)
  have hp : (0:ℚ) < (P_ext E).card := Nat.cast_pos.mpr (h.trans_le hc)
  exact ⟨div_pos (Nat.cast_pos.mpr h) hp,(div_le_one hp).mpr (Nat.cast_le.mpr hc)⟩

/-- Coprime moduli allow the lift. Transferring the mean to a prescribed phase costs
    exactly these two signed errors. The test also works at a zero average. -/
theorem decoupling_iff_signed (E : ℕ) (c : ℚ) :
    actualMass E ≤ c * scaledAverage E ↔
    filterError E + carrierDensity E ^ 2 * phaseError E ≤ (c - 1) * scaledAverage E := by
  unfold filterError phaseError scaledAverage
  constructor <;> intro h <;> linarith only [h]

theorem filter_phase_bounds (he : 50 ≤ E) :
    filterError E ≤ (1 - carrierDensity E ^ 2) *
      (∑ q ∈ extremisLateUnshieldedBank E, (q:ℚ) * residuePairs (P_ext E) q (E%q)) := by
  rw [← P_ext_active_mass he,sub_mul,one_mul]
  exact sub_le_sub (carrier_pairMass_le E _) le_rfl

/-- At fixed s, Q, shield count and outer bracket, the varying term is exactly
    the signed first moment with coefficients 2s - q. -/
theorem budget_first_moment {S : Finset ℕ} (hs : 0 < S.card) (Q : Finset ℕ)
    (E D : ℕ) {h : ℚ} (hh : 0 < h) :
    budgetAt S E Q D h = (S.card:ℚ)^2 * (marginRat S.card D h ^ 2 / h - harmonicSumRat Q) +
      ∑ q ∈ Q, (2 * (S.card:ℚ) - q) * armRightCount S E q := by
  have hp : (0:ℚ) < S.card := Nat.cast_pos.mpr hs
  rw [budgetAt,ite_eq_right hh.ne',pairBaseline,discrepancyRat,diagRat,
    mul_sub ((S.card:ℚ)^2) (marginRat S.card D h ^ 2 / h),mul_div_cancel₀ _ (pow_pos hp 2).ne']
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, firstMomentRat]
  field_simp
  ring

/-- The empty-bank case uses its own division-free branch. -/
theorem pronicPairBudget_iff (hs : 0 < (extremisCarrierV E).card) :
    actualMass E < pronicPairBudgetRat E ↔
    pronicHarmonicUpper (extremisLateUnshieldedBank E) *
      weightedGramEnergyRat (extremisCarrierV E) E (extremisLateUnshieldedBank E) <
      (1 - pronicHarmonicUpper (extremisLateUnshieldedBank E) -
        ((extremisDivisorHits E).card:ℚ)/(extremisCarrierV E).card)^2 :=
  budgetAt_iff_cs hs (fun _ h => (late_prime_bounds h).1.pos) E _ (late_pronic_bounds E).1

theorem goldbach_of_pronic_pairBudget (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 0 < (extremisCarrierV E).card) (hh : pronicHead E < 1)
    (h : actualMass E < pronicPairBudgetRat E) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E :=
  extremis_pronic_curve_cs he hev hs hh ((pronicPairBudget_iff hs).mp h)

theorem decoupling_interval_iff (hp : 0 < scaledAverage E) (c : ℚ) :
    DecoupledPairBudgetPass E c ↔
    50 ≤ E ∧ E % 2 = 0 ∧ 0 < (extremisCarrierV E).card ∧ pronicHead E < 1 ∧
      actualMass E / scaledAverage E ≤ c ∧ c < pronicPairBudgetRat E / scaledAverage E := by
  rw [DecoupledPairBudgetPass,div_le_iff₀ hp,lt_div_iff₀ hp]

/-- The entire residue mean agrees when these three data agree. A single bound
    then has to lie above both actual masses and strictly below both budgets. -/
theorem same_rung_obstruction {F : ℕ} (hc : icbrtNat E = icbrtNat F)
    (hq : extremisLateUnshieldedBank E = extremisLateUnshieldedBank F)
    (hs : (extremisCarrierV E).card = (extremisCarrierV F).card)
    (h : pronicPairBudgetRat F ≤ actualMass E) :
    ¬ ∃ c, DecoupledPairBudgetPass E c ∧ DecoupledPairBudgetPass F c := by
  have heq : scaledAverage E = scaledAverage F := by
    unfold scaledAverage carrierDensity
    rw [hs,fixed_prime_rung hc,hq]
  rintro ⟨c,he,hf⟩
  have hu := hf.2.2.2.2.2
  rw [← heq] at hu
  exact hu.not_ge (h.trans he.2.2.2.2.1)

theorem incompatible_factor_windows {F : ℕ} (hp : 0 < scaledAverage E)
    (hf : 0 < scaledAverage F)
    (h : pronicPairBudgetRat F / scaledAverage F ≤ actualMass E / scaledAverage E) :
    ¬ ∃ c, DecoupledPairBudgetPass E c ∧ DecoupledPairBudgetPass F c := by
  rintro ⟨c,he,hf'⟩
  have hl := ((decoupling_interval_iff hp c).mp he).2.2.2.2.1
  have hu := ((decoupling_interval_iff hf c).mp hf').2.2.2.2.2
  exact hu.not_ge (h.trans hl)

theorem goldbach_of_decoupled_factor {c : ℚ} (h : DecoupledPairBudgetPass E c) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E := by
  obtain ⟨he,hev,hs,hh,hm,hb⟩ := h
  exact goldbach_of_pronic_pairBudget he hev hs hh (hm.trans_lt hb)

theorem goldbach_of_decoupled_pair_budget (h : DecoupledPairBudgetPass E) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E :=
  goldbach_of_decoupled_factor h

theorem decoupled_PA_PA {c : ℚ} (h : DecoupledPairBudgetPass E c) :
    ∃ p q : ℕ, IsPurePk 1 p ∧ IsPurePk 1 q ∧ p < q ∧ p + q = E := by
  obtain ⟨p,q,hp,hq,hl,he⟩ := goldbach_of_decoupled_factor h
  exact ⟨p,q,indexed_singleton hp,indexed_singleton hq,hl,he⟩

end

end ExactFlickerTheorem.Research.GoldbachPronicPairBudget
