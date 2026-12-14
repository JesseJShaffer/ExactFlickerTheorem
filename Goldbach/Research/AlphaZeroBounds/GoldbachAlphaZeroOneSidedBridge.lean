import Goldbach.Research.AlphaZeroBounds.ExtremisDivisorCap
import Goldbach.Research.AlphaZeroBounds.Ext03PadeF28Supremum
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import Goldbach.Research.MirroredMUR.Stage23DonorWindow
import ExactSpecies.RSC_canonicalDefinitions
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover
import Goldbach.limits.PrimeToPrimeComplementRelationships

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.V331
section

open Finset GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions
open Goldbach.Research.MirroredMUR (goldbach_through_223093290)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

variable {E : ℕ} {L_cap P_cap : ℚ}

/-- Price of the Padé model. Comparing actual linearZero to this price is still O1. -/
theorem ext03_linear_model_price (E : ℕ) :
    let Q := extremisLateUnshieldedBank E
    let s : ℚ := (extremisCarrierV E).card
    (∑ q ∈ Q, rF28Pade (ext03AlphaHi E q)) / s ≤
      rF28Pade (1/2) * Q.card / s := by
  intro Q s
  rw [ext03_f28_sup_attained]
  exact div_le_div_of_nonneg_right (ext03_late_linear_bound E) (Nat.cast_nonneg _)

/-- Compare the actual energy to two upper caps on the very same carrier. -/
theorem one_sided_pronic_energy
    (o1 : linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ L_cap)
    (o2 : pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P_cap) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    harmonicSumRat Q * (linearZero S E Q + pairZero S E Q) ≤
      pronicHarmonicUpper Q * (L_cap + P_cap) := by
  intro S Q
  have hn : 0 ≤ linearZero S E Q + pairZero S E Q := by
    unfold linearZero pairZero
    positivity
  have hh : 0 ≤ harmonicSumRat Q := by unfold harmonicSumRat; positivity
  exact mul_le_mul (late_pronic_bounds E).1 (add_le_add o1 o2) hn (hh.trans (late_pronic_bounds E).1)

theorem goldbach_alpha0_of_one_sided_caps (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 2 < (extremisCarrierV E).card)
    (o1 : linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ L_cap)
    (o2 : pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P_cap)
    (hcost : pronicHarmonicUpper (extremisLateUnshieldedBank E) * (L_cap + P_cap) <
      (1 - (2:ℚ)/(extremisCarrierV E).card)^2) :
    ∃ p q : ℕ, IsPurePk 1 p ∧ IsPurePk 1 q ∧ p < q ∧ p+q = E :=
  (v331_goldbach_alpha0_cs_receiver he hev (by linarith)
    ((one_sided_pronic_energy o1 o2).trans_lt (hcost.trans_le
      (extremis_alpha0_denom_lower hs.le)))).2

/-- The original binary hook consumes AlphaZero at every residual midpoint above 30030. -/
theorem binary_two_certificates_from_caps (h : ∀ M : ℕ, 30030 < M → ResidualMidpoint M →
    let E := 2*M
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    2 < S.card ∧ ∃ L P : ℚ, linearZero S E Q ≤ L ∧ pairZero S E Q ≤ P ∧
      pronicHarmonicUpper Q * (L+P) < (1-(2:ℚ)/S.card)^2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_two_certificates
  left
  intro M hm hr
  obtain ⟨hs,L,P,o1,o2,hcost⟩ := h M hm hr
  exact ⟨(extremisDivisorHits_card_le_two _).trans_lt hs,
    (one_sided_pronic_energy o1 o2).trans_lt
      (hcost.trans_le (extremis_alpha0_denom_lower hs.le))⟩

/-- The larger proved prefix supplies pairs. It need not supply an energy inequality. -/
theorem binary_alpha0_after_prefix (h : ∀ M : ℕ, 223093290 < 2*M → ResidualMidpoint M →
    let E := 2*M
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    2 < S.card ∧ ∃ L P : ℚ, linearZero S E Q ≤ L ∧ pairZero S E Q ≤ P ∧
      pronicHarmonicUpper Q * (L+P) < (1-(2:ℚ)/S.card)^2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  intro E he hev
  rcases le_or_gt E 223093290 with hsmall|hlarge
  · exact goldbach_through_223093290 he hsmall hev
  obtain ⟨M,rfl⟩ := Nat.dvd_of_mod_eq_zero hev
  by_cases hp : M.Prime
  · exact ⟨⟨M,M,hp,hp,le_rfl,by ring⟩⟩
  by_cases hq : (2*M-3).Prime
  · have h3 : 3 ≤ 2*M := by linarith
    exact ⟨⟨3,2*M-3,Nat.prime_three,hq,Nat.le_sub_of_add_le (by linarith),Nat.add_sub_of_le h3⟩⟩
  obtain ⟨hs,L,P,o1,o2,hcost⟩ := h M hlarge ⟨by linarith,hp,hq⟩
  have ha : AlphaZero (2*M) :=
    ⟨(extremisDivisorHits_card_le_two _).trans_lt hs,
      (one_sided_pronic_energy o1 o2).trans_lt
        (hcost.trans_le (extremis_alpha0_denom_lower hs.le))⟩
  exact (extremis_single_arm_goldbach_and_wave_activation_receiver
    (by linarith) hev (alpha0_margin ha)).2.1

end
end ExactFlickerTheorem.Research.V331
