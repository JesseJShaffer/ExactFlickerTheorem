module

public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
public import Goldbach.Research.PairedContinuation.KFlexRankAdaptiveBilateralAndSameArmLPFBridge

/-!
# Pillar 34 (`Run 45 + Saito v30` / `v3.17.0`) Pure-Discrete Master Bundle (`42-M3`)

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous/RH imports, zero forbidden tokens) consolidation of:
- Canonical Stage-6 `#168` (`PromotedConditionalResidualAndAllDegreeBonferroniBridge`: universal
  all-degree factorial-scaled Bonferroni `bonfPoly`, degree continuation & exact `kFlex` selector,
  `gb4Scaled`, promoted conditional residual & prefix-difference overlap credit receiver, explicit
  bank-relative vs. physical `PA–PA` completeness separation + `x = 35` counterexample, promoted
  prefix inheritance, 3-branch mirrored joint pulse, and K-orial vs. power-primorial disambiguation);
- `42-M1a` (`NonSingletonMacroStripAndPrefixSufficiencyBridge`: physically complete
  `MacroStripCertificate`, Saito Blueprint 1, `kFlexp` lock, curvature wall `15,811`, `45-PREFIX`
  horizon ladder `m(1..15)`, and `W1`/`W_SET` receipts & guardrails);
- `42-M1b` (`KFlexRankAdaptiveBilateralAndSameArmLPFBridge`: physical product-horizon arm rank
  ceiling & per-source cofactor-adaptive rank contraction, global `(3,4)` & `(4,5)` ceilings,
  cubic 3-factor collapse & semiprime single-hit, same-arm LPF lift, and `W3`/Saito `v30` receipts).
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar34Run45SaitoV30V317MasterBundle

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexRankAdaptiveBilateralAndSameArmLPFBridge

set_option autoImplicit false
@[expose] public section

/-- **Pillar 34 (`Run 45 + Saito v30` / `v3.17.0`) Pure-Discrete Master Bundle (`42-M3`):**
    unifies canonical Stage-6 `#168`, `42-M1a` (`NonSingletonMacroStripAndPrefixBundle`), and
    `42-M1b` (`KFlexBilateralAndSameArmLPFBundle`) with zero continuous imports (`LAW-4`). -/
def Pillar34MasterBundle : Prop :=
  (∀ d r : ℕ, (Nat.factorial d : ℤ) * bonfPoly d r = ∏ j ∈ Finset.Icc 1 d, ((j : ℤ) - (r : ℤ))) ∧
  (∀ d r : ℕ, r ≤ d → bonfPoly d r = if r = 0 then 1 else 0) ∧
  (∀ m k a b : ℕ, 0 ≤ bonfPoly (2 * m) a * bonfPoly (2 * k) b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ bonfPoly (2 * m) a * bonfPoly (2 * k) b) ∧
  (∀ (S_c L_cd U_cd : Finset ℕ), L_cd ⊆ S_c → U_cd ⊆ S_c →
    ((L_cd ∩ U_cd).card : ℤ) =
      ((L_cd.card + U_cd.card : ℕ) : ℤ) - (S_c.card : ℤ) + ((S_c \ (L_cd ∪ U_cd)).card : ℤ)) ∧
  (∀ (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ),
    (∀ p ∈ P_late, 2 ≤ p) → PhysicalCompleteBank S E P_late →
    bankRelativeSurv S E P_late = physicalPAPASet S E) ∧
  (7 ∣ 35 ∧ ¬ (7 * 7 ≤ 35) ∧ ¬ Nat.Prime 35 ∧ Nat.minFac 35 = 5 ∧ Nat.minFac 35 ∉ ({7} : Finset ℕ)) ∧
  NonSingletonMacroStripAndPrefixBundle ∧
  KFlexBilateralAndSameArmLPFBundle

/-- Unconditional pure-discrete proof of `Pillar34MasterBundle`. -/
theorem pillar34_run45_saito_v30_v317_master_bundle : Pillar34MasterBundle :=
  ⟨factorial_mul_bonfPoly_eq_prod,
   fun _ _ h => bonfPoly_eq_zero_ind_of_le h,
   bonfPoly_even_bilateral_nonneg,
   fun S_c L_cd U_cd hL hU => promoted_prefix_block_overlap_conservation S_c L_cd U_cd hL hU,
   bankRelativeSurv_eq_physical_PA_PA_of_complete,
   bank_incompleteness_counterexample_35,
   nonSingletonMacroStripAndPrefixBundle_holds,
   kFlexBilateralAndSameArmLPFBundle_holds⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar34Run45SaitoV30V317MasterBundle
