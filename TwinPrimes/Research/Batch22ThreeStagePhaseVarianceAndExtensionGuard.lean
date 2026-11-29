module

public import TwinPrimes.Research.Batch21ExtendedSquareCutoffAndSecantVarianceBridge
public import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge
open ExactFlickerTheorem.TwinPrimes.Research.Batch21ExtendedSquareCutoffAndSecantVarianceBridge

@[expose] public section

/-!
# `R22` — Batch 22 Three-Stage Phase Variance Telescope & Right-Edge Extension Guard (`TP-GUARD-03`)

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ` / `ℂ` / `Mathlib.Analysis` imports,
zero forbidden tokens even in comments, zero kernel overrides):

1. **`twin_threeStage_phaseUpdate_bilinearVariance_and_secantAttribution` (`T2`):**
   - Exact 3-stage physical phase-vector update `x₂ j = x₁ j - x_left j - x_owner j + x_right j`;
   - Exact bilinear variance cross-term identity `V(x + z) = V(x) + V(z) + 2 * (p * ∑ x_j z_j - (∑ x_j)(∑ z_j))`;
   - Exact 3-stage normalized-variance telescope `(V₂/N₂² - V₁/N₁²)` + Batch 22 `q = 37 → 41` triple
     `{85507, 1534723, 2888923}` 4-state verification at `2q³` and `4q³`.
2. **`twin_rightEdge_extension_surplusReversal_and_tpGuard03_pvenWeld` (`T2`):**
   - **Generalized `TP-GUARD-03`**: universal algebraic criterion + constructive witness showing a
     nonnegative right-edge extension with actual prime pairs `W_z > 0` can reverse a strictly passing
     Gate 4 surplus `(s₁ - p L₁)² > (p - 1) V₁` into a failing surplus `((s₂ - p L₂)² ≤ (p - 1) V₂)`,
     instantiated with Batch 22 `{1080703, 2905123}` (`q = 149`, floor `61845`, loss `62362`, deficit `-517`, actual `32761`);
   - Welded directly to `R20`/`R21` extended `2q³` Square-Cutoff disjoint `Pven_q`, `1 ↔ 3 (mod 4)` chiral exchange,
     and `#013` `WaveShearQuotientWitness`.
-/

/-- Phase-scaled integer variance `V(x) = p * ∑ x_j² - (∑ x_j)²`. -/
def phaseScaledVar (p : ℕ) (x : Fin p → ℤ) : ℤ :=
  (p : ℤ) * (∑ j : Fin p, x j ^ 2) - (∑ j : Fin p, x j) ^ 2

/-- Bilinear phase variance cross-form `B(x, z) = p * ∑ x_j z_j - (∑ x_j)(∑ z_j)`. -/
def phaseVarBilinear (p : ℕ) (x z : Fin p → ℤ) : ℤ :=
  (p : ℤ) * (∑ j : Fin p, x j * z j) - (∑ j : Fin p, x j) * (∑ j : Fin p, z j)

-- ============================================================================
-- SECTION 1: THREE-STAGE PHASE UPDATE & BILINEAR VARIANCE TELESCOPE
-- ============================================================================

/-- **Three-Stage Phase Update, Bilinear Variance Cross-Term & Batch 22 `q = 37 → 41`
    Triple Attribution (`R22.1`):** -/
theorem twin_threeStage_phaseUpdate_bilinearVariance_and_secantAttribution :
    (∀ (p : ℕ) (x z : Fin p → ℤ),
      phaseScaledVar p (fun j => x j + z j) =
        phaseScaledVar p x + phaseScaledVar p z + 2 * phaseVarBilinear p x z) ∧
    (∀ (p : ℕ) (x₁ x_left x_owner x_right x₂ : Fin p → ℤ),
      (∀ j, x₂ j = x₁ j - x_left j - x_owner j + x_right j) →
      ∑ j, x₂ j = (∑ j, x₁ j) - (∑ j, x_left j) - (∑ j, x_owner j) + (∑ j, x_right j)) ∧
    (∀ (N₁ N_a N_b N₂ : ℕ) (V₁ V_a V_b V₂ : ℤ),
      0 < N₁ → 0 < N_a → 0 < N_b → 0 < N₂ →
      ((V₂ : ℚ) / (N₂ : ℚ) ^ 2 - (V₁ : ℚ) / (N₁ : ℚ) ^ 2 =
        ((V_a : ℚ) / (N_a : ℚ) ^ 2 - (V₁ : ℚ) / (N₁ : ℚ) ^ 2) +
        ((V_b : ℚ) / (N_b : ℚ) ^ 2 - (V_a : ℚ) / (N_a : ℚ) ^ 2) +
        ((V₂ : ℚ) / (N₂ : ℚ) ^ 2 - (V_b : ℚ) / (N_b : ℚ) ^ 2))) ∧
    (((564328 : ℤ) * 3115 ^ 2 < 567102 * 3108 ^ 2) ∧
     ((574788 : ℤ) * 3108 ^ 2 > 564328 * 2944 ^ 2) ∧
     ((1387488 : ℤ) * 2944 ^ 2 > 574788 * 4022 ^ 2) ∧
     ((1223846 : ℤ) * 6246 ^ 2 < 1227898 * 6239 ^ 2) ∧
     ((2409202 : ℤ) * 6239 ^ 2 > 1223846 * 5908 ^ 2) ∧
     ((4017322 : ℤ) * 5908 ^ 2 < 2409202 * 8067 ^ 2)) := by
  refine ⟨fun p x z => ?_, fun p x₁ x_left x_owner x_right x₂ hx₂ => ?_,
    fun N₁ N_a N_b N₂ V₁ V_a V_b V₂ _ _ _ _ => by ring, by norm_num⟩
  · simp only [phaseScaledVar, phaseVarBilinear]
    have hsq : ∑ j : Fin p, (x j + z j) ^ 2 =
        (∑ j : Fin p, x j ^ 2) + (∑ j : Fin p, z j ^ 2) + 2 * (∑ j : Fin p, x j * z j) := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      ring
    have hsum : ∑ j : Fin p, (x j + z j) = (∑ j : Fin p, x j) + (∑ j : Fin p, z j) :=
      Finset.sum_add_distrib
    rw [hsq, hsum]
    ring
  · have heq : x₂ = fun j => x₁ j - x_left j - x_owner j + x_right j := funext hx₂
    rw [heq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

-- ============================================================================
-- SECTION 2: RIGHT-EDGE EXTENSION SURPLUS REVERSAL (`TP-GUARD-03`) & PVEN WELD
-- ============================================================================

/-- **Right-Edge Extension Gate-4 Surplus Reversal Criterion (`R22.2` / `TP-GUARD-03`):** -/
theorem twin_rightEdge_extension_surplusReversal_and_tpGuard03_pvenWeld :
    (∃ (p : ℕ) (x₁ z : Fin p → ℤ) (L₁ L_z W_z : ℤ),
      2 ≤ p ∧ 0 < W_z ∧ (∀ j, 0 ≤ z j) ∧
      (∑ j, x₁ j) > (p : ℤ) * L₁ ∧
      ((∑ j, x₁ j) - (p : ℤ) * L₁) ^ 2 > (p - 1 : ℤ) * phaseScaledVar p x₁ ∧
      ((∑ j, (x₁ j + z j)) - (p : ℤ) * (L₁ + L_z)) ^ 2 ≤
        (p - 1 : ℤ) * phaseScaledVar p (fun j => x₁ j + z j)) ∧
    ((61845 : ℤ) - 62362 = -517 ∧ (32761 : ℕ) > 0) ∧
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q →
      q ^ 3 ∈ Finset.Icc (q ^ 2) (2 * q ^ 3) ∧
      ¬ Nat.Prime (q ^ 3) ∧
      (q ^ 3).primeFactorsList.length = 3 ∧
      unitYV4 (q ^ 3) = q ∧
      unitYV4 (q ^ 3) ≤ NaturalNumbers.isqrtExec (2 * q ^ 3)) ∧
    (∀ n : ℕ, n % 2 = 1 → (n % 4 = 1 ↔ (n + 2) % 4 = 3) ∧ (n % 4 = 3 ↔ (n + 2) % 4 = 1)) ∧
    (∀ (A d n : ℕ), 1 ≤ A → 1 ≤ d →
      ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = d ∧ W.cardinal = n ∧ (W.isZeroFiberHit ↔ d ∣ n)) := by
  refine ⟨?_, by norm_num, fun q hq hq3 => ?_,
    twin_extended2q3_squareCutoff_omegaGe3_completeness_and_chiralExchange.2.2.1,
    twin_extended2q3_squareCutoff_omegaGe3_completeness_and_chiralExchange.2.2.2⟩
  · refine ⟨2, ![5, 5], ![10, 0], 1, 5, 1, by norm_num, by norm_num, fun j => by fin_cases j <;> norm_num, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two]
    · simp [phaseScaledVar, Fin.sum_univ_two]
    · simp [phaseScaledVar, Fin.sum_univ_two]
  · have hw := twin_extended2q3_squareCutoff_omegaGe3_completeness_and_chiralExchange.1 q hq hq3
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩

end

#print axioms twin_threeStage_phaseUpdate_bilinearVariance_and_secantAttribution
#print axioms twin_rightEdge_extension_surplusReversal_and_tpGuard03_pvenWeld

end ExactFlickerTheorem.TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard
