module

public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
public import Goldbach.Research.PairedContinuation.CofactorHorizonAndAsymmetricPrefixSurfaceReceiptsBridge

/-!
# Pillar 35 (`Run 46 + Saito v31` / `v3.18.0`) Pure-Discrete Master Bundle (`43-M3`)

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous/RH imports, zero forbidden tokens) consolidation of:
- Hardened Canonical Stage-6 `#166` Section 5 (`LS-G06` reentry closure `StrictlyDisjointTurnoverCertificate`,
  `NativeBoundTurnoverCertificate`, typed transition conservation, and `x = 721` reentry negative control);
- New Canonical Stage-6 `#169` (`MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge`: complete
  6-branch mirrored valuation Gram reconstruction, explicit rank-`≤ v + 2` row-span witness, `LS-G16`/`LS-T05`
  joint block PSD & negative controls, cofactor square-horizon first-owner contraction iff producer, 2D
  asymmetric prefix surface & mixed-difference rectangle credit, and generalized head-only anchor `A*(H, B)`
  + constructive `minKorialLength` with `H = 2, B = 3` separation);
- `43-M1a` (`CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge`: all-depth rational-slope MUR
  transport, constructive `OrderedTree` postorder cut-and-reinsert bijection, all-degree `D` cancellation-centered
  Geode, Saito `v31` Blueprints 1–2, `signedStrideKFlexp ↔ kFlexp` non-truncation bridge, Lemniscate Spine
  `LS-T01..T03` Burnside / `17/8` wall / open shell strip, and `NARROW_G8_ONLY` receipts);
- `43-M1b` (`CofactorHorizonAndAsymmetricPrefixSurfaceReceiptsBridge`: `LS-T04` signed changing-target MUR
  turnover, native `#168` owner-fiber binding for `#169` 2D prefix surface, and `10^9` bilateral receipts).
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar35Run46SaitoV31V318MasterBundle

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CofactorHorizonAndAsymmetricPrefixSurfaceReceiptsBridge

set_option autoImplicit false
@[expose] public section

/-- **Pillar 35 (`Run 46 + Saito v31` / `v3.18.0`) Pure-Discrete Master Bundle (`43-M3`):**
    unifies hardened `#166` Section 5, new canonical Stage-6 `#169`, `43-M1a`, and `43-M1b`
    with zero continuous imports (`LAW-4`). -/
def Pillar35MasterBundle : Prop :=
  (∀ curr next : Finset ℕ,
    Disjoint (curr \ next) (next \ curr) ∧
    curr.card + (next \ curr).card = next.card + (curr \ next).card) ∧
  (let s : Finset ℕ := {721}; let d : Finset ℕ := ∅
    (s ⊆ s) ∧ (s \ s = ∅) ∧ ¬ Disjoint s (s ∪ d)) ∧
  (∀ {q u U : ℕ}, q.Prime → q ≤ u → q * u ≤ U →
    ((∃ p : ℕ, p.Prime ∧ p < q ∧ p ∣ q * u) ↔
     (∃ p : ℕ, p.Prime ∧ p ≤ min (q - 1) (Nat.sqrt (U / q)) ∧ p ∣ u))) ∧
  (∀ (H B L : ℕ), (∀ a : ℕ, 1 ≤ a → headOnlyMinAnchor H B ∣ korialProd a L) ↔ minKorialLength H B ≤ L) ∧
  (headOnlyMinAnchor 2 3 = 4 ∧ minimalLockAnchor 2 3 = 12 ∧ minKorialLength 2 3 = 4 ∧ ¬ (12 ∣ 4)) ∧
  (mirroredGram {2, 4} 6 2 1 1 * mirroredGram {2, 4} 6 2 2 2 -
    mirroredGram {2, 4} 6 2 1 2 * mirroredGram {2, 4} 6 2 2 1 = -1 ∧
    mirroredGram {2} 6 2 1 2 ≠ mirroredGram {2} 6 2 2 1) ∧
  GeodeLemniscateAndMurStripsBundle ∧
  CofactorHorizonAndPrefixSurfaceReceiptsBundle

/-- Unconditional pure-discrete proof of `Pillar35MasterBundle`. -/
theorem pillar35_run46_saito_v31_v318_master_bundle : Pillar35MasterBundle := by
  obtain ⟨hsub, _, _, _, hsdiff, _, hndisj⟩ := ls_g06_reentry_negative_control_721
  obtain ⟨⟨_, _, _, _, hdet⟩, ⟨_, _, _, hnsym⟩⟩ := ls_g16_mirroredGram_indefinite_and_nonsymmetric_controls
  exact ⟨fun c n => ⟨(derivedTurnover_laws c n).1, (derivedTurnover_laws c n).2.2.2.1⟩,
    ⟨hsub, hsdiff, hndisj⟩,
    fun hq hqu huU => cofactor_square_horizon_first_owner_iff hq hqu huU,
    minKorialLength_spec,
    headOnlyMinAnchor_two_three_separation,
    ⟨hdet, hnsym⟩,
    geodeLemniscateAndMurStripsBundle_holds,
    cofactorHorizonAndPrefixSurfaceReceiptsBundle_holds⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar35Run46SaitoV31V318MasterBundle
