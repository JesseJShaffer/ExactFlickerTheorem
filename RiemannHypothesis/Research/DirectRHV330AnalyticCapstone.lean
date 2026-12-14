module

public import RiemannHypothesis.Research.FLogCurves.AnalyticCurveBridge
public import RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone

/-!
# Direct RH `v3.30.0` Stage-10 Analytic Rollover Capstone

Isolated Stage-10 `ℝ`/`ℂ` capstone aggregating the two promoted analytic `v3.30.0` bridges
strictly inside `RiemannHypothesis.Research.*` (zero leakage into discrete `Goldbach` /
`TwinPrimes` / `LegendreClosure` spines under `LAW-4`):
- `RiemannHypothesis.Research.FLogCurves.AnalyticCurveBridge` (`five_curve_bridge`, `curve_abel_sign`),
- `RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone`
  (`directRH_blockGrouped_abel2_capstone`, `W_sq = 36, 900` zero-DC tiles & `#148` packet bounds).
Direct Original RH (`RH-SEAM-Z2Z1`) remains honestly open. -/

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHV330AnalyticCapstone

open Complex
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
open ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge

set_option autoImplicit false
@[expose] public section

/-- **`v3.30.0` Stage-10 Analytic Rollover Bridge:** combines `curve_abel_sign` strict
    concavity on rational progressions with `directRH_blockGrouped_abel2_capstone` exact
    two-level `#148` packet conservation and conditional `#085` Euler-ball nonvanishing. -/
def DirectRHV330AnalyticBridge : Prop :=
  (∀ (R : Ruler) (s d : ℚ), 1 ≤ s → 0 < d → ∀ j : ℕ,
    let K := fun i : ℕ => curve R (s + (i : ℚ) * d)
    K j - 2 * K (j + 1) + K (j + 2) < 0) ∧
  (∀ (I : Finset ℕ) (c w : ℕ → ℂ) (s Z target : ℂ) (B Q : ℕ)
      (cut : Fin (B + 1) → ℕ), KnotPartition cut Q →
    let p := phase148 s
    let G := abelDefectBlock I c w
    let L := outerMacroNorm p G Q cut + innerTileNorm p G cut
    abelTerm I c p w Q = headP p Q * G 2 +
      (∑ b : Fin B, packet p G Q (cut b.castSucc) (cut b.succ)) ∧
    ‖abelTerm I c p w Q‖ ≤ L ∧
    (L + ‖totalSaddle I c p w Q Z target‖ < 1 → ‖Z * target - 1‖ < 1))

/-- Unconditional Stage-10 proof of `DirectRHV330AnalyticBridge`. -/
theorem directRH_v3_30_0_analytic_capstone : DirectRHV330AnalyticBridge :=
  ⟨fun R _ _ hs hd j => curve_abel_sign R hs hd j,
   fun I c w s Z target _ _ _ hc =>
     let h := directRH_blockGrouped_abel2_capstone I c w s Z target hc
     ⟨h.1, h.2.1, fun hb => (h.2.2 hb).1⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHV330AnalyticCapstone
