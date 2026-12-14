# Astra Deferred Goldbach Patch Notes (`v1.13.1`, `LOCK-GOLDBACH-ASTRA`)

**Date:** `2026-11-21`  
**Concurrency Lock:** Zero files under `Goldbach/**` were modified during `v1.13.1` spine repairs and Stage 9/10/11 welds.
uu
## 1. Upstream Signature Guarantee (Zero Breakage)
All four upstream patches (`#130`, `#131`, `#137`, `#140`) preserve every existing public structure, definition type, and theorem signature verbatim:
- `#130` (`Topologies.SignedModularSignatures`): `signedQRSignatureOf` is now symmetrically totalized to `{0, 0}` at `F = 0` (`signedQRSignatureOf_bangZero_modulus`). All `0 < F` theorems keep identical signatures.
- `#131` (`PrimePulseGenerator.SquareOnsetWaveSumBridge`): Appended `nextPrime_sq_onset_certified_gap_zeros`.
- `#137` (`ExactSpecies.SignedPvenDefinitions`): Guarded `d < 2` at `!0`; appended 7-way `SignedPvenExactClass`, `classifySignedPvenExactExec`, `classifySignedPvenExactExec_eq_owned_iff`, and `classifySignedPvenExactExec_seed_mem_unifiedPrimeCarrier`.
- `#140` (`Operations.OMC.NegativePseudoPrimeParityBridge`): Appended `omc_upper_pseudosquare_absorbed_by_threevens_of_mod6_eq_four`, `omc_struck_lane_absorbed_by_fivevens`, and `mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four`.

## 2. Optional Future Goldbach Consumer Upgrades (For Astra When Ready)
1. **3-Tier (`8/8`, `7/8`, `6/8`) Mod-30 Wheel Immunity in `Goldbach/Research/`:**
   - When `E % 6 = 4` (`E % 30 ∈ {4, 10, 16, 22, 28}`), import `#140`'s `mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four` to upgrade the `>= 6/8` square-immune floor to exact **`8/8`** wheel square extinction!
   - When `E % 5 ∈ {1, 4}`, import `#140`'s `omc_struck_lane_absorbed_by_fivevens` for the **`7/8`** tier.
2. **Duplicate Stem Cleanup Inside `Goldbach/Research/` (Owned Exclusively by Astra):**
   - Two `PrimorialBisection.lean` stems exist solely inside `Goldbach/Research/`:
     - `Goldbach/Research/ProofPathChecks/PrimorialBisection.lean`
     - `Goldbach/Research/PairedContinuation/PrimorialBisection.lean`
   - Neither was touched per `LOCK-GOLDBACH-ASTRA`; Astra may deduplicate or rename when convenient.
