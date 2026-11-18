# Twin-Flicker T2 — Exact +2 Phase Capacity Reference Checkpoint

**Date:** 2026-10-05
**Physical ceiling:** 5,000,000
**Reference run:** direct exact phase sweep plus returned T1 per-channel cross-check

## Acceptance-gate status

- Phase collision failures: **0** across all anchors and external-prime stages.
- Phase/direct-divisibility mismatches: **0**.
- Exact raw/proper CRT recurrence failures: **0**.
- Proper square-root-horizon survivor mismatches against direct PP primality: **0**.
- T1 per-channel count mismatches: **0**.

## Raw modular versus proper-prime completion

| N | N! | Physical cells | External q stages | Raw survivors | Endpoint rescue | Proper survivors | Direct PP |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 120 | 499,988 | 328 | 32,396 | 57 | 32,453 | 32,453 |
| 6 | 720 | 499,928 | 328 | 32,396 | 37 | 32,433 | 32,433 |
| 7 | 5,040 | 356,783 | 327 | 32,335 | 0 | 32,335 | 32,335 |
| 8 | 40,320 | 354,263 | 327 | 31,869 | 0 | 31,869 | 31,869 |
| 9 | 362,880 | 331,223 | 327 | 28,938 | 0 | 28,938 | 28,938 |

At N=5 and N=6 the raw q-phase sieve encounters finite cells whose endpoint is the
external prime q itself. Those cells are zero modulo q but remain prime and are therefore
retained by the proper-prime track. The total final rescue is 57 cells at N=5 and 37 at
N=6. From N=7 onward, N! exceeds the active sqrt(5,000,000) prime horizon, so the
endpoint-equality correction is identically absent in the tested physical domain.

## Exact signed discrepancy

The stage ledger carries the complete-period baseline

`Q = product(q)` and `A = product(q-2)`,

together with

`Delta = Q*S - L*A`

and verifies at every stage

`Delta_new = (q-2)*Delta_old + Q_old*(2*S_before - q*removed)`.

The identity is checked independently for RAW_MODULAR and PROPER_PRIME.

## Saved modular-space audit

The local run should now add the independent `Sorted_5UP_Library/Modulo_Blocks`
coordinate audit. The reader expects the established columns:

`X_Cardinal,W_RadialRing,V_AngularPhase`.

For each selected q it reconstructs lower- and upper-strike multiplier phases, queries
the corresponding physical X coordinates in `mod_q_procession.csv`, and checks
`W=floor(X/q)` and `V=X mod q`, including V=0 at the predicted strike.

## Follow-up target

Once the local block cross-audit passes, the next research object is the exact
finite-window discrepancy trajectory: where the signed local gains are negative or
positive, how those excursions scale with anchor/depth, and whether an explicit
PrefixMask/5iBER bound can dominate the worst lower excursion.
