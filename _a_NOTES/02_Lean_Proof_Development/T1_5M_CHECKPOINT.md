# Twin-Flicker T1 — 5,000,000 Exact Sweep Checkpoint

**Date:** 2026-10-05
**Milestone:** T1 — joint +2 weighted audit
**Physical ceiling:** 5,000,000
**Primary oracle:** exact Eratosthenes sieve

## Global control
- Odd +2 starts tested: **2,499,998**
- PP realizations: **32,463**
- PC: **316,048**
- CP: **316,048**
- CC: **1,835,439**
- Global PP occupancy: **0.012985210**

## Factorial-anchor structural sweep

| N | N! | Structural +2 channels | Prefix-seeded channels | WaveSets | Structural observations | PP | Pair occupancy | Joint / marginal product | Predicted finite phase lift | Min PP per WaveSet |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 120 | 12 | 8 | 41,666 | 499,988 | 32,453 | 0.06490756 | 0.95052984 | 0.93894564 | 0 |
| 6 | 720 | 72 | 28 | 6,944 | 499,928 | 32,433 | 0.06487534 | 0.95036824 | 0.93894564 | 0 |
| 7 | 5,040 | 360 | 126 | 992 | 356,783 | 32,335 | 0.09062932 | 0.97668364 | 0.96577266 | 2 |
| 8 | 40,320 | 2,880 | 592 | 124 | 354,263 | 31,869 | 0.08995859 | 0.97559963 | 0.96577266 | 2 |
| 9 | 362,880 | 25,920 | 3,523 | 13 | 331,223 | 28,938 | 0.08736712 | 0.97368151 | 0.96577266 | 1545 |

## Exact structural observations

- For every tested anchor, the directly enumerated structural +2 channel count matched the exact support formula.
- N=5 through N=8: every structural channel with substantial depth re-realized as PP in the tested range; the count of channels with zero PP and at least 100 exposures was 0.
- N=7: all 992 tested WaveSets contained at least 2 structural PP realizations, and all 126 Prefix-seeded channels re-realized.
- N=8: all 124 tested WaveSets contained at least 2 structural PP realizations, and all 592 Prefix-seeded channels re-realized.
- N=9 provides the width-dominant view: 25,920 structural +2 channels across 13 WaveSets; every tested WaveSet contained at least 1,545 structural PP realizations.

## q-2 phase signature

The observed joint/marginal lift follows the finite external-prime phase diagnostic closely:
- N=5: observed 0.95052984, finite phase diagnostic 0.93894564, relative separation 1.234%.
- N=6: observed 0.95036824, finite phase diagnostic 0.93894564, relative separation 1.217%.
- N=7: observed 0.97668364, finite phase diagnostic 0.96577266, relative separation 1.130%.
- N=8: observed 0.97559963, finite phase diagnostic 0.96577266, relative separation 1.018%.
- N=9: observed 0.97368151, finite phase diagnostic 0.96577266, relative separation 0.819%.

This is a useful T1 signal because the joint pair behavior is tracking the exact two-forbidden-phase geometry rather than the product of two unrelated marginal occupancies.

## Precomputed-space cross-audit

The supplied script can read the full local `5UP_Precomputed_Space/generation/*.parquet` corpus one file at a time and compare `Is_Prime_Frontier` against the direct sieve for every `X_Cardinal <= 5,000,000`.

Run with `--require-precomputed` to make exact whole-range agreement an acceptance gate.

The local `Modulo_Blocks` corpus is inventoried in T1 and is reserved for the next exact per-prime phase/capacity audit, where the q-2 forbidden-class geometry will be checked directly against the stored modular processions.

## Interpretation for the next milestone

The weighted +2 channel is sufficiently populated across both deep and wide views to proceed to T2: exact external-prime phase validation. The immediate next comparison should reconstruct both forbidden multiplier classes for every external prime q and verify the q-2 local capacity against the precomputed modular blocks.

Cross-N anchor views overlap in physical integers by design; use them as structural replications of the same +2 geometry rather than as independent IID samples.
