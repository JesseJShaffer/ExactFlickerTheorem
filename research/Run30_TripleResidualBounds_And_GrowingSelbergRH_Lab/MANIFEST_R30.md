# Run 30 reproduction manifest

December 4, 2026. The lab evaluates two Legendre cutoff stages, three growing Selberg levels, and coefficient-only spectral certificates for ξ and the two quadratic-field families. The universal bounds are mathematical derivations recorded in the findings. The numerical gates apply to their named carriers and degree ranges.

| File | Purpose |
|---|---|
| [Producer](probe_r30_triple_residual_bounds_growing_selberg_rh.py) | Rebuilds the square-shell forecasts, seals them, then reads archived evidence and performs independent checks |
| [JSON receipt](receipt_r30_triple_residual_bounds_growing_selberg_rh.json) | Contains recoverable rational numerators, outward intervals, per-shell rows, control cases and separately named scientific gates |
| [Findings](findings_r30_triple_residual_bounds_growing_selberg_rh.md) | Gives the proofs, measured comparisons and next proof targets |
| [Manifest](MANIFEST_R30.md) | Records scope, reproduction commands, input fingerprints and verification |

## Reproduction

From the ExactFlickerTheorem root, run the producer in two fresh sequential interpreters. Each invocation generates both the JSON and Markdown. The producer checks its Python bytecode and BLAS settings. The audit command is the designated read-only invocation from the lab brief.

```sh
lab=research/Run30_TripleResidualBounds_And_GrowingSelbergRH_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
OPENBLAS_NUM_THREADS=1 "$py" -B "$lab/probe_r30_triple_residual_bounds_growing_selberg_rh.py"
OPENBLAS_NUM_THREADS=1 "$py" -B "$lab/probe_r30_triple_residual_bounds_growing_selberg_rh.py"
"$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

## Inputs and scope

The producer fingerprints these six Lean sources before forecasting and again after the independent replays. The sealed Python arithmetic and earlier source generators are imported read-only. The full input paths are recorded in `results.inputs`.

| Lean source | Full SHA-256 |
|---|---|
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` |
| `Goldbach/Research/PairedContinuation/LegendreExactSpeciesAndOverlapCreditBridge.lean` | `6318ed07fcca64bc3a87adba5a3a70e4eed0f58c7964161968f50e00022e9c48` |
| `RiemannHypothesis/Research/OddPrefixEvenLiftAndMacroWaveSplitBridge.lean` | `0e0fe6bb6228012062f9b431fa243a23b1577626a35c8bd3fe6c87e9cbfc7703` |
| `RiemannHypothesis/Research/Riemann1859RealRootAndMellinChannelBridge.lean` | `ffbfd6bfbe7ee4f8cc35ea75ffae45409883455d98628c2e44c198d949b43067` |

| Archived receipt | Full SHA-256 | Canonical results SHA-256 |
|---|---|---|
| Run 16B | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` | `1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0` |
| Run 25 | `92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3` | `cd73fffb23a88f3e1e6a1c1ba14511fa468986fc58f0fb83b46705d513bd3092` |
| Run 26 | `99e3873717d53c9522ad9f9a3b35c010b84f60e1045686a50af783db26779ea1` | `37bf56d72e8110d427320761c4a862e2cf7a74ae40d4c15a9366003a9fc68b35` |
| Run 27 | `01eb0782db5829dd0c2389d8f8b8cfa5f9d9af9b49cb63677c63f49552a00463` | `da6c901f819e475a43cf141419c2767e64a8bf259b8016aed0917b38b94e3208` |
| Run 28 | `6e7505ca0d2b4fd7fd4f78b7be8a10e5864ac651cc7fd77dae3ac59457ca5e5e` | `ebd1bf546349fbcdae95960c0d4eefabbd9f685f56c360825d056c922ac648af` |
| Run 29 | `51b56637bf199e0042762cfd1b7a155178237ab34ce02897f09fed5a5bc2ff18` | `18276e8ccf7180235f4765cf9b033f25c1132853b4517e1d3cfb646390330c84` |

## Evidence and replay order

1. `A_pre.shell` retains 440 target shells across nine blocks, plus the individual 14,400 and 1,000,000 controls. In each shell the additive triangular folds give the endpoints, and the factorial anchor gives both wave addresses. The quotient and remainder at each source supply the #013 shear check. Independent #016 pulse counts reconstruct the O1 layers. All earlier clips stop at the square cutoff. Both cutoff stages preserve repeated factors and the middle/outer distinction. An early replay exposed an overlarge fixed core on the 7/20 rows with y=17. The delivered producer caps the common core at the smaller active stage in that block and verifies all 441 historical forecasts.
2. The nested B0–B3 sets and the two B4 majorants use the candidate quotient. The later independent source test determines membership in the true set. The second test enumerates physical five-factor addresses and checks their complete triple multiplicities. The all-index proof bounds the rough integers in the interval using short Selberg weights and a partition by squarefree radical. The natural and decimal scale comparisons use the FLog chart at the physical lower square, retaining the within-wave displacement at both endpoints. The decimal conversion uses the one-slot K-orials for 2 and 5 and checks their matched multiplicities at the anchor. An auxiliary shell contains the factorial boundary 24 and verifies transport across a mark.
3. `A_pre.selberg` retains six growing charts per specified high or auxiliary shell. The source reciprocal basis, weighted numerators and divisor normalization recover the full-period, dense and clipped means exactly. The post-seal controls replay literal divisor-floor expansions at all sources on the auxiliary shell and selected sources at the four high controls. A separate algebraic control straddles D=666 and 667, where the divisor 23·29 enters the general squarefree weight expansion.
4. SHA-256 of the entire canonical `A_pre` is printed before any historical receipt is opened or any destination prime tile is sampled. After sealing, the destination replay recovers exact prime counts, every source commitment is compared with Run 29 on the common carrier, and the 1,000,000 shell receives its own physical replay.
5. `B1` starts from coefficient intervals and uses the uniform Newton trace form for the residue operator. Root intervals supply independent comparisons after the coefficient-only calculations. In addition to the four mean-centered moments, the probe computes a fixed-center quartic for each of the 62 baseline degrees and a shifted sextic for those degrees and the 35 on-seam controls. `B2` compares directed S-fraction intervals and reconstructs the numerator and denominator backwards at every baseline and perturbed degree. The family, perturbation and degree remain explicit in each record.

## Reading exact values

All JSON numerical decisions use integer arithmetic, rational arithmetic or outward intervals. Lower and upper dyadic ticks in the shell and Selberg sections have denominator 2⁶⁰. A signed base64 integer encodes the magnitude in big-endian order, with a leading minus sign for a negative value. In `A_pre.shell`, the source basis contains (P,S) with S/P=Σₛ1/q over the wide primes. The stage stores W and four integers Fₜ. For layer t the error numerator is WP·Lₜ−2N·S·Fₜ. The data also provide the rational mean for the triple candidates, the B4 majorants, the FLog anchor and the within-wave logarithmic tail. Summary correlations are rounded display statistics. Individually named scientific gates can fail in a successfully reproduced lab.

## Verification record

The measured environment was CPython 3.12.3 and NumPy 2.5.4. The two final sequential fresh executions took **80.720 seconds** and **78.337 seconds**. Their JSON receipts and findings files were compared byte for byte. All 22 implementation checks passed. The independent scientific register contains 50 positive observations or identities and 24 failed proposals, for a total of 74 gates.

| Object | SHA-256 |
|---|---|
| Prospective forecast | `68ff305542bc7aa52f8ca811c42d2e03cbbf1fba7444fa3e61b30962482127f1` |
| Canonical results | `ba1fe6cc0a655e70a1c071e68103bf1ef91acfbd5d002d53e0fc0557175ca282` |
| Complete JSON file (31,952,321 bytes) | `143045b40f83b59e096aa80a544a51d43aaef0861bd0d8672667215780d88d71` |
| Findings file (47,769 bytes) | `c6e933d342c5e79aa3908ac8424c8028cadfa7546e46e7f69823588842bb870e` |
| Producer | `af86756a249c8a56e0eee32120d2f501847fef0187d42458c3f37f24e19e5a85` |

An independent receipt reader reconstructed all 884 signed O1 three-layer balances and all 588 full and clipped growing-Selberg balances from their stored integer numerators. It checked every FLog endpoint conversion against 70-digit natural and decimal logarithms, every five-factor fiber total, all twelve sealed inputs, the prospective seal and the canonical results hash.

A second direct rational calculation started from the archived Run 29 velocity brackets and recovered intersecting enclosures for all 248 centered moments, 62 fixed-center quartics and 97 shifted sextics. Independently reading the signs of the archived coefficient and velocity intervals confirmed the alarms in all 175 perturbed degree rows. The prescribed EFT auditor returned `passed: true` and `violation_count: 0`.
