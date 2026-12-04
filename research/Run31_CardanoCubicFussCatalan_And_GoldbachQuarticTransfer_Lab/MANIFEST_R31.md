# Run 31 reproduction manifest

December 4, 2026. This isolated Tier C lab measures real shifted-cubic roots and their velocities, three-factor placements between consecutive squares, and paired-prime counts on quartic-screened Goldbach windows.

| File | Contents |
|---|---|
| [Producer](probe_r31_cardano_fusscatalan_goldbach_quartic.py) | Pure-real coefficients, integer and rational bounds, source forecasts, independent destination replays and deterministic report writer |
| [Receipt](receipt_r31_cardano_fusscatalan_goldbach_quartic.json) | Individually addressable roots and velocities, recoverable prime-triple fibers, per-even ledgers, source-phase commitments and step counts |
| [Findings](findings_r31_cardano_fusscatalan_goldbach_quartic.md) | Derivations, corrected identities, all family comparisons, scientific gates and next proof target |
| [Manifest](MANIFEST_R31.md) | Reproduction commands, input pins, output hashes and independent verification |

## Reproduction

Run these commands sequentially from the ExactFlickerTheorem root. Each interpreter computes both outputs. Times below are external wall-clock measurements, excluded from the two deterministic files.

```sh
run31lab=research/Run31_CardanoCubicFussCatalan_And_GoldbachQuarticTransfer_Lab
run31py=/home/nothideokuze/VirtualFiles/venv/bin/python3
OPENBLAS_NUM_THREADS=1 "$run31py" -B "$run31lab/probe_r31_cardano_fusscatalan_goldbach_quartic.py"
OPENBLAS_NUM_THREADS=1 "$run31py" -B "$run31lab/probe_r31_cardano_fusscatalan_goldbach_quartic.py"
"$run31py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$run31lab/" --mode eft --json
```

## Source fingerprints

These are the six Lean inputs pinned by the producer. Sealed older Python producers supply the additive folded-sum evaluator, square-onset division-difference sources, dyadic interval arithmetic, earlier moment coefficients and independent root-isolation controls. The 17-M1 and 17-M3 formulas are evaluated here from their stated definitions. Mathematical corrections and scope are recorded in the findings.

| Lean input | Full SHA-256 |
|---|---|
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` |
| `Goldbach/Research/PairedContinuation/LegendreExactSpeciesAndOverlapCreditBridge.lean` | `6318ed07fcca64bc3a87adba5a3a70e4eed0f58c7964161968f50e00022e9c48` |
| `RiemannHypothesis/Research/OddPrefixEvenLiftAndMacroWaveSplitBridge.lean` | `0e0fe6bb6228012062f9b431fa243a23b1577626a35c8bd3fe6c87e9cbfc7703` |
| `RiemannHypothesis/Research/Riemann1859RealRootAndMellinChannelBridge.lean` | `ffbfd6bfbe7ee4f8cc35ea75ffae45409883455d98628c2e44c198d949b43067` |

| Earlier receipt | Full SHA-256 | Canonical results SHA-256 |
|---|---|---|
| Run 16B | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` | `1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0` |
| Run 25 | `92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3` | `cd73fffb23a88f3e1e6a1c1ba14511fa468986fc58f0fb83b46705d513bd3092` |
| Run 26 | `99e3873717d53c9522ad9f9a3b35c010b84f60e1045686a50af783db26779ea1` | `37bf56d72e8110d427320761c4a862e2cf7a74ae40d4c15a9366003a9fc68b35` |
| Run 27 | `01eb0782db5829dd0c2389d8f8b8cfa5f9d9af9b49cb63677c63f49552a00463` | `da6c901f819e475a43cf141419c2767e64a8bf259b8016aed0917b38b94e3208` |
| Run 28 | `6e7505ca0d2b4fd7fd4f78b7be8a10e5864ac651cc7fd77dae3ac59457ca5e5e` | `ebd1bf546349fbcdae95960c0d4eefabbd9f685f56c360825d056c922ac648af` |
| Run 29 | `51b56637bf199e0042762cfd1b7a155178237ab34ce02897f09fed5a5bc2ff18` | `18276e8ccf7180235f4765cf9b033f25c1132853b4517e1d3cfb646390330c84` |
| Run 30 | `143045b40f83b59e096aa80a544a51d43aaef0861bd0d8672667215780d88d71` | `ba1fe6cc0a655e70a1c071e68103bf1ef91acfbd5d002d53e0fc0557175ca282` |

## How to read the receipt

1. The producer constructs all 50 Legendre forecasts from earlier quotient-source addresses and all 36 Goldbach forecasts from their lower banks and source phases. Source ranges for different targets overlap numerically. Each Goldbach prediction reads only its own lower bank and its sources through the square cutoff. The producer prints the SHA-256 of the entire canonical `results.pre` before loading any archived receipt, factoring the upper-arm destinations, or replaying shell placements. Repeating the hash after all replays detects mutation.
2. `pre.shell.rows[N].B3_raw` decodes as Base64 little-endian signed 32-bit rows with six columns. They are the three ascending source primes, the candidate cofactor, the number of high primes, and the prime-cofactor flag. Each row reconstructs its physical square-shell address. The JSON gives exact quartile order statistics, class histograms and source cutoffs alongside the raw rows. The historical checks cover 49 Run 29 shells and 50 Run 30 shells.
3. `pre.goldbach.rows` records each factorial mark, ordered lower-prime bank digest, #013 source quotient/remainder digests, #016 pulse counts, first owners and all incidence layers. Packed lower addresses of rough rows round trip with the sealed Run 21 format. `goldbach.rows` gives the six OMC counts, lower/upper chirality, Exact Species grouped by distinct source count, and an unrestricted high-exponent witness where one exists. The quartic cap applies on the rough rows. A separate sufficient condition extends it to the full bank when the first prime missing from E has fourth power at least E. The receipt checks the change from 60,060 to 60,062 and a small all-Shield control at E=30. `goldbach.steps` includes both changing banks and the independent signed depth-one balance.
4. `global_cubics` gives the corrected coefficient recurrence, directed tail/root/speed bounds and an original-polynomial check for every root. `local_roots` keeps the first ordinary trial, any subsequent reciprocal change or positioning bracket, its signed Taylor remainder, both velocity formulas and the Run 30 comparator. A positive gap from independent coefficient positioning is credited explicitly. The two anchors at one degree are two tests of the same leftmost root.
5. `all_checks_ok` tracks implementation, arithmetic and input agreement. `results.gates` records candidate claims with disjoint `R31-POS-` and `R31-GUARD-` IDs. An unresolved infinite-limit claim has its own scope field.

## Verification record

Two final fresh CPython 3.12.3 processes ran sequentially in **10.689 s** and **10.332 s**. A separate driver retained the first files in memory and compared the complete receipt and findings bytes with the second outputs. The syntax-tree check found no exponentiation operators, complex literals, or calls to the prohibited arithmetic and prime-table functions. The six Lean sources and seven earlier receipts matched their fingerprints.

| Object | Bytes | SHA-256 |
|---|---:|---|
| Prospective forecast | — | `6b4432d5ce3820edc032bca79489fbd3dbffac210306c275543cdcaa222b7066` |
| Canonical results | — | `bcef2ec908d7f6bd1584773f57cbe44a33d4b3004b50a40ff01b681cdd39ecf2` |
| Complete JSON | 1,792,165 | `0190cc2db6be78b3f962d1a734b21e5dec34c9be43a60e89a1557f027cb14852` |
| Findings | 45,039 | `2abbc4e1eb38426d89eb13ccbf849cb7f84888cf6fa15b0b50a62aad0e57b3cf` |
| Producer | — | `de040e65dddc33230a2ccc9d844037742a64ef89f0e0cf95c55faa143d2e33fa` |

The 19 implementation checks passed. Of 19 separately registered scientific assertions, 15 passed and four failed on the stated data or definitions. The four failures concern the originally supplied Fuss–Catalan ratio, the original-anchor cubic working on every trial, the proposed centered-cubic coefficient, and the quartic factor cap on unrestricted mirrors.

Independent verifiers reconstructed all 7,695 shell placements by forward multiplication, checked the leftmost-root certificates using direct translated coefficients and Descartes variations, and matched all 129 shifted-cubic root and velocity enclosures. A separate division-difference factorization reproduced the six-cardinality counts for all 36 evens, 576 ordered prime-rail counts, and 715,082 zero-persistence factor checks across 305,320 shared lower addresses. An independent reader checked the final input and output hashes, every unrestricted Shield bound, the example at 60,062, and the per-row species balances.

The prescribed `--mode eft --json` audit returned `passed: true` and `violation_count: 0` with one Python file, one receipt, and no CSV files. The audit and research are confined to this four-file deliverable and its read-only inputs.
