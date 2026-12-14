# Run 33 reproduction manifest

This Tier C lab covers the triple residual in the open shell between consecutive squares. The written all-index derivations, the finite forecasts and the bounds that still need a proof are recorded in the [findings](findings_r33_legendre_triple_remainder_goal.md).

| File | Contents |
|---|---|
| [Producer](probe_r33_legendre_triple_remainder_goal.py) | Implements the four workpackages, seals the prospective data and verifies it against the archived and forward calculations |
| [Receipt](receipt_r33_legendre_triple_remainder_goal.json) | Factorial charts, support weights, quotient counts, rank allocations, outward intervals, all-index constants and scientific gates |
| [Findings](findings_r33_legendre_triple_remainder_goal.md) | Mathematical arguments, scope, comparison across 12 shells and Lean promotion candidate |
| [Manifest](MANIFEST_R33.md) | Reproduction commands, custody and verification results |

## Reproduction

From the ExactFlickerTheorem root, use a fresh interpreter for each invocation. The driver enables assertions, requires bytecode suppression and uses one BLAS thread. CPU timing stays outside the two generated files.

```sh
r33dir=research/Run33_LegendreTripleRemainderGoal_Lab
r33py=/home/nothideokuze/VirtualFiles/venv/bin/python3
OPENBLAS_NUM_THREADS=1 "$r33py" -B "$r33dir/probe_r33_legendre_triple_remainder_goal.py"
OPENBLAS_NUM_THREADS=1 "$r33py" -B "$r33dir/probe_r33_legendre_triple_remainder_goal.py"
"$r33py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$r33dir/" --mode eft --json
```

## Input custody

The receipt field `results.inputs` lists all six pinned Lean files and the full and canonical hashes for Run 16B and Runs 25–32. `r27.pin27` verifies the six sealed Lean source bytes before forecasting and again after replay. The only Tracking program invoked is the separately prescribed audit. The earlier Python producers are local arithmetic dependencies. Each fresh run constructs the complete source forecast before opening any archived receipt.

## Verification

The final two sequential, fresh interpreter runs took **13.786 s** and **13.395 s**. The external driver compared the complete JSON and findings bytes in memory and required each process to finish within 150 seconds. The prescribed EFT audit returned `passed: true` and `violation_count: 0`. The directory contained exactly the four files listed above.

| Object | Bytes | SHA-256 |
|---|---:|---|
| Prospective source forecast | — | `5b6cf9eafdf3806b3dfe1a2b1df0585d17b24121331f91efe293550256d16dec` |
| Canonical results | — | `3bc552a680ee7adabea6f58aa7d6dc13079ebbf0bf87d6657acd08029f84b257` |
| Producer | 188,355 | `e3f97f3f82463b6180a44bc0d634c7acba2dccde2fbf204f3aac9dfe0f1c8f32` |
| Full receipt | 4,344,273 | `1fee171847e46539cfbbedeaca75dca854cf0f56d5ae0f48264ecccb9c8dcd11` |
| Findings | 92,688 | `1cbf0931707b01563eed1bf0beba2aebd257852db405f7acbfe82e25e650a335` |

All 55 implementation checks passed. The 25 scientific gates separately record paper derivations, finite outcomes, counterexamples and open inequalities. The audit covered one Python producer and one JSON receipt. A separate Python syntax-tree check found zero uses of exponentiation operators, power built-ins, complex numeric operations, gcd calls or library prime sieves.

## Verification coverage

- The twelve native square shells contain 84 growing-level cells and 336 class/level counts. The post-seal replay checked 48 independent forward-source counts, 91 literal modulus controls, 216 switch endpoints, 108 square telescopes and 35 first-quotient crossings. The five-register species decomposition reconstructs 13,760 occupied triple copies.
- The factorial-grid phase comparison contains 22,596 window/level cells. Its 797 native endpoint/source rows test both quadratic residues through the square cutoff. The experiments retain all seven centered and uncentered errors for each actual square, 132 tight and 64 wider translations, 64 shifts with a shared head primorial, and the neighboring square controls. Independent arithmetic reproduced the original 17,220 comparisons, decoded all 5,376 additional locked translations, and matched all 545 sequential source exposures.
- The two CRT constructions record an adversary preserving a small primorial and one preserving every native head phase. Independent prime-source placement recovered all 7,940 occupied offsets of the latter across the twelve charts and their multiplicities. An independent sum of the union coefficients recovered its exact weights, reachable main terms and positive signed residuals in all 84 cells. The proof records the exact-width convention, its all-index large-residual construction and the stronger head-clear version on a positive proportion of native indices.
- Independent factor reconstruction checked 36 high-pair tables. Independent integration reproduced both singleton-cover coefficients. At N=1,000,000 there are 750 prime-quotient addresses and 764 rough triple incidences. The two extra physical addresses contribute 4 and 10 incidences. Their factorizations are 239·241·251·263·263 and 191·197·271·281·349.
- The physical high-pair replay constructs head-clear and through-z-clear masks from ordered divisor pulses at each pair/cofactor copy. The two masks agree with the separate middle-source count. The receipt includes a true high-pair address with a rough cofactor equal to y³+18 and checks the corrected floor condition at the first prime P>y.

## Mathematical outcome

The smooth one-dimensional three-pair integral is enclosed in [0.56644169110320455252207788652188648, 0.56644169110320455252207788652188649]. The paper derivation of the singleton and pair cover gives a uniform limsup coefficient at most 0.500088345055827. The discrete six-unit witness identity at the rational cut 189/400 gives at most 0.500088364646371. The factorial-rung floor error is lower order and the active Selberg prime support is at most y. These are Tier C results for Lean promotion. The requested coefficient below 0.10 on every sufficiently large native shell and a uniform comparison with its headroom remain open.
