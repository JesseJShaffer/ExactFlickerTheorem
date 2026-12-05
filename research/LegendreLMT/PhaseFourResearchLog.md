# Phase 4 Kurama Tail 9 local seal — 2026-12-05

## Scope and custody

All edits and build artifacts are inside `research/LegendreLMT/`. The root kernel, `Tracking/`, and the Saito reference workspaces were read only. No commit or push was made. The optional Saito v9 Cubic-Geode minorant and multiple-face module was reviewed in `research/Saito_v9_Hardened_Kurama_Geode_Research/geode/GEODE.md` and deferred; this seal covers the seven registered modules below.

## Formalized results

| Module | Lines | Theorems | `.olean` bytes | Main result |
| --- | ---: | ---: | ---: | --- |
| `PhaseThreeRankTwoSpecies.lean` | 366 | 12 | 44,664 | Actual fourth-root rank-two iff repeated triprime, `Qrank2 = Qsq`, and the all-depth finite-carrier Geode face identity with the actual next-prime rank cap. |
| `PhaseFourCyclicTransportAndBlockTelescoping.lean` | 153 | 12 | 40,608 | Integer cyclic norm, leave-one-out identity, nine-lane share receiver, consecutive-prefix telescope, exact rational `c=1.0054` threshold, and a dyadic product bridge with explicit price input. |
| `PhaseFourKorialEliminatorAndSavingsBank.lean` | 399 | 24 | 63,912 | Peeled wave coordinates, raw six-phase and 6q hit-list cancellation, strict-head cubic semiprime bank, exact open-left clipped count with discarded-cofactor debit, corrected 433 first-owner rule, moving cubic horizon, and universal 487,410 corridor divisor schedule. |
| `PhaseFourMovingHorizon.lean` | 28 | 1 | 7,512 | Exact cofactor quotient floor past `√W` from the nonempty two-axis tail condition, for `W≥3`. |
| `PhaseFourPhysicalSixQ.lean` | 48 | 1 | 10,800 | Full physical `6q` tile raw signed zero sum, with every non-hit address contributing zero and quotient source retained. |
| `PhaseFourSharedCofactorAndSignedGram.lean` | 377 | 19 | 73,240 | Shared-cofactor aggregation including the affine baseline and five-way interval containment, positive-drift period-six family, chiral multiplicativity and exact even mod-4 rail under odd-cofactor hypotheses, and finite Gram normal-equation Schur bound. |
| `PhaseFourGramPSD.lean` | 52 | 1 | 10,072 | Rational finite-feature Gram matrix positive semidefiniteness, split from the shared-cofactor module to keep both under 400 lines. |

The seven modules contain **70 theorem declarations**. The all-depth identity is proved rowwise, lifted to an arbitrary finite physical carrier, and specialized to `actualProperSources` when `B < u^(d+1)` and the next-prime head condition holds. For `d=3, m=2` it recovers `3K=3M0−3M1+2M2+Qrank2`; the separate rank-two theorem identifies `Qrank2=Qsq`. For `d=2`, the abstract cap `r≤2` does **not** alone yield `K=M0−M1`. That shorter form uses the stronger proper-source rank cap `r≤1` on the subcubic rough carrier, as explained in the Saito v9 note.

The exact clipped bank theorem is `phaseFour_prime_count_exact_discarded_debit`: for `2≤X`, `X²≤L`, `U<X³`, the prime count in the `X`-rough physical window `(L,U]` equals its rough count minus the sum, over prime bank owners `a∈[X,X²)`, of each raw clipped cofactor-window size less its `Discarded_X` count. Unique sorted prime-product placement is proved before the cardinality subtraction. The 433 first-owner equivalence is stated with `a.Prime`; without that hypothesis it is false for composite `a`.

## Finite replay

`check_phase_four_korial_ablation.py` uses additive first-strike source pulses and an explicit square-cutoff bank assertion. Its JSON receipt was reproduced byte-for-byte in fresh `python3 -B` runs. It tests the cubic banks at `X=7,11,13`, all `b∈[433,187241]` for the discarded-mask equivalence, and 420 displayed corridor slots (`k=1..20`, offsets `200..220`). The Lean corridor result covers **all** `k≥1`.

| `X` | Prime bank size | Open-left prime count | Bank product debit |
| ---: | ---: | ---: | ---: |
| 7 | 12 | 53 | 24 |
| 11 | 26 | 187 | 89 |
| 13 | 34 | 288 | 130 |

| Shell `N` | Fourth-root head-clear odd slots | Exact primes | Remaining composite species |
| ---: | ---: | ---: | --- |
| 67 | 30 | 15 | 15 semiprimes |
| 193 | 73 | 41 | 28 semiprimes, 2 repeated triprimes, 2 squarefree triprimes |
| 300 | 110 | 56 | 49 semiprimes, 1 repeated triprime, 4 squarefree triprimes |

The receipt retains per-rail upper-bound stages: all odd physical slots, head-clear slots, total Exact Species debit, and chiral `W⁺/W⁻` debit. These are finite ablations, not a uniform shell bound. The raster used 84 prime sources and recorded 371,807 source-hit events through its declared maximum target 187,241.

## Audit and limits

- `lake -d research/LegendreLMT build --wfail`: **PASS**, 5,620 jobs. All seven modules are registered as default local Lake targets.
- `leanchecker`: **PASS** on all four Phase 3 modules, all six Phase 4 modules, and `AxiomAudit.lean`. The audit module was compiled locally with `-DwarningAsError=true -o .lake/build/lib/lean/AxiomAudit.olean` before checker replay.
- `AxiomAudit.lean`: **231** printed theorem dependencies, including every public theorem in the seven modules; the only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
- Module size and hygiene: all seven modules are below 400 lines and 150 KB `.olean`; zero forbidden-token matches and zero real/complex/log imports.
- `audit_nff_research_lab.py research/LegendreLMT --mode eft --json`: **PASS**, `violation_count=0`; the Phase 4 receipt includes positive native-operator counters.

The nine-lane inequality is an exact algebraic receiver **given** the whole-source and per-lane inputs. The dyadic product bridge requires an explicit product-price input; a bit-tick inequality alone cannot imply an arbitrary prime-product inequality. The Gram survivor bound is exact **given** its normal equation and prime-feature orthogonality on the physical carrier. The raw six-phase, 6q hit-list, and full physical-address zero sums do not imply cancellation after the discarded-owner mask. The moving-horizon theorem proves the exact floor inequality `√W < ⌊U/(W+1)²⌋`; the approximate `X_cof ~ √U/W` scaling remains a paper interpretation. Those inputs, and a uniform positive survivor margin on each prescribed shell, remain the mathematical work needed for all-`N` Legendre closure. The optional v9 multiple-face identity can transfer work from high moments to exact-rank faces, but its paper derivation is not a Lean declaration in this seal.

## SHA-256 custody

| Artifact | SHA-256 |
| --- | --- |
| `PhaseThreeRankTwoSpecies.lean` | `f510a7bb8fc2a7ec8c155f83fd6a6fe6ae91abf28842c00a997f87b13f7d10bd` |
| `PhaseFourCyclicTransportAndBlockTelescoping.lean` | `0dd9ee9744ad58bb3ec21f27cf6a7b3283158b2a913f6085bd7bba2eb34044bf` |
| `PhaseFourKorialEliminatorAndSavingsBank.lean` | `86744c0fa5f66ca6848b8e5410959d57eeeb4ff32fdc365bd9274683e7f2345d` |
| `PhaseFourMovingHorizon.lean` | `633287f49988f40951c487eae628736d20620e0ae0b4540e205bd38524ed20aa` |
| `PhaseFourPhysicalSixQ.lean` | `29166d719502ba807e8d2debf7fd1c1591a9629bb5c7dcdbf2f8f7b065a042a9` |
| `PhaseFourSharedCofactorAndSignedGram.lean` | `8de4e514ea4ae26533e9c2a2f36acec1a997154a0af2ad70d9ca20c9f8f258ec` |
| `PhaseFourGramPSD.lean` | `98ad1113dd4cd0b997b8499315b0c97b338cf42d0815a9d969fd4fb30cf48428` |
| `AxiomAudit.lean` | `4a8c56cbb2f4f016fef7e675847f4a61dadabc19fc37f2b604a9903c1f8e32ec` |
| `lakefile.toml` | `6249c283366167b552a15d45e7f559789561f861a70751b095875730eb873773` |
| `check_phase_four_korial_ablation.py` | `7cefdf3b6f20ea1867a9356a1a0c79bd92ae56ac0f7f01498b7142faad304242` |
| `receipt_phase_four_korial.json` | `a6cfcabf3a277c229d207e4525e356532fedc82998382d9551ead5b674d31cab` |

The local `.gitignore` makes this one receipt visible despite the parent research-wide `*.json` rule, so a normal checkpoint can include the evidence.
