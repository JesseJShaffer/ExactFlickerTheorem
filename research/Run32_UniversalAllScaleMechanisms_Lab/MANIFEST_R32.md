# Run 32 reproduction manifest

December 4, 2026. This Tier C lab tests all-degree spectral criteria, a quartic Goldbach incidence count, and a reversed Selberg sum between consecutive squares. The six earlier Lean sources were read as pinned definitions. The new all-scale derivations are in the findings.

| File | Contents |
|---|---|
| [Producer](probe_r32_universal_all_scale_mechanisms.py) | Generates forecasts, archives their digest, replays the destinations and coefficients, and writes both deterministic outputs |
| [Receipt](receipt_r32_universal_all_scale_mechanisms.json) | Exact incidence counts, rational sums and weights, outward spectral intervals, independent controls and scientific gates |
| [Findings](findings_r32_universal_all_scale_mechanisms.md) | Proofs, scope of the conclusions, measurements by degree, rail and shell, and the next proof target |
| [Manifest](MANIFEST_R32.md) | Reproduction commands, input and output hashes, and validation results |

## Reproduce

Run from the ExactFlickerTheorem root. Each invocation uses a fresh interpreter, enables assertions, and writes only the receipt and findings in this lab. Numerical timing stays outside both files.

```sh
run32dir=research/Run32_UniversalAllScaleMechanisms_Lab
run32py=/home/nothideokuze/VirtualFiles/venv/bin/python3
OPENBLAS_NUM_THREADS=1 "$run32py" -B "$run32dir/probe_r32_universal_all_scale_mechanisms.py"
OPENBLAS_NUM_THREADS=1 "$run32py" -B "$run32dir/probe_r32_universal_all_scale_mechanisms.py"
"$run32py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$run32dir/" --mode eft --json
```

## Pinned inputs

| Lean source | SHA-256 |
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
| Run 30 | `143045b40f83b59e096aa80a544a51d43aaef0861bd0d8672667215780d88d71` | `ba1fe6cc0a655e70a1c071e68103bf1ef91acfbd5d002d53e0fc0557175ca282` |
| Run 31 | `0190cc2db6be78b3f962d1a734b21e5dec34c9be43a60e89a1557f027cb14852` | `bcef2ec908d7f6bd1584773f57cbe44a33d4b3004b50a40ff01b681cdd39ecf2` |

## Evidence

1. The first printed SHA-256 commits the full `results.pre` object before opening an archived receipt or examining target winners. The shell side contains clipped source quotients, all requested levels, weights and counts by class. The mirror side contains lower banks, square-cutoff source phases, the simplex enclosure, and the predicted species deficit. Source ranges can overlap numerically across different targets. Each forecast uses its own stated inputs. The post-seal checks start from the earlier receipts and independently factor and classify the mirror destinations.
2. `operator` stores the degree-by-degree monic Gram products, inverse-residue trace from coefficients, independent root trace, adaptive exponential controls, and fixed-center tests with the actual mean. The weighted Gram uses the column coefficient convention. Entries recording negative support, signed weights, or a bounded average inverse with a single small gap test the exact scope of the implications.
3. `curvature` compares Turán curvatures, tilted variances and consecutive Hankel pivots across the three archived families and two even synthetic kernels. The producer evaluates both kernels on real meshes with explicit outward errors. A real Taylor bound on the integrable derivative, followed by Euler–Maclaurin at orders 400 and 200, certifies the two mesh debits by integer products. The report includes the second-mesh check and the exact Gaussian-times-polynomial counterexample.
4. The 48 ladder evens form eight six-target blocks. The six primorial or doubled-primorial Shield anchors and their neighbors contribute twelve rows. Two coincide with ladder rows, giving 58 distinct targets. For every row the canonical six-cardinality tuple uses odd lower addresses with `floor(sqrt(E)) < p ≤ E/2`. The labels S, R and T distinguish two middle primes, a repeated factor in a two-hit triple, and three distinct primes. Every new phase can be reconstructed from the local factorial anchor, the source quotient and the lower address. The two single-slot factorial ratios at 2 and 5 check the decimal conversion of the logarithm used in S ln(E)/W. The integral and dyadic asymptotics use natural logarithms.
5. `pre.shell.charts` stores the dividend and divisor of each rational weight and the combined weights at their least common multiples. The four physical triple classes at each of 60 shell/level pairs give 240 individual weighted estimates. All signed remainders, class counts, naive and grouped absolute bounds can be reconstructed exactly. The five prescribed fixed levels give finite comparisons. The proposed growing level has its own all-index sufficient remainder inequality in the findings.
6. `all_checks_ok` concerns correct computation and replay. The independent `results.gates` register includes failed proposed inequalities. The dyadic analytic result, per-target Goldbach question, unbounded-degree spectral question and growing-level Legendre estimate each have an explicit scope. The prime number theorem in fixed residue classes is a named analytic input to the written derivation. Reproduction uses local numerical data. [Fixed-modulus prime number theorem](https://dlmf.nist.gov/27.11)

## Verification

Two final fresh CPython 3.12.3 interpreters took **34.326 s** and **34.276 s**. A separate driver compared the complete first and second receipts and findings in memory. Both byte comparisons passed. All 23 implementation checks passed. The scientific register has 18 named propositions. Nine passed, eight failed their stated test, and the growing-level all-index remainder estimate is open.

| Object | Bytes | SHA-256 |
|---|---:|---|
| Prospective forecast | — | `a4af7957952ff385efe459b71b9c290a067f30122c792bea0d40717376b90b2c` |
| Canonical results | — | `117b5332ea6e81944ebdced757e8b5a26801e649e783d582b47355e74354ed29` |
| Complete JSON | 3,129,319 | `2367995e9f8e8fe0106fb91710fb05ef3b5d2f499f7e49052e18f8b46998e6b7` |
| Findings | 51,493 | `39af5b98031ebe65cbcb382a9e5538cd1a56f358b6bcaac3320cb812fcf8b3ad` |
| Producer | 80,142 | `a9452a3d6d28a05ace87390e0d315e12af58fc2792a597997648e449d1abd845` |

Independent checks recovered the six-cardinality tuples and species deficits on all 58 distinct targets, 5,087 active middle-source profiles, and all six Shield transitions. A separate shell implementation reconstructed 562,891 candidate triple placements, 24,224 individual class/modulus counts and all 240 signed class sums. Direct divisor-square and quotient-rank evaluations agreed. The spectral checks independently used isolated residues, Hankel pivots, two synthetic real meshes, and the exact rational counterexample. Separate real integrations and an independent review of the averaging proof checked the simplex normalization and its application to the six rails.

The initial EFT audit flagged a variable-stride read in the quotient histogram. The final code counts divisibility on the occupied quotient addresses by #016 division-difference pulses weighted by their multiplicities. It reproduced the same complete prospective forecast. Both measured executions above used this implementation. The prescribed final audit returned `passed: true`, `violation_count: 0`, one Python producer, one receipt and zero CSV files.
