# Run 29 reproduction manifest

December 4, 2026. Run 29 is an isolated Tier (C) lab. The spectral calculation covers ξ degrees 1–50, two quadratic families in degrees 1–16, and five perturbed ξ families in degrees 1–35. The shell calculation covers nine blocks of 440 targets and a separate 14,400 control. The signed square-shell operator uses the complete wide-source range on every target.

| Artifact | Purpose |
|---|---|
| [Producer](probe_r29_narrowed_spectral_spread_quartic_offset.py) | Rebuilds the source forecast, opens the frozen receipts, performs independent replays, and writes the two generated files |
| [Machine receipt](receipt_r29_narrowed_spectral_spread_quartic_offset.json) | Exact arithmetic, directed intervals, finite set partitions, individual-source commitments and scientific gates |
| [Findings](findings_r29_narrowed_spectral_spread_quartic_offset.md) | Results, formulas, their domains, and the remaining proof obligations |
| [Manifest](MANIFEST_R29.md) | Provenance, reproduction commands and measured verification |

## Reproduction

Run the following from `/home/nothideokuze/NewMagik/ExactFlickerTheorem` in the shared CPython 3.12.3 and NumPy 2.5.4 environment. Each producer invocation uses a new interpreter.

```sh
lab=research/Run29_NarrowedTarget_SpectralSpreadAndQuarticOffset_Lab
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B "$lab/probe_r29_narrowed_spectral_spread_quartic_offset.py"
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

## Frozen inputs

The producing process checks the full bytes of the six Lean sources before and after the numerical run. It verifies both the full bytes and canonical results of each historical receipt after sealing the forecast.

| Lean source relative to the kernel | SHA-256 |
|---|---|
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` |
| `Goldbach/Research/PairedContinuation/LegendreExactSpeciesAndOverlapCreditBridge.lean` | `6318ed07fcca64bc3a87adba5a3a70e4eed0f58c7964161968f50e00022e9c48` |
| `RiemannHypothesis/Research/OddPrefixEvenLiftAndMacroWaveSplitBridge.lean` | `0e0fe6bb6228012062f9b431fa243a23b1577626a35c8bd3fe6c87e9cbfc7703` |
| `RiemannHypothesis/Research/Riemann1859RealRootAndMellinChannelBridge.lean` | `ffbfd6bfbe7ee4f8cc35ea75ffae45409883455d98628c2e44c198d949b43067` |

| Archived receipt | Entire file SHA-256 | Canonical results SHA-256 |
|---|---|---|
| Run 16B | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` | `1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0` |
| Run 25 | `92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3` | `cd73fffb23a88f3e1e6a1c1ba14511fa468986fc58f0fb83b46705d513bd3092` |
| Run 26 | `99e3873717d53c9522ad9f9a3b35c010b84f60e1045686a50af783db26779ea1` | `37bf56d72e8110d427320761c4a862e2cf7a74ae40d4c15a9366003a9fc68b35` |
| Run 27 | `01eb0782db5829dd0c2389d8f8b8cfa5f9d9af9b49cb63677c63f49552a00463` | `da6c901f819e475a43cf141419c2767e64a8bf259b8016aed0917b38b94e3208` |
| Run 28 | `6e7505ca0d2b4fd7fd4f78b7be8a10e5864ac651cc7fd77dae3ac59457ca5e5e` | `ebd1bf546349fbcdae95960c0d4eefabbd9f685f56c360825d056c922ac648af` |

## Order of the calculations

1. The shell producer constructs earlier cofactor intervals from both endpoints. It uses the additive triangular sums to obtain the square, the cube and the extracted address d=(U₀+T)−F−F. The factorial anchor, two endpoint wave indices and slots, each q, and both quotients and remainders determine the #013 phase. The inclusive square cutoff is N. The Euler factors use the folded KFlexp step. The absorber and #016 division-difference pulses preserve repetitions and physical multiplicities. The #026 factorization replay retains the singleton, square and cube components together with the side of z on which each prime lies.
2. Both single-sum rungs use signed physical addresses. The full-period and physically clipped means have exact recoverable integer numerators. The clipped calculation enumerates only squarefree divisor products that can affect the upper floor, then shares reciprocal-prefix numerators across the actual q endpoints. The two Selberg levels include the exact 19# core and optimal divisor weights and use union products on the same addresses.
3. A canonical SHA-256 of `B_pre` commits both shell and Selberg forecasts before the process reads archived receipts or opens a destination shell. The subsequent destination replay recomputes prime counts, overlap credit, source ownership and rail classes. Separate controls start from the middle-prime triples, from full local factorizations, and from literal modulus floor differences. The 14,400 control replays every active O1 source/modulus and each O2 expansion. The high-control replays additionally inspect the first, middle and last sources.
4. In the spectral branch, the direct zero-heat raw moment quadrature extends the available normalized ξ coefficients. Comparisons on the common indices check archived moments and reproduce the root/velocity and S-fraction projections byte for byte. Directed polynomial evaluations verify the new roots. A separate unweighted Newton Gram computation determines the squared-residue trace. Perturbations of the generating series are exact rational transforms. Their real-root census uses the complete critical-point ladder and signed rational continued fractions. The heat operator acts on the transformed moments.
5. The universal set derivations appear in the findings. The initial range certificate uses consecutive intervals of indices between prime births, each checked at its upper endpoint. An analytic inequality covers the remaining infinite tail. The findings give the multisets attaining the centered variance bound, with arithmetic controls in `set_laws29`. The receipt includes a physical counterexample to vanishing pure-triple residuals. The all-index shell-margin and baseline all-degree velocity claims remain open.

## Reading the receipt

`results.B_pre.shell` carries the head, rational and exact credits, both rungs, exact numerator references, centered enclosures and source commitments. Its shared reciprocal integer representation is decoded in the B1 findings. `B_pre.product` gives both exact Selberg numerators by normalization and the resulting three floors. `B_post` contains the independent physical runs, inverse triple counts, exact indexed RSC silhouettes and the per-block summaries.

`A_spectral` lists all roots and velocity intervals, ordered S-fraction indices, upper Hermite amplitudes, dispersion fits and root-free trace enclosures. `A_crescent` separates the first failures of continued-fraction positivity, the unit velocity ceiling and negative-real support. `set_laws` records the exact stage intervals. Implementation checks and the scientific gate register are separate.

## Verification record

The two sequential fresh interpreter runs took **65.480 s** and **64.063 s**. Their 20,796,522-byte JSON receipts and 43,636-byte findings were compared byte for byte. SHA-256 values are given below.

| Object | SHA-256 |
|---|---|
| Prospective Legendre forecast | `7caab181b70be225e54e854bcb6365392b530ab4a59c22394de6256a5daa184d` |
| Canonical results | `18276e8ccf7180235f4765cf9b033f25c1132853b4517e1d3cfb646390330c84` |
| Complete JSON file | `51b56637bf199e0042762cfd1b7a155178237ab34ce02897f09fed5a5bc2ff18` |
| Findings file | `fe4f4f7dd094593a12e31a72a3f92eff61a913945be1480889da7ca5e61290ca` |
| Producer | `f16cfd84d86278ef29c1634918ce42f440119e095a8f86c9be6831f5f704103c` |

The EFT auditor returned `passed: true` and `violation_count: 0`. All 25 implementation checks passed. The 40 scientific gates comprised 35 positive findings and five counterexamples to proposed conditions. The false conditions were the positive lower velocity at every on-seam root, the penultimate step giving the first alarm for every perturbation, identically vanishing pure-triple residuals, and the two uniform 0.40% excess thresholds.

An independent receipt reader decoded the stored integers and reconstructed both centered-error balances, every outward interval, and both budget comparisons on all 882 shell/rung rows under both mean conventions (1,764 reconstructions). Every reverse-placement source digest matched. Independent consecutive-prime and endpoint checks verified the 31 disjoint intervals covering every integer from 8 through 1,048,575. The analytic inequality in the findings covers the tail starting at 1,048,576. An independent rehash verified the six allowed Lean sources, the five archived receipts including their canonical results, the forecast, and the final results.
