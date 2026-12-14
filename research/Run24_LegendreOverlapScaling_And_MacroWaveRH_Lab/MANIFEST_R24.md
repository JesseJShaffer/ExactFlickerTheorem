# Run 24 reproduction manifest

The [producer](probe_r24_legendre_overlap_scaling_macro_wave.py) writes the [numerical receipt](receipt_r24_legendre_overlap_scaling_macro_wave.json) and the [findings](findings_r24_legendre_overlap_scaling_macro_wave.md). These files and this manifest comprise the Tier C lab.

## Reproduction

Run from the ExactFlickerTheorem checkout. The interpreter runs with bytecode writing disabled. Wall time and process memory are measured outside the receipt.

```bash
lab=research/Run24_LegendreOverlapScaling_And_MacroWaveRH_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
for trial in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e sec %M KiB' "$py" -B "$lab/probe_r24_legendre_overlap_scaling_macro_wave.py" || exit 1
  sha256sum "$lab/receipt_r24_legendre_overlap_scaling_macro_wave.json" "$lab/findings_r24_legendre_overlap_scaling_macro_wave.md"
done
"$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

## Evidence and scope

- The first SHA-256 seal covers all section A model outputs, capacities, exact overlap classes, control forecast at N=14,400, safety scores and crossover estimates. It precedes physical shell enumeration and reading all four numerical archives. The producer reconstructs head counts from the factorial-coset prefix and earlier cofactor clips. It verifies the seal again after physical and historical replay. On the 388-shell grid, every ordered triprime factor is at most its target shell index N. The earlier cofactor *addresses* used for division pulses may exceed N. Only the prime alphabet is N-capped.
- The receipt stores each shell’s source slice, its packed earlier counts, and six-column LPF records ordered as p, prime cofactor, cube, p²r, pr² and pqr distinct. For each ordered rail the last five counts appear separately. The physical destination replay compares every source row with the forecast. Independent factorization at N=14,400 and 161,604 checks all LPF columns against directed cofactor ranks and the actual shell.
- Wheels are computed from their full unit cycles. The selected state carries an address, rung, slot and cofactor. Initial head debits are disjoint first-owner events. A raw source incidence may count a composite more than once. The prospective credit removes exactly the duplicate incidences. The small-window rough-cofactor cap is backed by exhaustive checks through width 14,999 and an application of the published omitted-residue inequality above that threshold. The universal source bound and the conditional continuum prediction have different hypotheses. The findings give both.
- The uncalibrated overlap, R1 and discrete semiprime models use rational Euler products, harmonic sums and the prime rank at N. The continuous Buchstab comparison, Euler calibration diagnostic and asymptotic comparison also use enclosed logarithms and Euler’s constant. Independent exact Fraction controls include complete auxiliary rational overlaps and separate rational checks of every numerator term for N=4,000.
- Macro increments are physical prefix differences on complete waves. The receipt stores signed increments, squarefree support and exact rational squared maxima, lags and cross-correlations. For the auxiliary m=11 control, A=3,600 fits zero complete waves. Its recorded peak across the available boundaries and its clipped gross budgets are still tested. The macro replay uses the first-owner square cutoff, all fourteen Exact Species, four mod-12 unit rails with an exceptional channel, factorial wave and source shear, the 15-M5 factor-pair identity and the additive two-limb KFlexp root extraction. The physical even lift belongs to the conductor-three channel. The principal macro series uses the odd Möbius measure.
- The original Run 16B moment boxes are inputs to the polynomial certificates. The new degree-eight certificates use a common dyadic denominator, exact sign changes and independent evaluations over the original boxes. Run 24 rechecks the prior degree-five through degree-seven boxes and the degree-three/four counts attested in Run 21. The number of cases and the supported finite degrees are explicit.
- Canonical hashes use UTF-8 compact sorted JSON with ASCII escapes and finite numbers. The complete receipt has a terminal newline. Numeric array payloads identify dtype, shape and zlib-compressed base85 bytes. Code-level assertions determine `all_checks_ok`; `results.gates` contains the separate scientific outcomes.

## Kernel and archive custody

The six Lean sources were read from the live kernel and matched to byte-level SHA-256 pins before and after replay. The v2.4.0 designation follows the local closure ledger. The hashes identify the exact inputs, including working-tree sources. The four archives were checked against their full-file SHA-256 pins and their embedded canonical results digests. The receipt records all ten paths and digests in `results.inputs`.

The source mechanisms used here include `lpfOf_mul_lpfCofactor`, `legendre_open_window_zero_squares`, `single_square_shell_exact_partition`, `headAlignedDebit_eq_sum_omegaLe` and `headClear_Ioc_card_le_cyclicCoprimeMax`. The four-factor character comparison uses the disjoint pairing and monotone atom conventions in `CyclotomicDisjointPvenPairingAndHorizonBridge`. Independent assertions regenerated the preceding run’s species/spine census and its two-limb KFlexp wave for 25,767,936 cumulative addresses over seven frontiers.

| Source | SHA-256 |
|---|---|
| Topologies/Domains/PvenDomains.lean | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |
| LimitsAndBounds/LPFownershipRules.lean | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` |
| LegendreClosure/LegendreSingleSquareShellCapstone.lean | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` |
| LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean | `d755afe67dc9cc49b3724bec8586f28045e55800e91c52cf2bc944e2591273dc` |
| Goldbach/Research/PairedContinuation/LegendreHeadAlignedPulseAndPhaseFreeWideBridge.lean | `e2536f47d2095fc0a52b2a49f403e4c2dc9a57ff3955343754b756cb4d7c9646` |
| RiemannHypothesis/Research/CyclotomicDisjointPvenPairingAndHorizonBridge.lean | `bec27240cbe7ca272198507d3e4b71243359ee136fd26d88e82e6f06cf15881d` |
| Run 16B receipt | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` |
| Run 21 receipt | `654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e` |
| Run 22 receipt | `d1f1116f9922e1f38ccc8e6c7ca9a6315517114c55044d8f621753a89b6c2598` |
| Run 23 receipt | `dafb2a62e4e2c58555bbb991df6b5f48207508c0159e094a2b13dfb473ecae21` |

## Binding shell for the next proof target

At N=161,615 and δ=1/4, the physical 19# estimate with exact credit has its largest deficit. The sealed head count is 30,022, the overlap credit is 3,637 and the narrow debit is 8,298. The 934 wide source windows have total cyclic capacity 27,576. This gives the certified lower estimate 30,022−8,298−27,576+3,637 = −2,215. Their true wide debit is 11,986. The forecast and physical prime count both equal 13,375.

Recovering **2,216** of the 15,590 excess cyclic-capacity units would certify this shell. The 89 wide sources q<1,000 account for 4,200 of those units, the 135 sources 1,000≤q<2,000 for 3,437, the 247 sources 2,000≤q<4,000 for 3,676, and the final 463 for 4,277. These four sums can be recovered from the packed `sources`, `counts[].source_hits`, and physical width caps in `A_pre`. This supplies a test case for a joint physical-phase estimate before attempting a uniform theorem.

## Execution record

The environment used CPython 3.12.3 and NumPy 2.5.4. A syntax-tree check of the Run 24 producer found zero power operators, power-function calls, complex constants, complex constructors or gcd calls. The reproduction driver also rehashed the canonical results and nested prospective seal from the JSON read back from disk.

| Fresh sequential execution | Wall seconds | Peak RSS, KiB | Receipt bytes |
|---:|---:|---:|---:|
| 1 | 76.96 | 1,042,508 | 2,899,342 |
| 2 | 77.78 | 1,041,440 | 2,899,342 |

The driver compared the two complete receipts and the two findings files byte for byte. Both pairs matched. The final official EFT audit returned `passed: true` and `violation_count: 0` for one Python file and one numerical receipt. The separate scientific register contains 43 positive and 30 guard outcomes.

| Object | SHA-256 |
|---|---|
| Prospective section A seal | `fc943871a8be5e3cc72153db6d849f5a68a95f28ba27e88997070d502271d7c1` |
| Canonical results | `066d0aa0c5942e1af5c92a90b245d449e3d4a0f519f6a7d064a325b5144b7dac` |
| Complete receipt | `665714080f4283b6aab02a8bff17fd07421c5ea341227d4e5359e7b035d7bd13` |
| Producer | `909d73019778df305e25e0688e56bde2205f3a1ebdf404b6c3f50fe095abb96d` |
| Findings | `26f679eaba77047a5a486f504cf9b7aa0e39fc010ea7d087cb13d5819458dd2b` |
