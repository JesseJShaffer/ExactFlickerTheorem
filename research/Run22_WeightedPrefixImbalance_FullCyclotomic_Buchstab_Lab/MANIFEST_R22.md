# Run 22 reproduction manifest

The workbench contains the [producer](probe_r22_weighted_prefix_imbalance_buchstab.py), [receipt](receipt_r22_weighted_prefix_imbalance_buchstab.json), [findings](findings_r22_weighted_prefix_imbalance_buchstab.md), and this manifest. The character and shell results are finite Tier (C) certificates. The address, rank, Abel-sum and inclusion–exclusion identities have the domains stated in the findings.

## Reproduction

From the ExactFlickerTheorem root, use Python 3.12.3 and NumPy 2.5.4. The underlying Run 18–21 physical producers must be present at their existing relative paths. This run fingerprints six kernel source blobs from commit `971b2f96fe67ce58cfeb149c79ec7396445279a7` and four sealed numerical inputs. Source hashes in the receipt refer to these pinned blobs. The historical Run 18 numerical receipt is outside this run's input list.

```bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
lab=research/Run22_WeightedPrefixImbalance_FullCyclotomic_Buchstab_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
for run in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e seconds, %M KiB' "$py" -B "$lab/probe_r22_weighted_prefix_imbalance_buchstab.py" || exit 1
  sha256sum "$lab/receipt_r22_weighted_prefix_imbalance_buchstab.json"
done
"$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

## Receipt format

- `A_rows` gives all mathematical gates on outward rational bounds. In `ticks` the three integers are optimal snapped cost, number of matched pairs, and number of supported addresses. Multiplying by the row's rational tick converts weight units to physical units. `finite` encloses the continuous derivative-weight cost. Each standalone `upper` includes the full tail. Use the two finite parts and a single tail to combine parity projections. The canonical signed waveform's four columns are the outward endpoints of the signed physical atom and the signed Taylor remainder. Its integer denominator is two to the reported bit count.
- `A2` within each selected row records the coarse and fine disjoint owner sums, the joint large-owner cost and three anchor decompositions. The first two wave ticks are gross costs. The last two are additive signed contributions. Drift entries carry positive and negative event counts, net drift, path minimum and maximum, drift at the joint excursion peak, and signed weighted attribution.
- `A_sextics` gives exact input boxes and each bracket as two integer numerators over the common positive denominator D. It also gives the root's multiplicity and two upper bounds on midpoint residuals over R. Cached moment indices 0–16 are used unchanged.
- `B_pre` contains the prospective seal input. Its sorted prime source list and half-open source slices identify every source. Each shell's packed little-endian three-column matrix gives incidence count and lower/upper Buchstab ratio in units of 2⁻²⁴. Use Python base85 decoding, zlib decompression and the stored dtype and shape. For each owner band the five columns are the observed incidence count, Mertens center lower/upper in ticks, and Buchstab center lower/upper in ticks. The physical cofactor sequence uses the exact clipped quotient interval. For the cyclic caps its largest possible length is the ceiling of 2N/q. The hybrid vector gives the source cutoff, number of wide sources, narrow physical count, 13# and 17# wide caps, then 13# and 17# narrow caps.
- `B_post` counts distinct prime labels at each physical address. For a head-clear triprime with three distinct factors, each pair of factors has product at least (z+1)²≥N+1. A third factor ≥N+1 would force the number to reach the excluded upper square. Consequently every prime factor of a head-clear triprime is active. If b counts repeated noncubes and c counts squarefree triprimes, the overlap counts are O₂=b+3c and O₃=c. Their difference supplies the exact credit b+2c. The JSON also contains the zero-, one-, two- and three-label histograms and a sample physical (n,F,t,slot,q,u) for each populated shell.
- `all_checks_ok` records program invariants and certificate checks. `results.gates` records each scientific hypothesis and its observed truth value. Time measurements live in the manifest so they do not affect numerical hashes.

## Independent controls

1. At the extra frontier m=11, independent factorization and unsnapped rational weights reproduced all four sign supports, all 12 whole/odd/even enclosures, both normalized excursion maxima per character, and the macro and micro costs on all three charts. The support sizes were 3,457, 2,305, 2,593 and 1,729 in the listed character order.
2. Independent CRT lifting of ordered reduced residues reproduced the cyclic maxima for both periods at all 471 widths used and at three multi-period controls per period. At width 791 the caps were 156 and 150 respectively. Of the 1,507,141 physical owner intervals, 697,926 had the ceiling width and 809,215 had one fewer address.
3. Rational-series enclosures for all input logarithms and for exp(γ) were checked against independent enclosures. For u>3 the prospective code integrates the defining delay equation with explicit one-sided bounds. The B1 correction is a tested finite centering model. The B2 hybrid certificates use the integer periodic caps and exact narrow-band counts.
4. After sealing all 388 prospective rows, the W3 physical replay checked each aligned source count, ownership and shell identity. The 372 historical shells also matched their archived prime counts, head counts and triprime ledgers. The two χ₋₄ calibration frontiers use independent blockwise Abel sums and rank-pair costs.


## Pinned inputs

| Path from the kernel root | SHA-256 of blob or receipt | Archived results SHA-256 |
|---|---|---|
| `Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean` | `bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6` |  |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` |  |
| `LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean` | `d755afe67dc9cc49b3724bec8586f28045e55800e91c52cf2bc944e2591273dc` |  |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` |  |
| `RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean` | `e528df06629fe7314de802caefedced62704b4bff40a113cda5a38d87676316b` |  |
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |  |
| `research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json` | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` | `1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0` |
| `research/Run19_RH_GRH_ERH_FullBarrage_Lab/receipt_r19_rh_grh_erh_full_barrage.json` | `af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b` | `16b84c56f99a5bdd5a337ba0bf4ade670fd21352b61ab7eadb5735a59b4a97a7` |
| `research/Run20_Legendre_Prospective_And_RH_DisjointPven_Lab/receipt_r20_legendre_prospective_rh_pven.json` | `09af88ad3d6a36d67b169f6d1c12e86ce036232dc9407d1ca397144cd6479997` | `626b3e20dac8287efc7463ac19763eb771a84455e4a9e64425ad6a95245de864` |
| `research/Run21_RH_GRH_OptimalHorizon_And_Legendre_HeadAligned_Lab/receipt_r21_rh_horizon_legendre_head_aligned.json` | `654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e` | `1c3397ce5796939a960a59b4c26cd77dc2895b9698d4b2508e9177d1e57a1eaf` |

## Principal and cofactor transfer

For positive integer t let O(t) sum μ over odd addresses through t. Then M(t)=O(t)−O(⌊t/2⌋). This follows from the bijection between even squarefree addresses 2b and odd squarefree cofactors b, with μ(2b)=−μ(b). For μχ₋₃ the even contribution has a plus sign. Subtracting the same identity at V gives the exact prefix increments used in A1. At m=64 the principal budget with independent odd and even matching is 0.0230261, including the common tail. The coarse owner-by-owner budget on A=900 is 1.9615193. This singles out cancellation between odd prime and odd composite owner layers as a candidate for a scale-uniform estimate. The column C_eff in the findings uses only the finite optimum. All certification comparisons include the separate tail.

The whole-grid overlap counts were O₂=570,234 and O₃=189,319. The 191,597 triprimes split into one cube, 2,277 repeated noncubes and 189,319 squarefree triprimes. The net credit of 380,915 exactly repaired the incidence overcount. Direct set union left 1,370,438 prime addresses across the 388 shells.

A separate receipt reader checked all 198 original Jensen coefficient boxes at both bracket endpoints and their midpoints with exact rational interval Horner arithmetic, independently of the three-band evaluator. It also checked all 28 strict 0.10 comparisons with exact fourth powers, decoded the 1,507,141 directed source intervals, and verified each physical inclusion–exclusion identity and both canonical SHA-256 seals. An independent numerical validation found all 1,507,141 source densities within their directed intervals, including separate 60-digit quadrature for the 52 values above u=3.

## Recorded executions

| Final fresh run | Elapsed seconds | Maximum resident KiB | Receipt bytes |
|---|---:|---:|---:|
| 1 | 75.25 | 1,026,668 | 12,718,574 |
| 2 | 75.69 | 1,026,488 | 12,718,574 |

Both executions included m=112 and the seven shell blocks. The numerical receipt and findings were each byte-identical between these runs. The EFT research audit passed with zero violations. The source passes the syntax check for exponentiation and imaginary literals.

| Object | SHA-256 |
|---|---|
| Full receipt file, including final newline | `d1f1116f9922e1f38ccc8e6c7ca9a6315517114c55044d8f621753a89b6c2598` |
| Canonical results JSON, sorted compact keys | `97c925df297551d4f8d6d5469b5bbe71f51cc60c6932798bd0b592ff9060d9dc` |
| Prospective shell data sealed before W3 | `43b4c2a628f2a7a9bdb2b4ded311b615d3f6b3002764a85981d48356d5bea16a` |
| Generated findings | `4704f3365efa4b5fdc65254717dd74965f7dbbcf6e86d67c20a10e66a1f95fa6` |
| Final producer | `f7ae8ed41790225bd9890625542297c16be89643911828aa91a02d3b225315f0` |
