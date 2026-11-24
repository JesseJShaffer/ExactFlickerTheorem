# Codex Gap Placement Batch 1

All three prospective receipts were frozen before the corresponding independent upper-prime audit. Each audit rebuilt the prospective object and matched its bytes before generating an upper-prime mask. All certified inequalities used integer arithmetic or exact rational bounds. Every audit reported zero soundness violations.

The [arithmetic ledger](ARITHMETIC_IDENTITIES_Batch1.md) states the identities for all admissible parameters and the verified finite domains.

## Reproduction and receipts

| Topic and script | Prospective build | Audit rebuild + verification | Artifacts |
|---|---|---|---|
| 1 [Gap and reset](t1_wide_band_bipartite_scaling.py) | 17.185 s | 17.607 s + 5.577 s | [Run](t1_run.json) · [Prospective](t1_prospective.json) · [Audit](t1_audit.json) · [CSV](t1_summary.csv) |
| 2 [Stencil and clock](t2_replay_stencil_and_clock_avoidance.py) | 4.160 s | 4.271 s + 3.547 s | [Run](t2_run.json) · [Prospective](t2_prospective.json) · [Audit](t2_audit.json) · [CSV](t2_summary.csv) |
| 3 [Geometry and Lighthouse](t3_gap_placement_pincer_newton_lighthouse.py) | 36.181 s | 35.820 s + 1.107 s | [Run](t3_run.json) · [Prospective](t3_prospective.json) · [Audit](t3_audit.json) · [CSV](t3_summary.csv) |

Run each script from this directory with `python -B SCRIPT --prospective-only`, then `python -B SCRIPT --audit`. The workspace Python supplied NumPy. Run `python -B summarize_batch.py` after all three audits. The script regenerates the [rail and coupling CSV](batch1_rail_coupling_summary.csv), the [pincer yield audit CSV](t3_yield_audit_summary.csv), and the tables below from the linked receipts.

## Topic 1 · Guarded bands and reset scaling

The band construction takes the largest aligned band at the current right boundary, assigns its clipped portion once, and continues leftward. All adjoining positions and gaps are retained when reading the combined carrier. The sliding field is the proper-square-onset quantity `rough * (1 - a) * (1 - b)`. The independent audit checked 93,749,988 site inequalities and equality of the sliding field at every audited site. The v2 comparison searched widths through 2,048 slots. A dash marks an unresolved cap within that budget.

| X | Carrier | v2 cap | Global cap | Sliding cap = observed |
|---|---|---|---|---|
| 500,000 | odd | 402 | 118 | 114 |
| 500,000 | R+ mod 6 | 654 | 234 | 174 |
| 500,000 | R- mod 6 | 690 | 288 | 246 |
| 500,000 | R1 mod 12 | 1,056 | 504 | 384 |
| 500,000 | R5 mod 12 | 1,764 | 372 | 336 |
| 500,000 | R7 mod 12 | 1,428 | 468 | 324 |
| 500,000 | R11 mod 12 | 1,176 | 420 | 384 |
| 2,000,000 | odd | 872 | 162 | 132 |
| 2,000,000 | R+ mod 6 | 1,422 | 270 | 270 |
| 2,000,000 | R- mod 6 | 1,572 | 330 | 246 |
| 2,000,000 | R1 mod 12 | 3,204 | 612 | 444 |
| 2,000,000 | R5 mod 12 | 2,604 | 576 | 576 |
| 2,000,000 | R7 mod 12 | 3,312 | 552 | 444 |
| 2,000,000 | R11 mod 12 | 3,192 | 480 | 396 |
| 10,000,000 | odd | 3,472 | 218 | 154 |
| 10,000,000 | R+ mod 6 | 7,374 | 414 | 282 |
| 10,000,000 | R- mod 6 | 7,230 | 426 | 318 |
| 10,000,000 | R1 mod 12 | 13,476 | 756 | 720 |
| 10,000,000 | R5 mod 12 | 14,736 | 732 | 576 |
| 10,000,000 | R7 mod 12 | 14,280 | 840 | 540 |
| 10,000,000 | R11 mod 12 | 12,408 | 684 | 540 |
| 50,000,000 | odd | — | 260 | 220 |
| 50,000,000 | R+ mod 6 | — | 594 | 462 |
| 50,000,000 | R- mod 6 | — | 528 | 408 |
| 50,000,000 | R1 mod 12 | — | 1,092 | 780 |
| 50,000,000 | R5 mod 12 | — | 996 | 768 |
| 50,000,000 | R7 mod 12 | — | 1,392 | 792 |
| 50,000,000 | R11 mod 12 | — | 996 | 816 |

Each sliding cap equals the audited maximum at all four scales and all seven carriers. The largest gap between the global and sliding ceilings occurs on R7 at the largest scale. The first-incidence counts below use identical proper-wheel endpoint candidates and sum over width/carrier tests. An interior exclusion proves a prime between the candidate endpoints. Remaining rows still need an endpoint or interior check.

| X | Earlier W30030 candidates | v2 remaining | Global remaining | Sliding remaining | Global active edges / eligible |
|---|---|---|---|---|---|
| 500,000 | 803,071 | 29,348 | 1,658 | 162 | 637 / 1,352 |
| 2,000,000 | 4,212,318 | 350,699 | 4,001 | 396 | 1,686 / 3,474 |
| 10,000,000 | 17,409,146 | 2,966,466 | 13,923 | 716 | 5,834 / 12,369 |
| 50,000,000 | 130,505,336 | 46,129,953 | 40,735 | 1,380 | 17,486 / 41,750 |

The three signed odd fields at the largest scale use 74,999,997 bytes. Topic 1 peaked at 813,796 KiB including per-carrier prefix arrays. The [prospective receipt](t1_prospective.json) retains exact edge incidences, rough counts, and band coordinates.

The reset width is clipped to the actual intersection with its theorem band, then aligned downward to a multiple of 12. The lower bank uses the strict common subclip from A.7. The arithmetic margin equals the independent witness count at all 6,300 targets. The prospective per-target ledger retains all six OMC counts and the chiral witness sum on the same unconditioned odd carrier.

| Anchor | Δ | Physical sliver | Min exact | Min LS2 | Min fourth | Min mod-5 LS2 | Min mod-7 LS2 | Min mod-11 LS2 | Min mod-35 LS2 |
|---|---|---|---|---|---|---|---|---|---|
| 10! | 120 | 70620 | 599 | 313 | 388 | 599 | 599 | 599 | 599 |
| 10! | 720 | 70620 | 557 | -216 | 225 | 396 | 329 | 298 | 557 |
| 10! | 5040 | 70620 | 429 | -2236 | -4 | 82 | -94 | -26 | 361 |
| 11! | 120 | 381252 | 2384 | 1401 | 1597 | 2384 | 2384 | 2384 | 2384 |
| 11! | 720 | 381252 | 2320 | -918 | 971 | 1598 | 1211 | 1318 | 2320 |
| 11! | 5040 | 381252 | 2170 | -10960 | 6 | 481 | -475 | -83 | 1726 |
| 12! | 120 | 1401348 | 6965 | 4230 | 4783 | 6965 | 6965 | 6965 | 6965 |
| 12! | 720 | 1401348 | 6915 | -2999 | 2568 | 4749 | 4311 | 3290 | 6915 |

Fourth-moment and source-phase floors carry the longer resets beyond the whole-family second-moment wall. At Δ=5,040 the 10! unpartitioned fourth-moment minimum is nonpositive. Some mod-7 and mod-11 second-moment floors are at most zero. Mod-5 supplies positive floors on every tested case. Mod-35 includes singleton children at Δ=120 and contains one- or two-target children at Δ=720, so those short-reset floors largely recover resolved lags.

The MK.2 periodic component is computed from the square-free conductors giving at least two hits in a complete clipped residue class. On a stride-12 odd chart such conductors satisfy \(d\le 3(N-1)\). Histograms on the physical lower donor bank provide their exact phase sums, with onset clipping as needed. The remaining signed field is \(B=M-P\).

| Anchor | Δ | Minimum ρ | Maximum ρ | Empirical / complete-ray diagonal range |
|---|---|---|---|---|
| 10! | 120 | -0.9953 | -0.9747 | 0.0357–0.0809 |
| 10! | 720 | -0.9924 | -0.9896 | 0.0493–0.0626 |
| 10! | 5040 | -0.8645 | -0.8396 | 0.0559–0.0580 |
| 11! | 120 | -0.9970 | -0.9812 | 0.0209–0.0562 |
| 11! | 720 | -0.9955 | -0.9947 | 0.0364–0.0426 |
| 11! | 5040 | -0.9320 | -0.9245 | 0.0399–0.0418 |
| 12! | 120 | -0.9970 | -0.9858 | 0.0186–0.0337 |
| 12! | 720 | -0.9967 | -0.9961 | 0.0257–0.0336 |

Signed cancellation is strong on every tested clip and weakens markedly as the lag interval grows to Δ=5,040. The [lag-free diagonal diagnostic](diagonal_model_diagnostics.json) computes the complete-period first-order mean, variance, and its implied floor from source histograms. It is a model benchmark. Shared-phase and clipped signed covariances remain necessary for a certified finite-interval floor.

## Topic 2 · Backward stencils and ordered owner turnover

The independent segmented audit found all 30 maximal records through \(10^9\), including the boundary gap \(2\to3\). The stencil experiment covers the 29 odd-start records plus four supplemental widths (354, 464, 514, 652), whose published starts exceed the cutoff. The catalog provides frozen endpoint metadata. Stencil membership is established by the native guarded square-source exclusion before any upper-arm audit is generated. [Published maximal record catalog](https://t5k.org/notes/GapsTable.html)

All 1,569 in-scope even shifts and 992 supplemental shifts are covered. A size is exact on 17 of the 33 odd-start pools. The other 16 carry an exact lower/upper size bracket with the search budget or pool-size wall exposed. The candidate pool extends to the largest of the four deterministic backward widths, clipped at 3.

| Gap | Starting prime | Proved size lower bound | Constructed size | Stencil span | Min overlap |
|---|---|---|---|---|---|
| 154 | 4,652,353 | 4 | 6 | 324 | 1 |
| 210 | 20,831,323 | 4 | 6 | 732 | 1 |
| 282 | 436,273,009 | 4 | 8 | 18,812 | 1 |
| 354 | 4,302,407,359 | 3 | 8 | 65,412 | 1 |
| 464 | 42,652,618,343 | 3 | 9 | 4,186 | 1 |
| 514 | 304,599,508,537 | 3 | 8 | 267,476 | 1 |
| 652 | 2,614,941,710,599 | 3 | 10 | 27,716 | 1 |

The \(2g\), \(4g\), and \(\lfloor g\ln P\rfloor\) deterministic pools cover every tested odd-start record. The \(\lfloor\sqrt P\rfloor\) pool has a hole at the record of width 8. Diameter, same-rail stride, exact-depth cofactor windows, and required distinct-owner counts are in the per-record receipt. The [bounded smooth-form diagnostics](bounded_smooth_diagnostics.json) enumerate the Størmer/Mahler patterns only through the largest actual stencil footprint and compare them with independent integer factor stripping.

| Anchor | E00 | E02 | E04 | E06 | E08 | E10 | Largest distinct new-owner load |
|---|---|---|---|---|---|---|---|
| 8! | 29 | 12 | 17 | 25 | 12 | 15 | 33 |
| 9! | 218 | 111 | 110 | 226 | 107 | 114 | 98 |
| 10! | 1500 | 758 | 753 | 1506 | 743 | 748 | 279 |
| 11! | 10857 | 5421 | 5377 | 10864 | 5366 | 5389 | 816 |

At the worst lag of each family, the +2/+4/+6/+8/+12 transitions retain carried, released, newly blocked, old owner, and new owner counts. An external prime \(q\ge5\) is coprime to each of these shifts. The audit confirms zero such same-owner returns on every inspected transition. The recorded finite handoff load grows with the donor bank and can use distinct owners. Probes just beyond a reset use the same lower bank and remain below its old upper bitmap ceiling.

| 10! family | Coupling | Tile donors | Coset ceiling before overlap | Joint cap | Residual floor |
|---|---|---|---|---|---|
| E00 | W-+ | 280 | 459 | 232 | 48 |
| E02 | W++ | 139 | 240 | 118 | 21 |
| E04 | W-- | 141 | 230 | 117 | 24 |
| E06 | W-+ | 280 | 427 | 231 | 49 |
| E08 | W++ | 139 | 205 | 112 | 27 |
| E10 | W-- | 141 | 224 | 114 | 27 |

Here the joint cap uses the bipartite debit and the exact finite raw candidate union. The separately constructed LPF assignment attains the cap and respects the same-rail and pair-incidence constraints. This finite equality still requires the complete native source horizon. A scalable distinct-owner threshold remains open.

## Topic 3 · Placements, Newton intervals, and Euclidean fractions

Goldbach uses the six consecutive midpoints at each requested base to cover all six even families. Each of the three wheel catalogs is tested at every requested tile count. Legendre uses all four rails plus the whole shell. The Ptolemy comparisons use integer outward enclosures at scale \(2^{72}\). The diminishing-capacity heap compares exact rational increments and certifies a lower witness cardinality.

| Domain and scale | Nonempty cells | Count-inconclusive | Geometry-union rescues | Gain over oldB |
|---|---|---|---|---|
| Goldbach 100,000 | 8349 | 38 | 14 | 1 |
| Goldbach 500,000 | 8352 | 0 | 0 | 0 |
| Goldbach 1,000,000 | 8352 | 0 | 0 | 0 |
| Legendre 10,000 | 2286 | 315 | 0 | 0 |
| Legendre 50,000 | 2320 | 3 | 0 | 0 |
| Legendre 100,000 | 2320 | 0 | 0 | 0 |

The rescue advantage is concentrated in the lowest Goldbach scale and the finer tiles. Higher scales have few or no count-inconclusive cells on these catalogs, so they offer little evidence for a systematic matched-count placement bias. The [yield audit](t3_yield_audit_summary.csv) retains the certified versus actual totals for every configuration, and the prospective CSV retains the exact matched-count energy ratios and center-of-mass sums.

Across 63 Newton sequences of 100 steps, the longest stable run was 1. The offset controls for step 3 and 105 cover all three centered couplings. On frozen memberships the intrinsic degree-2 and anchored degree-4 differences terminate as predicted. Bernstein positivity certifies individual lag cells, with stable observed domains consisting of single lag cells on these tested clips. Every reported positive lag cell passed the independent upper-arm audit.

For the Lighthouse calculation each pair retains its Euclidean quotient chain, eight mixed-radix digits per schedule, and exact full termination information from the factored reduced denominator. The Kempner depth uses the exact factorial valuation threshold. The harmonic denominator tracks the maximum exponent of the upper endpoint for the prime-conditioned lower bank. Cancellation changes Cayley slopes and circle denominators. The species-separation comparison across all five fraction readouts records these changes explicitly.

| Family | Coupling | Pairs | Reciprocal primorial | Reciprocal squarorial | Primary slope depth disagreements | Prime-pair pole events |
|---|---|---|---|---|---|---|
| E00 | W-+ | 6617 | 6020 | 6550 | 2 | 2357 |
| E02 | W++ | 5394 | 4105 | 5039 | 7 | 968 |
| E04 | W-- | 5394 | 4165 | 5039 | 2 | 1000 |
| E06 | W-+ | 5394 | 4957 | 5335 | 0 | 2004 |
| E08 | W++ | 6787 | 5130 | 6327 | 0 | 1183 |
| E10 | W-- | 6617 | 4995 | 6154 | 5 | 1308 |

The Gaussian mod-q pole relation was checked arithmetically. An audited prime pair has a pole at `{'M': 1000, 'a': 7, 'b': 1993, 'poles': [13, 37]}`, which gives an exact preservation condition for a Stage-1 pole-based filter. The receipt also records a composite with Kempner depth larger than its largest factor `[1014, 5, 2023, 34, 17]` in the order M, a, b, depth, largest factor.

## Lean hardening order

**H1 first.** The physically clipped guarded-band cover remained exact on all seven carriers through 50 million and on every tested factorial-reset target. The principal finite theorem is the stitched cover with its boundary rows.

**H4 next.** Preserve signed periodic/clipped covariance and the per-family phase floors. The wider resets show why a uniform grouped variance argument still needs the clipped term and a positive mean bound.

**H3 stays a finite stencil and source-exclusion route.** The certified covers and zero persistence hold on their stated carriers. Distinct-owner handoffs remain and the larger stencil optima are bracketed.

**H2 stays a placement portfolio.** Its extra rescues are few at the larger tested scales, and the moving catalog breaks at every sampled transition. Further hardening depends on a carrier with measurable multi-step stability.

The verified domains are listed in the arithmetic ledger. The uniform J1 task is a positive floor on each admissible growing-frame family chart.
