# 5UP Track F — ES12C continuation, 2026-10-08

## Outcome and accepted starting point

ES12C continuation now has an exact wheel-support normalization, a bounded
source-square frontier, and extended finite evidence. ES12A and ES12B remain
the accepted formal checkpoint. The new cumulative ES12C2 source awaits Lean
compilation, with 314 selected foundation reports expected.

The retrieved decisions from **Exact Goldbach Decomposition** and **Continue
Goldbach Decomposition** establish the exact-species objective: fill the
physical radius space by disjoint canonical endpoint species, then force a
gap in its non-PP occupation. The current source files are authoritative for
declaration names and implementation. Conversation retrieval supplied
continuity; it did not provide complete verbatim transcripts.

| Stage | Status | Selected foundation reports |
| --- | --- | ---: |
| ES3–ES11 and ES12A, cumulative source | Accepted | 294 |
| ES12B capacity bridge and import | Accepted | 298 cumulative |
| ES12C1 overlap/factor/transfer certificates | Draft included here; compilation pending | 8 additions |
| ES12C2 support normalization and square frontier | Draft; compilation pending | 8 additions |
| Universal ES12C capacity construction | Follow-up theorem target | — |

The earlier modules are already in the cumulative ES12A file and its
dependencies. The Oct8 upload contains ES12A, ES12B and `FiberSpaceTrackF`;
no ES12C source is present in its listed ExactSpecies folder.

## Reviewed source material

- [FiberSpace-Oct8_Combined_v3](https://drive.google.com/drive/folders/1os2YDiEJzqCjKr3SAk6gCu-04fmA5Tbc).
- [LedgerLog](https://drive.google.com/drive/folders/194otbZVLR-zVlTP-2J_nkOppyE1_NPkU).
- [ForReview](https://drive.google.com/drive/folders/1-zr_6pNjyFi43r82VfuStlxrohSfE4WD).
- [ES12A accepted checkpoint](https://drive.google.com/file/d/1fc8umx9x8ddQn-ptWfhdqyYkoJXLhvW6/view).
- [ES12B/import accepted checkpoint](https://drive.google.com/file/d/1Qxu3X_YzIjjVpGboO5gAdc1Fkl1gFT-y/view).
- [Exact arithmetic species Lean path](https://drive.google.com/file/d/1V2_xl0eJcvtQqzNEHbo01iRZ4PQQ1S1M/view).
- [ForReview master reference](https://drive.google.com/file/d/1DmXsVjNW4zCXhLUtGm_LwQE_gw-5ttii/view).
- ForReview master idea ledger, read with its full returned JSON content;
  priorities retained: signed first-owner discrepancy, exact physical
  intervals, finite PrefixMask remainders, and rail/shell capacity.

The current upload's three configuration files, four imported Track F source
files, and seventeen arithmetic prerequisite files were read. Every previously
recorded hash matches; three newly used prerequisite files were added to the
review manifest. `KERNEL_SOURCE_REVIEW.json` records the exact coverage. This
is a targeted prerequisite review, not a full-kernel build or inventory.

Toolchain: `leanprover/lean4:v4.35.0-rc3`. Lake hash:
`26a589007896323cba55d082fd92815af126f831c7a81ddf85b951b2606301b9`.

## Exact domain and arithmetic contracts

For E=2M, the formal species branch retains the oriented physical endpoints
L=M-R and U=M+R. Its canonical Geometric Procession state is X=n,
Y=LPF(n), Z=n/Y, W=2(Y+Z), with full native exponent profiles.

The capacity adapter uses the accepted prime-lower-source domain p in [2,M].
The prime diagonal is retained. At M>=3, this domain contains the lower source
of every unordered Goldbach pair. Cube-safe fresh complements have ordered
prime factors q<=r, q>N, and 2M=p+q*r.

The cube cutoff in the experiments is N=max(2,floor_cuberoot(2M)); it satisfies
2M<(N+1)^3. D is a separate counting cutoff, and B is the proper-factor
witness horizon. Residue offsets 105 and 1155 are midpoint differences,
preserving even-target residues modulo 210 and 2310. They are not factorial
WaveSet indices.

Both shared-support and disjoint-support endpoint configurations remain in
the exact partition. ES12A's equal-depth cancellation case is preserved;
no assumption that local shared-prime compatibility supplies a global gap is
used by this continuation.

## New arithmetic reduction

Write W_N,D,r for the kernel's finite wheel multipliers, F_N,D,r,S for its
retained multipliers after proper-factor witnesses, and P_N for all primes
through N. For M>=3 and D<=N,

    P_N subset S  implies  F_N,D,r,S = F_N,N,r,S.

This equality is valid before the cube specialization. A proper factor
through N absorbs the missing wheel tests on q and p. Source equality p=s
is retained, as required for small prime sources.

In the cube window with N>=2, q in W_N,N,r is prime. Therefore proper-factor
exclusions on q are empty for every witness set S. The active exclusion
predicate is solely a proper factor of p=2M-q*r.

The existing `composite_clear_source_semiprime` theorem then gives p=a*b
for every retained composite source, with ordered primes N<a<=b. If S
contains every prime through B, retention also forces B<a. Thus

    (B+1)^2 <= p <= M.

These are exact normalization and activation statements. They identify
the population whose count must be controlled by the next capacity estimate.

The eight new theorem names, in `FiveUP.UnitModular.TrackC`, are:

1. `factor_retained_eq_at_full_cutoff`
2. `factor_stage_cost_eq_at_full_cutoff`
3. `factor_capacity_eq_at_full_cutoff`
4. `wheel_cofactor_has_no_proper_factor_at_cube_cutoff`
5. `factor_cofactor_excluded_empty_at_cube_cutoff`
6. `factor_retained_eq_source_only_filter_at_cube_cutoff`
7. `retained_composite_source_semiprime_above_witness_cutoff`
8. `retained_composite_source_square_frontier`

## Extended finite evidence

The exhaustive run covers M=3..20000, equivalently even targets E=6..40000.
It completed 199,980 capacity cases and 98,716 signed transfer cases with
zero validation failures. Elapsed time was 322.898 seconds; peak process RSS
was 1,328,328,704 bytes. All full-cutoff and bounded-witness policies had
positive margins in the tested range; minimum margin was one.

| Policy | Positive cases / total | Minimum margin |
| --- | ---: | ---: |
| D=N, no additional witnesses | 19998 / 19998 | 1 |
| D=N, witnesses through first prime above N | 19998 / 19998 | 1 |
| D=5 clipped at N, witnesses through first prime above N | 19998 / 19998 | 1 |
| D=5 clipped at N, no additional witnesses | 13431 / 19998 | -193 |

The first nonpositive fixed-wheel margin is at M=8644, E=17288, N=25:

| Population or estimate | Count |
| --- | ---: |
| Actual base-safe prime sources | 222 |
| Actual fresh-tail sources | 80 |
| Goldbach sources, diagnostic | 142 |
| D=5 raw capped envelope | 224 |
| Envelope with prime witnesses through 29 | 98 |
| Effective factor credit | 126 |
| Margin after bounded factor credit | 124 |

This case supplies a concrete regression for support expansion. It also
explains why varying D with B>=N adds duplicate arithmetic populations:
the support normalization makes their retained capacities equal.

There were 36,826 transfers with negative candidate change and 1,378 that
did not pass the rise-only condition. The signed rise-and-fall balance held
throughout. The 48-to-49 regression remains: candidate change -6, rise 1,
fall 3, old Goldbach count 7, new count 3.

The independent source-slack audit covers 77 structured and seeded targets
through M=2,000,000, with 462 capacity cases and 36 transfers. It completed
in 45.419 seconds, with peak RSS 123,416,576 bytes and zero validation
failures. Its high range is sampled. All six policies had positive margins.

The retained capped slack splits exactly into nonresonant mixed-semiprime
sources, nonresonant square sources, and resonant phantom slots. Raw
resonant composite entries are recorded separately from capped slack.

| M | N | Witness B | Base-safe | Capacity | Margin | Residual slack |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1000000 | 125 | 0 | 16020 | 9175 | 6845 | 2875 |
| 1000000 | 125 | 127 | 16020 | 9100 | 6920 | 2800 |
| 1000000 | 125 | 250 | 16020 | 7908 | 8112 | 1608 |
| 2000000 | 158 | 0 | 28779 | 16482 | 12297 | 5333 |
| 2000000 | 158 | 163 | 28779 | 16376 | 12403 | 5227 |
| 2000000 | 158 | 316 | 28779 | 14280 | 14499 | 3131 |

At M=1,000,000 and B=127, the residual slack is 2,778 mixed-semiprime sources
plus 22 square sources, with zero resonant phantom slots. This gives a
specific exact decomposition for the next bound.

The square-root witness policy has zero residual slack and is retained as
a complete source-classification control. The bounded policies are the
separate research estimates.

## Research goals and promotion conditions

1. **Formal acceptance.** Run the cumulative ES12C2 gate. Acceptance requires
   exit zero, all 314 declarations in exact order, approved foundations only,
   clean compiler/error scans, and unchanged reviewed baseline hashes. The
   sixteen ES12C draft lemmas become formal results only after this gate.

2. **Independent population estimates.** Construct a lower estimate L(M,N)
   for the actual base-safe prime population, and an upper estimate U(M,N,B)
   for normalized physical capacity. Use exact wheel-floor/PrefixMask counts,
   physical clipping and source-prime equality corrections. Estimate formulas
   must be defined without a Goldbach count or an assumed occupation gap.

3. **Residual source-square front.** Count the two-semiprime equations
   2M=a*b+q*r with N<q<=r, max(N,B)<a<=b, and p=a*b<=M. Keep mixed sources,
   square sources, and resonance caps explicit. A bound on realized source
   cells or a certified injection may be useful; its size bound must be
   independently derived. The new (B+1)^2 front supplies exact clipping.

4. **Signed transfer.** Derive candidate-change lower bounds, owner-rise
   upper bounds and owner-fall lower bounds from the physical phase/floor
   data. Extend owner support by zero on the union of old/new stages.
   Include square/cube activation and boundary entry/exit. Keep the
   48-to-49 control and negative candidate changes in every promotion audit.

5. **Extended experiments.** Prioritize low positive margins, values near
   the first fixed-wheel loss, structured residue families, and larger
   deterministic samples. Deduplicate D policies absorbed by the witness
   support. Keep exact first-incidence overlaps separate from distinct
   owner counts. Promote a candidate estimate only after its hypotheses
   are independently justified; a complete-horizon equality is a control,
   while a bounded policy requires its own size estimate.

6. **Universal construction.** Prove, from the preceding arithmetic bounds,
   that for every M>=3 there exist N,L,U with

       L <= card(baseSafeSources M N),
       card(freshTailBlocked M N) <= U, and U < L.

   Pass those constructed certificates to accepted
   `goldbach_forall_of_uniform_baseSafe_capacity`. Even targets below six
   remain outside this continuation's requested domain. Twin Prime closure
   has its separate channel and theorem goal.

## Validation and reproducibility

Twenty-four standard-library controls passed, including independent trial
division, a divisor-set capacity oracle, arbitrary extra witness divisors,
source equality, square and resonant branches, cube-cutoff necessity, and
foundation-report rejection controls. The new source passed the forbidden
proof-token scan. Preflight using the actual reviewed Oct8 prerequisite
bytes returned zero errors.

No local Lean/Lake executable was available. The package therefore records
compiler status as pending and provides an executable user-kernel gate.
The finite runs guide the universal theorem construction; their scope is
recorded separately from compiler acceptance.
