# R013 Native Lean Handoff — Two disjoint physical credits

**Status:** Mathematics and bounded audits checked; new Lean source **not compiled**. Preserve native V70/V71 accepted modules; install nothing until host gate.

## Immutable parent

R012 registry SHA-256: `9cb844a815a402d5977f666042507ba8eb617c68fd7c5ff37626a17369eec109`. Existing 339 theorem entries and 70 sources may not be modified. R013 appends 27 records and two independently audited source records. The parent ZIP/registry are included in reproducibility evidence.

## Mathematically exact theorem chain

Fix E=2M≥6, 1≤L≤M−1, z≥2. Restrict x to odd integers 3≤x≤M, preserve proper-prime self exceptions, and use the clipped H3/H5 `w_L(x)` from exact admissible window starts.

- `A_L`: lower-composite endpoints x with unique least proper prime p>z.
- `A_U`: upper-composite endpoints E−x with unique least proper prime q>z.
- `T_z`: no proper paired prime divisor ≤z. All actual Goldbach witnesses are in T_z.
- `C=A_L∩A_U⊆T_z`: simultaneous composite-first-owner rows.
- `F=(A_L∪A_U)\\T_z`: eligible large-owner rows made irrelevant by an opposing early Prefix owner. This is disjoint from C.
- `C_K` has both first owners ≤K; `F_K` has the unique eligible owner ≤K. Catalogs grow with K.

The signed credit identity is `SuccessWeight=Reserve−Ucofactor+w(C)+w(F)`. The **partial** theorem is `B13=Reserve−Ucofactor+w(C_K)+w(F_K)≤SuccessWeight`; `B13>0` gives a prime pair. This inequality uses finite divisibility and weighted set conservation. Treat the all-owner equality as accounting, NOT independent global strict positivity.

## Native integration order

1. Import exact native `LPFSlidingCoverageExact`, `LPFSlidingCoverageWeights`, `LPFSlidingCoverageReserve`, `LPFSlidingCoverageEarlierPrimePeriod`, `LPFSlidingCoverageEarlierPrimeInterval`, `LPFSlidingCoverageStageLoss`, `LPFSlidingOverlapBound`, and `LPFSlidingPlacementAggregate`; use the actual paths in the current Lake workspace, not guessed module names.
2. Compile Mathlib-only R013 definitions as a separate added module, prove unique LPF p for n=p*t≥p² and earlier-prime-free cofactors; handle endpoint=prime with **proper** factor p<n.
3. Prove `A_L∩A_U⊆T_z`, the cross/exit disjointness, and weighted sum/additivity with ℤ or ℝ signed arithmetic (no `Nat` truncated minus). Disjoint owner-pair catalogs must follow from first-owner uniqueness, not label choice.
4. Prove the true lower x ↔ native offset `R=M−x` and `weight(M,L,x) = slidingStartCoverageMultiplicity M L R`, retaining 2≤M, 1≤L≤M−1, and the exact H5 four-way boundary clipping.
5. Connect the no-proper-owner condition to actual `slidingCoverageReserve` / H4 first-owner stage-loss definitions. Do not identify the raw H6 CRT count with a genuine first-owner cell without the H6 semantic correction.
6. Prove the partial-credit lower bound and strict-to-witness theorem using H5 weighted-success double counting; retain `E=4` separately in the canonical V71 C9 countercase API.
7. For each CRT labeled cell on the odd index x=x0+2i, the period is lcm(p,q). Distinct odd primes give pq; for p=q, the cell is empty unless p|E. Add endpoint thresholds p²/q² and earlier-owner filters. Apply H3 full blocks and phase-specific terminal moments, then exact clipped weights; this is where independent *lower* bounds on partial credits belong.
8. Native C12 boundary/prime recovery and C13 J must be mapped only using their original guarded predicates. C13 ProofFix1 was **source prepared but not host accepted** in the inspected daily LedgerLog; do not assume equivalence with all arithmetic C sites.
9. Run staged host compilation and dependency/audit consumers under the established limits (≤570 seconds; two Lean threads; ≤7.5 GiB process-group PSS; leave ≥1 GiB reserve). Print exact inherited axiom rosters and require only `propext`, `Classical.choice`, `Quot.sound`. Preserve all accepted parent source hashes and do not install unaccepted staged modules.

## Bounded and negative evidence

Primary 60,825 certificate configurations; 24,086 new positive versus R012; 48,310 monotonicity comparisons; 4,540 CRT phase checks. Independent 1,005 trial-factorization configurations. At E=500,z=5,L=1,K=7 the bound improves from −7 to +1 due to eight Prefix-exit credits. Other bounded parameter choices remain nonpositive: there is **no proved universal K(E),z(E),L(E)** yet.

## Open noncircular closure theorem

Provide an independently proved analytic lower bound on restricted `w(C_K)+w(F_K)` (or an independent upper bound on remaining tail), sufficient to show `B13(E,L(E),z(E),K(E))≥1` above explicit N0, without using witness positivity or all-owner exactness. Certify the finite region below N0 separately.
