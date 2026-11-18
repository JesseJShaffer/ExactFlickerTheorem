# R014 Lean handoff — physical clipped CRT first-owner credit floors

**Status:** mathematical derivation and independent bounded Python audits complete; attached `5UP_R014_CRT_OwnerCredit_Adapter_Draft.lean` is an uncompiled **definitions-only** staging module. Do not install into the main chain without host verification. The R013 registry and all original Drive sources are immutable.

## Native dependency order

1. Import or build beside the actual `LPFSlidingCoverageExact`, `LPFSlidingCoverageWeights`, `LPFSlidingCoverageEarlierPrimeInterval`, `LPFSlidingCoverageEarlierPrimePeriod`, `LPFSlidingCoverageReserve`, `LPFSlidingCoverageStageLoss`, and `LPFSlidingWindow` modules. The current H3–H7 reviews establish source existence, not a new compilation receipt.
2. Establish a subtype/bijection `n ↔ (M−(3+2n))` between physical odd indices and the supported native offsets, with E=4 and prime-2 excluded as already established in R001.
3. Prove `clippedWeight(M,L,n) = slidingStartCoverageMultiplicity M L (M−(3+2n))` under `3+2n≤M` and `1≤L≤M−1`, using H5 `slidingStartCoverageMultiplicity_eq_min_four`; retain 2-sided endpoint clipping.
4. Prove the three integer-affine clipping regions and progression moments in `Int`. For a residue n≡a (mod P), `k0=ceil((lo−a)/P)`, `k1=floor((hi−a)/P)`; cardinal N and first moment Σn are exact. Avoid accidental `Nat` truncated-subtraction behavior in phase boundaries.
5. Prove physical raw pair CRT: for p≠q odd primes one n class mod pq; for p=q class exists only if p|E, period p; lower and upper square guards clip to the actual physical n interval.
6. Define typed earlier prime screens: lower r<p and upper s<q, using genuine first proper owner. An exact small-wheel phase can include p/q-resonant primes; if an earlier prime divides the base period, its forbidden condition is constant and must not be counted as an independent new residue.
7. Count each unscreened earlier-prime violation by exact modular phase and H5 weighted progression sums; the sum of violation weights is an upper bound for the forbidden union, no independence assumption. Then `max(0,wheelWeight−violationUpper)≤weightedFirstOwnerPair`.
8. Inject disjoint ordered first-owner cells into R013 `C_K` (both owners z<p,q≤K) and `F_K` (exactly one z<owner≤K and the other owner≤z). Keep native V71 C13 TailClear/cubic/frontier guards separate; raw CRT cells are not interchangeable with native `J`.
9. Combine `B14≤B13≤weightedGoldbachSuccess`, then strict B14>0 implies positive native Goldbach cardinality through the H4 reserve, H5 window-success double count, and the H7 exact signed-window success consumer. Keep H7 LPFSlidingTailBound radius windows distinct from lower-endpoint windows. The strict inequality must be proved **independently** for any proposed universal cutoff policy; not assumed.
10. Run isolated host `lake env lean` on the exact module source with registered imports, `#print axioms` on newly proved native theorems, module/build logs, SHA-256 source chain and a secondary finite audit. Hold memory below 8 GiB and runs below 570 seconds; do not edit installed V70 or Drive source originals.

## Independently verified arithmetic

Primary: 6,391 configurations, 308 target evens, 122,342 typed owner pair cells, 30,150 exact owner-cell comparisons, 18,720 clipped progression comparisons; 2,462 formerly nonpositive R012 certificates became positive. Secondary: 22,736 directly enumerated weighted CRT pair checks, 628 independently reconstructed full catalogues; 445 resonant equal-owner situations.

At E=500 z=5 K=7 L=1: base −7; CRT C=0 F=8; B14=+1. At E=2000 z=5 K=17 L=1: B14=−6; witness audit 37. The fixed-catalog universal positivity claim is therefore not established.

## Main open theorem (not imported as fact)

Derive explicit z(E),K(E),L(E), E0 and a strict arithmetic bound for **every** even E≥E0 on the CRT-owner floor, including exact incomplete period phases and all excluded earlier-prime tail corrections. Prove the bounded base without hidden witness selection. This is the missing non-circular global step.
