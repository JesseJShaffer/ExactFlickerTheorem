# R012 Lean Handoff — Clipped Earlier-Prime Cofactor Tail and Phase First Moment

## Source/custody
- Immutable parent R011 JSON SHA-256: `9a13ba330493262d06000f5840bdcd696e1f4b8d24169511738d9ee780d8250f`.
- H3 static review: exact earlier-prime interval P-block plus terminal remainder, clipped `slidingStartCoverageMultiplicity_eq`; check the original source, not just handoff.
- H4 static review: `slidingCoverageReserve_eq_survivor_weight`, `slidingCoverageReserve_eq_tail_add_success`, first-owner stage loss and conditional square-tail consumer. H4 is source-reviewed; not newly compiled here.
- H5 static review: `LPFSlidingCoverageWeights.lean` proves four-way exact clipped coverage weight and window-success weighted double-count. H6 static review: `LPFSlidingRawResidueBound.lean` counts raw shifted residues, with independent genuine overlap/endpoint corrections; do **not** confuse these with R012 first-owner cofactor caps. Final KernelReview source review H6: 293/541 paths, TrackA 136/145.
- V71 C12 staged host accepted. C13 ProofFix1 only source prepared in last-checked LedgerLog. Neither is installed as an R012 consequence.

## Native mathematical identities for the developer
For `E=2M≥6`, odd lower source `x∈[3,M]`, `1≤L≤M−1`, and cutoff z:

1. `w_L(x)=#{a∈Icc 2 (M+1−L) : a≤x<a+L}`, or equivalently `max(0,min(x,M+1−L)−max(2,x+1−L)+1)`.
2. `T_z={x: ∀ odd prime q≤z, ¬(q<x ∧ q∣x), ¬(q<E−x ∧ q∣E−x)}`. Prime-self correction is mandatory.
3. Distinct first paired-prime owners `p>z` partition the blocked `T_z` sites, with source weights `w_L(x)`, yielding `reserve_z = trueTailFirstLoss_z + successfulWeightedCoverage`.
4. For a genuine first owner p and endpoint `n=p*t` (t odd≥p), all earlier odd primes `q<p` fail to divide t. Lower multipliers are `[p, floor(M/p)]`; upper multipliers `[max(p,ceil(M/p)), floor((2M−3)/p)]`. Odd parity applies. Each maps injectively to a lower-coordinate x on its respective side; **two sides are not mutually disjoint**.
5. Define the weighted cofactor cap as the sum of both mapped-side counts, filtered by earlier-prime-free cofactor. Prove `trueTailFirstLoss_z ≤ cofactorTailUpper`. Therefore `cofactorTailUpper<reserve_z` is sufficient for positive Goldbach witness coverage.
6. `P_p=∏ odd prime q<p q` (P=1 for p=3). For `t_i=t0+2i` let `u_i=1_{gcd(t_i,P_p)=1}`. If `n=QP+R`, then `Σ_{i<n}u_i=Q*C+C_R` and `Σ_{i<n}i*u_i=P*C*Q(Q−1)/2+Q*S+QP*C_R+S_R`. The first-moment block sum S is **phase dependent**, even when C is phase invariant.
7. On any affine subinterval of `w_L(x_i)=a+b*i`, weighted sum equals `a·count+b·firstMoment`. Split at all clipped slope changes and handle empty intervals. If P>n, evaluate only n physical terms; never expand the unphysical period.

## Host developer proof order
- Compile standalone definitions first under actual Mathlib version: `5UP_R012_ClippedCofactor_FirstMoment_Adapter_Draft.lean`; resolve notation errors without changing the existing library. Do not claim this stage compiled until host receipt.
- Prove `Finset` phase periodicity and quotient/moment count with a clean natural number and integer-weight API. Natural affine weights may have negative slopes; cast to ℤ before subtraction.
- Prove H3 reflected offset ↔ odd lower coordinate and exact w_L equality. Carefully retain `x≤M`, `3≤x`, `1≤L≤M−1`, `2≤a≤M+1−L`.
- Prove full-native H4 prefix reserve equality, first-owner loss decomposition, and sum-cap bound. The draft is **not** a standalone proof of native equality.
- Connect the strict independent cofactor certificate to `0<(goldbachSet M).card` and the V71 C9 even-target countercase API.
- Run project-owned `lake env lean`, `#print axioms` on new theorems, accepted downstream consumer; require only `propext`, `Classical.choice`, `Quot.sound`. Two threads, ≤570 seconds, ≤7.5 GiB PSS, ≥1GiB host reserve. No installed source modification without separate acceptance.

## Verification boundary
Primary finite tests cover E=6..724, several widths and z∈{2,3,5,7,11}; independent trial division covers a separate 1,100 configurations. This proves **none** of `∀M, cofactorTailUpper<reserve` or a universal Goldbach theorem. Counterexample to fixed choice: E=500, z=5, L=1, reserve 34, cap 41, margin −7, despite 13 actual pairs.

## Remaining mathematical questions
- Prove a uniform strict inequality for an explicitly constructive z(M), L(M), perhaps after disjoint owner-side overlap corrections from R009–R011. Do not use the true Goldbach count in parameter selection.
- Complete native H2/H3/H4 physical register map and V71 C12/C13 typed guards.
- Preserve original A0–A7 and six-gap obligations; do not substitute an R012 cap for C13 composite-source credit.
