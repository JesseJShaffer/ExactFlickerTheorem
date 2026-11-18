# R015 Lean handoff — Earlier-prime CRT union cancellation

**Status:** Mathematical universal finite-carrier inequalities derived and independently tested; **new Lean source staged and NOT COMPILED**. Do not install in the native kernel before the isolated host gate. Preserve all previous source/registry snapshots unchanged.

## 1. Scope and primitive carriers

For even E=2M≥6, odd x=3+2n in [3,M] and 1≤L≤M−1, preserve the H5 exact weight `min(L,M−L,x−1,M−x+1)`. R014 fixes a pair of candidate proper first owners (p,q), the p² and q² square-frontier guards, raw owner CRT progression, and an exactly screened small earlier-prime wheel. R015 acts **only** on the remaining earlier-prime violation event labels `(side,r)` per fixed screened phase. The paired lower and upper endpoint restrictions are not independent.

Write W_s for screened weighted phase mass. Let S1(s), S2(s), S3(s) be sums of weights of all singles, unordered pairs and unordered triples of tail violation events; let D(s) be a sum of pair intersections from a true matching of **event labels** (no label reused). Then

`UnionMass(s) ≤ min(S1(s), S1(s)−S2(s)+S3(s), S1(s)−D(s)) = U(s)`.

All expressions defining U are nonnegative integers because they are sums of sitewise nonnegative coefficients. The corrected cell floor is

`D15(p,q) := Σ_s max(0, W_s−U(s))`.

The R014 floor uses the **whole-cell** positive part, `D14=max(0,Σ_s W_s−Σ_s S1(s))`. Therefore `0≤D14≤D15≤actual first-owner pair weight`. Unique ordered first owners make different pair cells disjoint, permitting typed cross/Prefix-exit catalogue floors:

`B14(E,L,z,K)≤B15(E,L,z,K)≤B13_exact_partial≤weightedGoldbachSuccess`.

If `B15>0` is established from independently certified counts for a specific target, it certifies a Goldbach representation. It is not a proof of `∀ E ≥ E0, B15>0`.

## 2. Proof of sign correctness

For a physical site hit by m earlier-prime events, singles contribute m, unordered pairs `choose(m,2)` and triples `choose(m,3)`. When m≥1:

`m−choose(m,2)+choose(m,3)=1+choose(m−1,3)≥1`.

For m=0 this expression is zero. Multiplying the sitewise inequality by its nonnegative H5 clipped weight and summing proves `UnionMass≤S1−S2+S3` **without any independence assumption**. For an event-label matching, at a site hit by m events there are at most floor(m/2) matched edges entirely incident. Thus `m−matchedEdges≥1` if m≥1 and zero if m=0, yielding `UnionMass≤S1−D`. The minimum of independently justified upper bounds is still an upper bound.

**Invalid variant:** `UnionMass≤S1−S2` is false; three events on a single site give union 1 but singles 3 and pairs 3. Register this regression in the host tests. The generic R015 Lean draft's simple `pairIntersections` uses **ordered** pairs; the actual S2 for the proof must be unordered and counted once.

## 3. CRT phase intersections and guards

Each side-specific event `r | x` or `r | E−x` on the progression n=a+Hk yields either an identically true or identically false event if `r|H`, or one congruence `k=k_r (mod r)` otherwise. For equal r on lower/upper sides the congruences coexist only when `r|E`; without resonance the pair intersection is empty. Compatible distinct-prime residues merge by standard CRT. The resulting progression is counted via R014's exact three-piece affine first-moment formula and retained physical square guards.

An identically true violation on an entire seed means zero surviving first-owner credit on that seed. Preserve all R014 single charges when comparing against its previous whole-cell floor. Self-prime exceptions are not genuine proper composite first-owner cells. V71 C13 J has its own `TailClear` guards and is not equal to these arithmetic credits.

## 4. Verified bounded examples and failures

Primary audit: 259 distinct even targets, 5,384 configurations, 182,072 typed owner-pair evaluations, 12,800 first-owner regressions. R015 improved 57 complete configurations, with zero newly positive certificates and 402 nonpositive configurations under the tested cutoffs. Independent brute oracle: 12,739 pair computations, 96 complete catalogues, 327 resonant equal-owner cases, 3 explicit nonzero triple-intersection cases at E=20000.

For E=2000,z=5,K=17,L=1, `B14=−6` and `B15=−4`; the cutoff policy still fails. With K=23, `B14=+16` and `B15=+19`. A widened catalogue is not an analytic all-target policy. At E=20000,z=5,K=29,L=1, the tested B15 remains negative.

## 5. Native formalization order

1. Work in an isolated module importing Mathlib. Formalize event label type as `(Side × Prime)` and finite *unordered* pair/triple label subsets, keeping the nonnegative H5 weight.
2. Prove exact sitewise binomial identities, odd Bonferroni inequality and disjoint matching upper bound. Audit the m=3 counterexample against any accidental `S1−S2` upper.
3. Prove CRT intersections via local residues, equal-prime compatibility, full product blocks and clipped phase remainder. Reuse H3 H5 declarations by **theorem and hypotheses**, not by name similarity.
4. Prove per-seed floor and global D14≤D15≤true first-owner cell. Transport to R013 first-owner disjoint cross/Prefix-exit catalogues, retaining self-prime and TailClear distinctions.
5. Prove native embedding against existing H8 `LPFWindowMultiplicityBridge` / `LPFWindowOwnerPartition`, H5 `slidingStartCoverageMultiplicity_eq_min_four`, and H7 signed success consumer. This bridge is separate from the generic set inequalities.
6. Run `lake env lean` on each new module and `#print axioms` for each final consumer. Expect only `propext`, `Classical.choice`, `Quot.sound`; classify errors honestly. No main-chain installation before host acceptance.
7. Seek an **independent** large-E positive margin, not an exact full first-owner recount, followed by host-certified finite range.

**Sources:** [KernelReview H8](https://drive.google.com/file/d/1c_lGcEIRRidfUSibF_ChPhT9IUpn4jL8/view); [R014 parent](https://drive.google.com/file/d/1GEYv2z_IbcXdaD50Kdu58qT-0polS-Ln/view); R015 primary and independent audits packaged with the archive.
