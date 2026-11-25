# Promotion occupancy producer review

Read-only review, 2026-11-25. No proof modules were edited or rebuilt. This review compares current source statements with the actual `nativePromotionUpperCandidates` definition; it does not repeat the prior native axiom/replay audit.

## Exact carrier and strongest usable next step

Put E=2M, q=`s.p_next`, and q′=`s.p_after`. The compiled candidate bank is

\[
D_q=\{g\in C(M):\operatorname{earlierOwnersClear}(A,q,E-g)\},
\qquad C(M)=\{g\text{ prime}:M+1\le g\le2M-3\}.
\]

Its native receiver assumes A>0, M≥6, M−1<(q′)² and more than one occupied residue of D_q modulo q. Those physical guards are already established in `NativePromotionMUR`. The bank is not the whole wheel and its members are actual prime donors.

The most useful current quantitative producer is the H6 pairwise crossing floor. It can be specialized to this bank by proving a concrete zero-strike identity. A still sharper use is to work on the **off-target-phase carrier**

\[
F_{\rm off}=\{g\in C(M):g\bmod q\ne E\bmod q\}.
\]

For each prime p<q, retain the actual proper reflected strike

\[
S_p=\{g:p^2\le E-g\ \land\ p\mid E-g\}.
\]

On C(M), avoiding the union of these strikes is equivalent to `earlierOwnersClear A q (E-g)`: the forward direction uses the least proper owner if the complement is composite, while prime self pulses remain exempt. This identification is a proposed bridge, not a theorem added by this review.

After this identification, the existing H6 inequality gives a lower bound on the exact promotion candidates that already avoid the only possible failed final-source phase. A nonempty such set is enough for the native square-stop receiver; two occupied phases are sufficient but not necessary. The prime-self success E−g=q is a separate additional possibility in the target phase and must not be counted as a failure.

## 1. H6 crossing credit: exact quantitative statements

Current source: [BitmapShearCompulsoryCrossingCredit.lean](https://drive.google.com/file/d/1BcNGpiKOtEuRlfWLU2yg1gwJTyFSZUUP/view?usp=drivesdk), SHA-256 `1acbb32949da64b401dc43498dd9495564cfa5535b471206f36bbca6f74f39b9`. Current shared and prior retrieved bytes match. Source-only locally; its imports include the unavailable `OverlapFrontiersAndForestCapsArchiveImport`.

For any finite F and indexed strike sets S_j, define m(g)=number of strike sets containing g, U=Σ_j|F∩S_j|, P₂=Σ_g binomial(m(g),2), and P₃=Σ_g binomial(m(g),3).

| Declaration | Exact lower bound / hypotheses | Application |
|---|---|---|
| `bs2_symmetric_rcap_pairwise_witness_floor` | If m(g)≤R for all g∈F, then R·|{g∈F:m(g)=0}| ≥ R(|F|−U)+2P₂, in integers | A genuine count floor with no positive-margin hypothesis; can lower-bound D_q or its off-target-phase part |
| `bs2_global_depth3_bonferroni_witness_floor` | |{g∈F:m(g)=0}| ≥ |F|−U+P₂−P₃, with no multiplicity cap | Alternative when triple counts are available; preserve the stronger of existing valid bounds |
| `bs1_k_anchor_prefilter_equivalence` | F′=F minus the union of first K channels; exact anchored crossing expression equals |F′| minus remaining raw strikes on F′ | Prevents adding the same anchor-clearance credit twice |
| `bs2_rcap_monotone_of_anchor_removal` | F′⊆F, every removed site is struck, R′≤R, and old multiplicity cap R imply R′·num(F)≤R·num(F′) | Supports actual prefiltering and lower rank caps; normalized division additionally needs positive caps |

`goldbach_of_bs2_rcap_crossing_credit_pos` requires a prime carrier, legal reflected endpoints, coverage of every composite reflection by the strike channels, the multiplicity cap, **and** a strictly positive crossing expression. Its proof does not generate that strict inequality.

The exact “compulsory main” decomposition is

\[
RF\,W\ \ge\ RF(F-U)+U^2-\sum_j h_j^2+\mathrm{Cov},
\qquad h_j=|F\cap S_j|.
\]

`bs3_unconditional_quadratic_main_R2_R3` proves only the identities
`2F(F−U)+U²=(U−F)²+F²` and `4(3F(F−U)+U²)=(2U−3F)²+3F²`.
The negative channel-square sum and covariance remain in the complete bound. Neither identity supplies their required control. `bs3_adversarial_erasure_requires_negative_covariance` concludes negative covariance **from** positive main and zero witnesses; it does not contradict zero witnesses without another covariance estimate.

The rough-cofactor rules also have the correct sign for their use: `rough_cofactor_sparse_cutoff` proves a guarded sparse pair has zero intersection; `rough_cofactor_unguarded_semiprime_cap_le_one` leaves at most the bare semiprime, with an explicit product-window test. These are upper bounds on overlaps, not lower crossing credits. One must not insert them as positive P₂ contributions.

## 2. Existing compiled computable native floor

[CatalanCorrelatedOwners.lean](https://drive.google.com/file/d/1FA2fn2t3u3-qnNqhpBiiAWyx2F-Q4gi0/view) provides `pulseFloor_le_frameWinners`. It assumes A>0, a physical carrier R⊆[2,E/2], both endpoints bounded by H, and a chosen wheel S⊆primes≤z. There is **no cubic restriction**.

Its computable floor is

\[
\left|R\setminus(\text{proper lower strikes through }z
\cup\text{proper reflected strikes through }z)\right|-\mathrm{tailBudget}
\ \le\ |\mathrm{frameWinners}(A,E)|.
\]

The tail budget retains proper rays through sqrt(H), a once-counted seed correction, and a cap by the physical carrier size. This evaluates divisor pulses without querying a winner. `t11_frame_floor` gives the equivalent expression with exact clean LPF-pair overlap credits; `t11_lower_le_cleanJoint` supplies raw-joint count minus earlier veto counts as a lower bound on those clean credits.

This is already a compiled native quantitative producer, although it does not assert its floor is positive for every target. Applying it on a reflected promotion subcarrier needs the carrier equality and endpoint bounds. Its current statement lower-bounds the global native winner count; a claim that its winners lie in a particular bank requires a localized-set bridge, not only its displayed cardinal inequality.

`WaveOwnerCount.boundary_bank_balance` gives an exact count on a pinned upper-prime bank, but assumes its translated lower endpoints lie in `smallRootSurvivorSetRQ Q L H` and H<nextPrime(Q)³. Its subcubic guard must be retained. It cannot replace the existing all-rank ledger unconditionally.

## 3. What the factorial, turnover and V39 results supply

`FactorialCosetOMCRatchet` supplies exact full Wave-0 PA recognition, clipping, LPF partition, reset reindexing, and repeating-middle geometry. `Mod12SquareGroupExtremisCert.ladder_four_unconditional_invariants` removes partial-tile error for incorporated-wheel periods dividing 4·primorialUpTo N on its exact middle windows. These are applicable counting and placement facts. Their surviving-prime window gates remain explicit inputs.

`sqGroup_bitwise_carry_gain_split` partitions the **already-defined next witness set** according to whether a predecessor lies in the old lower-prime bank. It is an exact turnover identity, not a lower bound on fresh arrivals. `progressive_MN_exponential_decay_exact` is an algebraic product identity for the square-residue ratio; it does not count the actual prime-conditioned promotion bank.

In V39, `factorial_sibling_same_source_disjoint_donor_debit` bounds same-key external source strikes across sibling indices and gives an **existential** unhit sibling if the source count is below the number of siblings. It does not select the prescribed target sibling. `staged_kill_count_and_uniform_per_kill_cap` and its dyadic version prove coalescence spend≤Σ k_j C_j, conditional on actual per-live-kill caps. Their survival receiver additionally assumes initial energy plus that budget is below full-erasure energy. No inspected theorem supplies this strict bound for every promotion candidate bank.

The V39 aperture lemma can force an interior point when the *same finite point set* has a maximum-gap bound and brackets the interval. Applying it to D_q would require a gap bound on D_q itself; an unfiltered prime-bank gap bound does not automatically survive the earlier-owner filter.

The compiled `CosetTensorBridge` complete-period orthogonality and localized F13 cross formulas apply to unweighted full ranges / affine intervals. They do not contain the prime-donor mask of C(M), and F13 gives an exact signed cross term rather than a universal nonnegative covariance bound on that mask.

## Recommended concrete bridge

Prove `native_promotion_offphase_crossing_floor`: with actual earlier proper-source sets S_p and a proved multiplicity cap R,

\[
R\,|D_q\cap F_{\rm off}|
\ge R\bigl(|F_{\rm off}|-U_{\rm off}\bigr)+2P_{2,\rm off}.
\]

This is a quantitative count theorem, with no newly assumed positive margin or known primality of the reflected endpoint. Rank/onset bounds can supply R; exact reciprocal rows supply raw strike counts; only certified intersections supply crossing credit. It plugs into the existing final-source receiver without demanding two phases when one non-target phase already suffices. Alternatively, on full C(M), a floor exceeding R times the largest physical donor-phase capacity forces the existing two-phase condition.

No inspected prepared source discharges the all-residual-target phase occupancy assertion. Stronger upstream overlap statements cannot be ruled in or out here because `OverlapFrontiersAndForestCapsArchiveImport` and V39's `Batch10CoalescenceTelescopeAndTrimmedH1Transfers` were not available in the inspected roots. This limitation is recorded rather than replaced by a presumption of absence.

## Application to the proposed owner-ledger and last-source margin

An exact identity of candidate cardinality plus earlier nonresonant LPF losses equal to the full upper prime supply can be combined with a certified earlier-loss cap and a last-source capacity. The inspected producer theorems can improve the evaluated terms but do not themselves establish the resulting strict inequality for every residual target. The original mathematical assumptions and clipped prime-donor carrier remain necessary.

For a joint proper-credit clock of combined modulus D, a physical cofactor interval shorter than D has zero complete-period lower contribution. Useful credit then requires the actual partial-phase count or a proved first-incidence bound. No sign or size guarantee for that remainder follows merely from a full-period count. This is especially relevant when a prior-primorial period is large relative to the reciprocal cofactor window.

Existing individual-target Goldbach certificates also do not imply two occupied promotion phases: a single good phase, or the prime-self success in the target phase, can already contain a winner. The off-target-phase count and the seed correction preserve those cases and should remain distinct from the sufficient two-phase criterion.
