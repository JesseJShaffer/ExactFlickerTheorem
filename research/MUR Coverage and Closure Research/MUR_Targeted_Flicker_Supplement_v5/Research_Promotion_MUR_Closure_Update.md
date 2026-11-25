## 21 Prime cofactor capacity and quantitative promotion

The existing P(n+1) machinery now connects to an explicit reciprocal capacity comparison on the actual upper prime rail. This continuation adds **39 checked public theorems in five modules**, bringing the targeted supplement to **277 checked public theorems**. It proves the choice of the final source, the exact earlier-owner candidate ledger, the prime-cofactor capacity of the final source, and an exact proper-credit clock with its square onset and partial phase preserved. The remaining closure condition is a strict inequality between the actual upper-prime supply and a proved loss cap.

The finite checks distinguish two bounds. The earlier exact union-credit cap satisfies the new promotion inequality at all four previously selected beyond-anchor targets. A cheaper maximum of single-source complete-period floors does not. The exact union route therefore remains the stronger numerical construction; the floor route supplies a verified conservative interface, without discharging the tail margin.

### The physical bank and its exact earlier losses

Let E=2M and retain the strict upper bank, so the corresponding lower endpoint lies in [3,M−1]. Write q for the final source and r for the next prime.

```math
C_M=\{g\in\mathbb P:M<g\le2M-3\},\qquad
S_M=|C_M|=\pi(2M-3)-\pi(M).
```

The candidate bank uses the native earlier-owner clearance predicate at the reflected physical address. Prime seeds remain eligible, even when the seed lies below q.

```math
D_q=\{g\in C_M:\operatorname{earlierOwnersClear}(A,q,2M-g)\}.
```

[PromotionOwnerLedger.lean](MURClosure/PromotionOwnerLedger.lean) proves that for n≥2, failure of earlier clearance is exactly compositeness with minFac(n)<q. Let L_p be the actual aligned cofactor count for outer owner p, on products in [3,M−1] facing a donor in C_M. The resulting conservation law is exact:

```math
|D_q|+
\sum_{\substack{p\in\mathbb P,\ p^2\le M-1\\p<q,\ p\nmid2M}}L_p
=S_M.
```

The sum retains arbitrary cofactor rank. Its rows are disjoint because each failed lower endpoint has one least prime owner. A source dividing 2M has no row: it would also divide its prime upper donor and therefore equal that donor, contradicting the source's square bound and the upper bank's location. Source 2 disappears by this argument. Source 3 remains when nonresonant; its existing cap retains the actual aligned-row information. The earlier ledger imposes no semiprime or cubic restriction.

### The final source has a reciprocal prime-cofactor capacity

[LastSourceCapacity.lean](MURClosure/LastSourceCapacity.lean) assumes A>0, M≥6, q≥5 and M−1<r² for the native consecutive-prime stage. For a composite reflection n=2M−g in D_q, earlier clearance and the square stop force minFac(n)=q. The native bounded-next-prime clamp supplies r<2q, and hence r²<q³ for q≥5. The existing native `finalOwner_composite_iff` then gives:

```math
n=qk,\qquad k\in\mathbb P,\qquad
q\le k\le\left\lfloor\frac{M-1}{q}\right\rfloor.
```

The map from an actual failed donor to k is injective. Thus the final failed bank has cardinality at most

```math
K_q(M)=
\begin{cases}
0,&q\mid2M,\\
\pi\!\left(\left\lfloor(M-1)/q\right\rfloor\right)-\pi(q-1),&q\nmid2M.
\end{cases}
```

This is the requested reciprocal restriction in a form attached to the native MUR carrier. The square q² is included once, through k=q. The prime endpoint n=q is preserved as a success and is never charged as a composite. The cap can exceed the actual failures because a catalog product qk may face a composite upper address instead of a donor in C_M.

Before the next distinct-prime product, M−1<qr, the final source has at most one possible failure. Resonance q∣2M removes even that possibility. These statements bound actual native failures; they are not full-period density assertions.

### The square-horizon stage is constructed

[SquareHorizonStage.lean](MURClosure/SquareHorizonStage.lean) closes the stage-selection premise for every M≥26. It selects the greatest prime at or below the physical square-root horizon and constructs an actual native evolution step with the preceding primorial.

```math
q=\max\{p\in\mathbb P:p\le\sqrt{M-1}\},\qquad
W=\operatorname{primorialUpTo}(q-1),\qquad r=\operatorname{nextPrime}(q).
```

The checked constructor proves q≥5, q≤sqrt(M−1)<r, q²≤M−1<r², and maximality: every prime owner with p²≤M−1 lies at or below q. It uses the native next-prime existence and primorial-divisor rules. A caller no longer needs to provide an unexplained stage witness. The existing certified prefix already covers M<26 and much more; no new finite base certificate is claimed here.

### Proper reflected credits retain square onset and original phase

For an outer row p≥5, let D be the existing joint period of the prior-owner primorial and the six-family mod-12 collision mask. Let R be the actual joint residue pattern. For a later prime credit source ℓ>p, [ProperCreditClock.lean](MURClosure/ProperCreditClock.lean) counts the physical proper strikes on E−pk. Use

```math
\begin{aligned}
D&=\operatorname{lcm}(\operatorname{primorialUpTo}(p-1),12),\\
a&=\max\!\left(p,\left\lceil L/p\right\rceil\right),\\
b&=\min\!\left(\left\lfloor U/p\right\rfloor,
                 \left\lfloor(E-\ell^2)/p\right\rfloor\right),\\
n&=\max(0,b+1-a),\qquad T=D\ell.
\end{aligned}
```

The active-source statement requires ℓ²≤E. It proves that the original joint row, filtered by ℓ²≤E−pk and ℓ∣E−pk, is exactly a residue window of length n, starting at a. The source phase is the existing native Flicker phase `clockPhaseNat p ℓ (−E)`, applied to the signed expression pk−E. This avoids treating truncated natural subtraction as globally periodic.

The later prime is coprime to D. CRT supplies one compatible lift for each residue in R, after the physical clip and the native phase have been identified. Consequently,

```math
\#\operatorname{ProperCredit}_{p,\ell}
=\left\lfloor\frac nT\right\rfloor|R|
+\#\operatorname{Tail}(T,\operatorname{Lift}(R),a,n\bmod T).
```

The tail is kept at the original phase. Its cardinal lies between zero and min(n mod T,|R|). If E<ℓ², the actual credit row is proved empty. No primality assumption is placed on k, no reflected-primality test enters this clock identity, and no extra U≤E hypothesis is needed.

This makes precise the distinction between CRT compatibility and physical coverage: CRT determines compatible residues; the reciprocal clip, quotient, initial phase, square onset and tail determine how many of those residues actually occur.

### Two certified quantitative routes

The exact route uses the existing physical union of proper-source credits, so overlaps are counted once. For earlier nonresonant owners p<q, it sums

```math
\min\bigl(B_p^{\mathrm{previous}},\ |J_p|-|\operatorname{CreditUnion}_p(Q)|\bigr).
```

Call this sum B_<q. The exact ledger and final-source cap give a native off-midpoint winner from the explicit inequality

```math
B_{<q}+K_q(M)<S_M
\quad\Longrightarrow\quad
\exists a<M,\ a\in\operatorname{frameWinners}(A,2M).
```

The credit-bank entries must be prime when using this unguarded exact union as rejected-placement credit. This route does not require a separate two-phase occupancy hypothesis. One surviving non-target phase, or a preserved prime seed, can suffice. Two occupied phases remain a valid sufficient receiver.

The conservative floor route in [ProperCreditBudget.lean](MURClosure/ProperCreditBudget.lean) takes the maximum of the guarded complete-period floors over Q. Unsupported sources, including nonprime entries, sources not later than p, and inactive squares, contribute zero. A maximum cannot double-count overlapping sources. It is proved at most the actual credit-union cardinal, and subtracting it from |J_p| yields a valid row cap, retained together with the previous collision cap by a minimum.

The full owner sum bounds actual losses through the complete square cutoff. Its earlier-owner specialization supplies the same promotion receiver, and `square_horizon_guarded_budget_winner` selects the stage internally. The strict margin is still an input. The floor cap can be weaker than the exact union-credit cap; its proved nonregression is relative to the previous collision cap. The p=3 branch continues to use actual aligned information, so the aggregate is not an independent closed symbolic prime-distribution estimate.

### Four beyond-anchor checks

The following are **finite numerical evaluations**, not Lean numeral certificates or a new verified prefix. They use the same four targets and saved cutoff pairs as section 19, with a direct check of candidate membership and actual final-source failures. The reference anchors retain their previous evidence levels: compiled through E=4,194,304; newer source claim through E=223,093,290.

| Target E | Final q | Next r | Actual candidates | Actual final failures | Guarded final cap |
|---|---:|---:|---:|---:|---:|
| 4,194,306 | 1,447 | 1,451 | 28,047 | 0 | 1 |
| 4,194,308 | 1,447 | 1,451 | 14,601 | 0 | 1 |
| 223,093,292 | 10,559 | 10,567 | 445,945 | 0 | 1 |
| 223,093,296 | 10,559 | 10,567 | 897,128 | 0 | 1 |

Every case satisfies M−1<qr. Its only catalog entry is the square q²; the reflected upper address is composite in all four cases. The general reciprocal catalog therefore costs one unit more than the earlier refined final row, which was already zero. That stronger earlier full-credit bound remains available.

| Target E | Saved successful credit cutoff | New exact-union promotion margin | Margin at preceding saved cutoff |
|---|---:|---:|---:|
| 4,194,306 | 661 | 66 | −237 at 659 |
| 4,194,308 | 643 | 127 | −24 at 641 |
| 223,093,292 | 5,477 | 38 | −793 at 5,471 |
| 223,093,296 | 5,443 | 874 | −810 at 5,441 |

These successful values concern the **actual union-credit cap**. A separate evaluation of the new maximum-single-source complete-period approximation gives:

| Target E | Upper-prime supply | Guarded complete-period floor cap | Supply minus that cap |
|---|---:|---:|---:|
| 4,194,306 | 140,336 | 503,961 | −363,625 |
| 4,194,308 | 140,336 | 313,960 | −173,624 |
| 223,093,292 | 5,896,966 | 17,441,814 | −11,544,848 |
| 223,093,296 | 5,896,965 | 28,934,285 | −23,037,320 |

The floor approximation fails to discharge the sufficient inequality at all four targets. The nonzero joint patterns were enumerated from their defining coprimality and mod-12 masks, without a totient-cardinality shortcut; every floor was checked against the actual union credit and every new row cap against actual aligned losses. The large prior sieve was not rerun for this additional comparison.

The first geometric outer owner at which every later-source complete-period term vanishes is p=17 at the small targets and p=19 at the large targets. For p=17, the smallest later prime gives Dℓ=1,141,140, while the small physical cofactor window has length 123,345. At the second small target p=17 is resonant and absent, making p=19 the first included zero-floor owner. At p=19 the period is 23,483,460, already larger than the corresponding large-target cofactor window of length 5,870,858. Actual partial-period credits remain substantial in those rows.

This identifies a specific limitation of the approximation. Enlarging a bank of later sources does not recover the discarded partial phases or the additional union mass. For a fixed outer row, increasing ℓ decreases the square-clipped length while increasing Dℓ; hence its complete-period quotient cannot increase. This monotonic observation follows directly from the formula and is not separately presented as a new Lean theorem here.

## 22 Remaining quantitative closure and verification

### Current producers and their exact scope

The focused source comparison preserves the distinction between a quantitative producer and a receiver of a positive margin.

| Existing construction | Verified or available contribution | Remaining connection |
|---|---|---|
| Native P(n+1), square stop and next-prime clamp | Reused in the checked final-source and selected-stage proofs | Actual earlier-loss cap must be below supply minus final capacity |
| [H6 crossing credit](https://drive.google.com/file/d/1BcNGpiKOtEuRlfWLU2yg1gwJTyFSZUUP/view?usp=drivesdk) | Current source gives R times zero-strike cardinal at least R(F−U)+2P₂ under a multiplicity cap; a depth-three alternative gives F−U+P₂−P₃ | Localize to the actual clipped prime-donor carrier and prove the relevant overlap or covariance bounds; local replay is unavailable because an imported archive source was not retrieved |
| [CatalanCorrelatedOwners](https://drive.google.com/file/d/1FA2fn2t3u3-qnNqhpBiiAWyx2F-Q4gi0/view) | Compiled native proper-strike floor with a full square-frontier tail budget and seed correction; no cubic restriction | Its global winner floor needs a set-level localization before assigning its witnesses to a particular promotion subbank |
| Factorial universal promotion and square-group ladder | Exact incorporated-wheel tile geometry and source promotion | External sources, prime-donor masking, reciprocal clipping and partial phases still need their own count bounds |
| V39 sibling and per-kill bounds | Same-source sibling debit and conditional coalescence-spend bounds | An existential unhit sibling does not select the prescribed target; strict total budget and actual per-kill bounds remain inputs |

H6's displayed quadratic-main identities do not remove the negative channel-square sum or supply the needed covariance estimate. Likewise, unweighted complete-period orthogonality does not automatically survive the prime-donor mask. The review records those exact missing transitions, instead of treating a strong theorem name as proof of its applicability.

The archive imports `OverlapFrontiersAndForestCapsArchiveImport` and `Batch10CoalescenceTelescopeAndTrimmedH1Transfers` were not available in the prepared source roots. Focused Drive searches also did not retrieve the exact Lean files. Related report matches do not establish their theorem bodies. Stronger upstream statements remain unverified rather than presumed absent.

### Recommended lemma sequence from the present frontier

1. **Count incorporated reflected sources on the existing joint period.** The new later-source CRT theorem applies to ℓ>p. For ℓ<p already dividing the prior primorial, derive the proper reflected phase count at the existing period D, with its square clip and nonzero unit conditions. Do not discard those sources or multiply by an unnecessary new period.
2. **Prove useful short-clip incidence or crossing credit.** Work on the actual reciprocal interval and retain its original phase. Establish a lower bound for the partial-period contribution, or an overlap-safe aggregate bound, strong enough to improve the rows where the complete-period floor is zero. The finite first-full-wave/first-incidence mechanisms can supply a route only after their carrier and phase match this clipped count.
3. **Localize earlier-strike crossing counts to the final off-target phase.** Prove the set equality between avoiding earlier proper strikes and native earlier clearance on the actual upper raster. Restricting to g mod q≠2M mod q can use one surviving good phase; retain the separate prime-self success. Transfer only those pairwise/triple intersection bounds valid on this prime-conditioned carrier.
4. **Prove the prescribed-target margin past the retained anchor.** Use the stronger available combination of exact union credit, disjoint owner credit, localized crossing floors and final reciprocal capacity. Establish its sign through owner activation, stage promotion, resets and seams. A sufficient inequality must be proved on every required target, not inferred from the four successful evaluations.
5. **Close the Peano and FTDM dependency chain and audit the exact capstone.** The present receivers return an actual native `frameWinners` member with its physical address. Complete the target-specific Peano/FTDM connection and audit the recovered final declaration. The historical `full_MUR_success` source body is still unavailable; its reported `sorryAx` dependency has not been repaired or independently cleared.

The certified prefix remains fixed at its stated evidence level. The construction now has a proved stage selector and a quantitative promotion receiver. The unresolved mathematical step is the uniform strict margin, with the short-clip and overlap terms preserved. Full closure is not asserted.

### Formal inventory and deliverables

| New module | Checked public theorems | Contribution |
|---|---:|---|
| [LastSourceCapacity.lean](MURClosure/LastSourceCapacity.lean) | 11 | Derived subcubic final row, reciprocal prime capacity, resonance removal and square-only bound |
| [PromotionOwnerLedger.lean](MURClosure/PromotionOwnerLedger.lean) | 9 | Exact earlier-owner candidate conservation and guarded exact-union promotion receiver |
| [ProperCreditClock.lean](MURClosure/ProperCreditClock.lean) | 9 | Actual proper-credit residue window, square clip, native phase, CRT mass and exact tail |
| [ProperCreditBudget.lean](MURClosure/ProperCreditBudget.lean) | 7 | Overlap-safe floor maximum, complete owner cap, candidate floor and direct receiver |
| [SquareHorizonStage.lean](MURClosure/SquareHorizonStage.lean) | 3 | Canonical final prime, complete native stage construction and selected-stage budget receiver |
| This continuation | 39 | Added to the previous groups of 28, 100 and 110 |

Every new public theorem passed warnings-as-errors compilation, a dependency audit and independent `leanchecker` replay. Its audited foundations are `propext`, `Classical.choice` and `Quot.sound`. New-source scans found no prohibited proof placeholders, added axioms or resource overrides. The native sources and prior frozen proof modules were preserved. This is a scoped audit of the supplement, not a new audit of every declaration in the wider project.

The [updated proof supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal) contains all proof sources, theorem inventories, source provenance, compile and replay logs, mathematical reviews, both new diagnostic scripts and their results, and the preserved earlier sources. The [verification receipt](https://chatgpt.com/library?file_id=libfile_2eb293a1c4ac8191848c551867f354d0&account_id=personal) keeps checked theorems, conditional receivers, finite numerical evidence and unreplayed source claims distinct.
