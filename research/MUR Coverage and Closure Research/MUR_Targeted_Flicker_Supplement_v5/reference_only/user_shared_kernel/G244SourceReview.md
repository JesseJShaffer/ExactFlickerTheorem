# G2.44 source review: sibling single-hit, reciprocal bands, and per-kill caps

## Scope and provenance

Source: [V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean](https://drive.google.com/file/d/1EnhcO7NJ7X_cuznozGKGRQ_94p-6Vy8U/view), modified 2026-11-25T05:09:29.951Z, 43,465 raw bytes, SHA-256 `b58987c361a15123d87f369208ede53f7a530d07165836eb1a04f16656ae3b8b`.

Namespace: `ExactFlickerTheorem.Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap`.

The whole file, its twelve public theorem statements, and the principal proofs were read. This review is source-level: this newly retrieved module and its current import closure have not been compiled or replayed in this review. The source contains twelve `#print axioms` commands but their presence is not an audit result. No `sorry`, `native_decide`, `decide` tactic, or custom axiom declaration occurs in this file. Its imports are `Batch10CoalescenceTelescopeAndTrimmedH1Transfers` and `FactorialCosetOMCRatchet` under `Goldbach.Research.PairedContinuation`.

## What the source establishes

### Factorial sibling waves

`factorial_sibling_external_prime_single_hit` proves uniqueness of sibling indices when the same external prime power divides both reflected values. Assumptions include prime p, N < p, t1 <= t2, t2-t1 < p^e, and a <= t1*N!+r. The divisibility difference is cancelled using coprimality of p^e with N!.

`factorial_sibling_external_depth_single_hit` specializes this to t in [1,N], e >= 1, a < N!+r, and proves

    sum_{t=1}^N D_{p,e}(t*N!+r-a) <= 1.

`factorial_sibling_same_source_disjoint_donor_debit` fixes r and a and takes a finite bank P_ext of primes larger than N. Its H_sib(t) consists of prime sources p dividing t*N!+r-a. These source sets are pairwise disjoint across sibling t, so their total cardinality and the number of hit sibling waves are each at most |P_ext|. An unhit sibling follows under the additional inequality |P_ext| < N.

Limits: the disjoint objects are prime-source sets for fixed r,a, not all physical donor sets for a fixed target. The theorem moves across targets t*N!+r. It does not prove |P_ext| < N, prove that the bank covers all relevant obstructions, or transfer family-level existence to a specified target. Depth pulses for different e are nested; this theorem does not license counting every depth as a separate disjoint source.

### Prior slivers and physical placement

`prior_sliver_common_clip_exact` proves the exact intersection and natural-number cardinality of two closed integer intervals, including empty intersections.

`prior_sliver_two_seam_aperture_and_burau_maxStep_hit` proves two sufficient seam bounds and a finite-set gap receiver. The actual sufficient hypothesis is

    g_L + g_R + G < R_hi - L_hi.

When each seam is bounded by 2G, the stated sufficient hypothesis is 5G < R_hi-L_hi. A finite sorted anchor set P then has an interior point of (A,B) if its maximum adjacent step is at most G, G < B-A, and P has points bracketing the interval.

The file header's informal W > 4G+1 wording is not the hypothesis of the theorem. Use the actual 5G bound or the sharper summed-seam condition. The theorem takes the anchor-set gap bound as an assumption; it does not prove it for the desired prime/witness carrier.

### Exact LPF semiprime bands

The source defines

    upperSemiprimeBand p M E = {x in (M,E): minFac x=p and Prime(x/p)}.

`upper_semiprime_lpf_band_iff` proves, for prime p and q,

    p*q belongs to the band
      iff max(p, floor(M/p)+1) <= q <= floor((E-1)/p).

It also proves the lower-half exit and upper overflow reciprocal thresholds. The strict interval is important: this corresponds to our inclusive product interval [M+1,E-1].

`upper_semiprimes_disjoint_lpf_band_card` proves distinct owner bands disjoint, partitions every z-rough semiprime over prime owners z < p <= sqrt(E-1), and gives the exact row cardinality as the count of prime q in the interval above. The public statement has no extra lower bound on M. Ordered p <= q retains a square once, and the Finset interval automatically handles empty rows.

Our already compiled `prime_interval_card` immediately rewrites that prime interval cardinality as

    pi(floor((E-1)/p)) - pi(max(p,floor(M/p)+1)-1),

with truncated natural subtraction. Thus G2.44 already contains the central reciprocal LPF-row construction requested by the user. Our `card_semiprimeProducts_eq_primeCounting`, LPF/GPF transpose, and native FTDM count bridge supply complementary interfaces; they should not be presented as if this native construction were absent.

`dividing_prime_semiprime_band_dead_on_reflected_primes` proves that p|E and x<E-p make the reflection E-x nonprime for x in the p-band. The guard means the reflected donor is larger than p; the p seed is an explicit exception. Our compiled `TargetedFlicker` source already generalizes this extinction to every proper composite source strike, with no semiprime or cubic restriction, retaining the seed or excluding it by donor coprimality/absence.

### Cubic carrier and ambient excess

`cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge` assumes M>=2 and 2M<(z+1)^3. With E=2M, it defines

    F = {r in (z,M): Prime r and isGuardedRough z (E-r)},
    W = {r in F: Prime(E-r)},
    U = {r in F: not Prime(E-r)}.

It proves every element of U reflects to a z-rough semiprime, F.card=W.card+U.card, an exact disjoint LPF partition of U, and U.card <= the ambient rough-semiprime count.

For each owner band it also proves the sharper exact split

    |ambient band| = |aligned U_p|
      + |{x in the band: not (Prime(E-x) and z<E-x)}|.

This is a useful native aligned-versus-ambient bridge. It identifies the exact excess rather than assuming every ambient semiprime kills a prime donor. It does not bound that excess from below or prove F.card>U.card. No lower bound for F is supplied.

The cubic assumption is essential to this particular tail elimination. Outside that carrier/horizon, omitted higher-rank composite losses remain. Our compiled full_donor_balance and Newton K/N refinement retain them explicitly, including omitted semiprimes, and must not be replaced by this conditional zero-tail specialization.

### Staged per-kill coalescence

`stagedKillCount` counts deletion events against the current live carrier, erasing the point after a first hit. `staged_kill_count_and_uniform_per_kill_cap` proves that this equals |V intersect sched.toFinset|: duplicate or absent events add zero. Under `AllKillsBounded a b V sched C`, it proves total coalescence spend <= that live-kill count times C.

`AllKillsBounded` is an input certificate requiring each live deletion's actual `deleteEnergyGainNat` on its current anchored tile to be <= C. No such cap is derived for an arithmetic strike schedule in this file.

`stagedPerKillBudget` sums stage costs k_j*C_j with k_j counted on the carrier surviving all earlier stages. `staged_coalescence_dyadic_per_kill_cap` proves spend <= that budget under `AllStagesKillsBounded`. Despite “dyadic” in the name, the theorem takes arbitrary finite stages; it does not construct or bound a particular dyadic schedule.

`staged_coalescence_per_kill_cap_survival_receivers` proves:

- On the head-index chart R0=[1,m], a valid stage-cap certificate and budget < m(m+1) imply a survivor.
- On a physical anchored tile [a,b], R subset (a,b), a valid certificate and initial Burau excess plus budget < (b-a)(b-a-1) imply a survivor.
- If every non-twin, respectively every composite, point of R is scheduled for deletion, the same inequality implies a twin pair, respectively a prime, in R.

These are conditional receivers, not uniform Twin Prime, Legendre, or Goldbach closure theorems. The source does not establish the cap certificates, strict budget inequalities, or complete arithmetic deletion schedule for all targets.

## Concrete integration route and remaining proof obligations

1. Translate the native strict LPF band into `productRow (M+1) (E-1) p`; derive its pi count from `prime_interval_card`, preserving ordered factors and empty intervals.
2. Identify the donor-filtered native U_p with the physical aligned row at the same E, clip, and donor bank. Apply native ambient excess and our target-dividing source extinction before summing.
3. Use the cubic bridge only where its explicit guarded carrier and horizon are established. Else retain `remainingCompositeLosses`, or the exact K/N split and higher prime-word rows.
4. Construct the actual staged kill schedule on that physical donor bank. Prove that it covers every bad endpoint through the full square stop, with source-square onset, boundary seeds, and prior-deletion exclusions intact.
5. Bound stage live-kill counts using reciprocal counts, exact alignment, target congruences, and any applicable sibling receipt. The fixed-target translation from sibling-family information remains a separate obligation.
6. Prove the dynamic per-kill energy certificate on each current carrier. A bound on the number of deleted points alone does not establish this certificate.
7. Prove initial excess plus the resulting budget is strictly below the relevant extinction threshold. Then instantiate the survival receiver and prove the survivor is a physical PA-PA pair.

No receipt-deadline theorem appears in G2.44. The new source provides exact arithmetic accounting and a clean receiver interface, while the uniform arithmetic cap and positive-margin bridge remain to be supplied.
