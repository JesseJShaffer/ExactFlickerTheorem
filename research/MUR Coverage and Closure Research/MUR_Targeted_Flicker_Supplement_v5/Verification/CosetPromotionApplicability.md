# Coset Universal promotion: applicability to anchored MUR closure

Audit date: 2026-11-25. This is a read-only source and compiled-declaration audit. Native and new proof sources were not modified. The companion JSON records exact source hashes, observed provider URLs, selected axiom output, replay commands and results, and current-source dependency availability.

## Finding

Existing promotion rules supply substantial parts of the required bridge. They reconstruct the next wheel from physical old-wave addresses, transport exact obstruction counts, and make certain factorial repeating-middle windows complete incorporated-wheel tiles. The proposed closure work should use these results directly. It should not describe promotion itself as an absent rule.

The inspected all-target capstones still take a surviving paired-prime window as a hypothesis. The remaining unverified implication is from the available exact generation, count, and continuity laws to occupancy in each prescribed target window after all applicable owners and clipping are included. The audit did not find a theorem discharging that quantifier. This is a statement about the inspected declarations, not a claim that the existing rules cannot yield a stronger combined proof.

The relevant objects have different scopes:

| Object | Exact content | Consequence for the construction |
|---|---|---|
| Incorporated wheel at factorial stage N | Primes at most N divide N!; their base phase is fixed | Complete tiles give exact counts with no remainder loss for predicates using this wheel |
| Full old Wave-0 alphabet | All primes below N!, including external sources greater than N | Sufficient source alphabet to recognize the next factorial bridge inside the square horizon |
| Prime PA field | Exact primality at each physical address after all proper sources are considered | Supplies exact donor and cofactor prefix counts |
| Paired target window | Simultaneous primality at a and E−a on the legal clipped carrier | Requires actual compatible occupancy; wheel cardinality alone is not its cardinality |

## 1. Compiled native reciprocal obstruction transport

Source: [FactorialPrimorial_Anchor_Lighthouse.lean](https://drive.google.com/file/d/1gmjsxsibYaYF_dnhQK1gqNK1UgG07Jtn/view).

Namespace: `ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`.

The exact definitions are:

- `coprimePrefixCount W x`: the number of positive n≤x coprime to W.
- `waveExternalStrikeCount A W q j`: the number of n in [jA,(j+1)A) coprime to W and divisible by q.
- `firstOwnerWaveCount A W q j`: the number in the same physical interval with n≥2, n composite, n coprime to W, and minFac(n)=q. Thus the prime head is excluded and arbitrary composite rank is retained.

`waveExternalStrikeCount_prefix_diff_and_period_sum` assumes

\[
1\le W,\quad W\le A,\quad W\mid A,\quad 2\le q,\quad \gcd(q,W)=1,\quad 1\le j.
\]

With γ=A/W and C_W the coprime prefix count, it proves the following conjunction:

\[
H_q(j)=C_W\!\left(\left\lfloor\frac{(j+1)A-1}{q}\right\rfloor\right)
       -C_W\!\left(\left\lfloor\frac{jA-1}{q}\right\rfloor\right),
\]

\[
\lfloor\gamma/q\rfloor\varphi(W)\le H_q(j)
\le(\lfloor\gamma/q\rfloor+1)\varphi(W),\qquad
\sum_{s=0}^{q-1}H_q(j+s)=\gamma\varphi(W),
\]

and `firstOwnerWaveCount A W q j ≤ H_q(j)`.

This is a native reciprocal interval count and a complete-period conservation law. It can bound an owned row before donor alignment and can be combined by minimum with a stronger existing aligned-row cap. The theorem does not require q to be prime; actual source-owner use can additionally provide primality. The exact identity counts the W-coprime ambient population, while ownership and reflected donor alignment are further restrictions.

`wave_to_prefix_cycle_reconstruction_poly` assumes N≥2 and q is the next prime above cutoff N. For A=N!, W=primorialUpTo N and γ=A/W it proves

\[
\sum_{j<q}X^{jA}
 \sum_{\substack{u<A\\\gcd(u,W)=1\\q\nmid jA+u}}X^u
 =P_{qW}(X)R_{qW,\gamma}(X).
\]

This preserves physical exponents and gives the actual next-wheel reconstruction from q old-wave copies. Its filters are wheel-coprimality and the new source q; the expression is not a claim that all remaining addresses are already PA prime.

Both declarations passed a fresh `#print axioms` audit with only `propext`, `Classical.choice`, and `Quot.sound`. The containing native module passed a fresh `leanchecker` replay. No new theorem was added for this audit.

## 2. Full factorial Wave-0 generation and promotion

Current source: [FactorialCosetOMCRatchet.lean](https://drive.google.com/file/d/1kXTporRz6CNgaf3sDJ82FWeFYE6hjtN0/view?usp=drivesdk), modified 2026-11-23T11:49:36.457Z, SHA-256 `772396034202694f272c23dc6efad45442328ccde5faca92db07f9e51b790211`.

This source is available in the fresh shared snapshot and matches the earlier retrieved copy byte for byte. It was inspected, not compiled or replayed in this audit.

`wave0Primes N` is exactly `{p : 2≤p<N! ∧ Prime p}`. `baseCoset N` clears the incorporated sources p≤N. `waveSegmentPA N t` then clears the external sources N<q≤sqrt((t+1)N!−1) drawn from the full old Wave-0 alphabet.

`waveSegmentPA_exact_prime_iff` has hypotheses N≥3, 1≤t<N!, and tN!≤x<(t+1)N!. Its conclusion is membership in `waveSegmentPA N t` if and only if x is prime. `waveSegmentPA_clip_eq` transports this equality to any subinterval [a,b) contained in that wave.

`stepOMC_self_contained_promotion` assumes N≥4 and concludes

\[
\lfloor\sqrt{(N+1)!}\rfloor<N!.
\]

Therefore the source alphabet required to construct the next factorial is already contained in the old full Wave-0 alphabet. The generation theorem clears every applicable source through the square frontier. Replacing that alphabet by primes≤N would remove external owners that the actual theorem retains.

`disjoint_lpf_owner_partition` requires every a in the selected window to satisfy a+2≤E. It proves pairwise-disjoint reflected minFac owner slices through sqrt(E), their exact sum equal to the lower-prime/upper-composite misses, and the identity

\[
\#\mathrm{PA/PA}(E,W)+\sum_q\#\mathrm{LPFmiss}_q(E,W)
=\#\mathrm{lowerPA}(W).
\]

This is structurally compatible with the complete owned-Pven ledger already compiled in this continuation; it is not restricted to a cubic tail.

## 3. A concrete zero-remainder bridge already enabled by the ladder

Current caller: [Mod12SquareGroupExtremisCert.lean](https://drive.google.com/file/d/1zEXQOP1vVhhGv8g0psMpcbE5IuKkDB4u/view?usp=drivesdk), modified 2026-11-23T11:53:52.364Z, SHA-256 `ed303d38449032aed446523203531959f1ba02fd679e9e386dd4d5b5e24c5405`.

Define A=N!, W=primorialUpTo N, Δ=A/12, M_N=4W, W_ext=cΔ, and W_mid=(c−2)Δ. The exact signature of `ladder_four_unconditional_invariants` assumes only N≥6 and concludes:

1. `sqrt ((N+1)!) < N!`.
2. `72 ∣ N!` and `2*W ∣ Δ`.
3. For c=6 or c=12, `M_N ∣ W_mid`.
4. For every c≤12, `2*W_ext < ((N−1)!)²`.

The actual middle carrier is [Δ,(c−1)Δ), with square immunity filtered directly into `lowerExtremisSqImmWindow`. Its width is W_mid. Consequently the current source supplies full tiles for the incorporated modulus on a legal below-midpoint carrier. This is a substantive count gain.

The narrow proposed adapter, not implemented by this read-only audit, is:

> For N≥6, c∈{6,12}, D∣M_N, and R⊆range D, the number of x in [a,a+W_mid) with x mod D∈R is `(W_mid / D)*R.card`, and its scaled discrepancy is zero.

After obtaining D∣W_mid by transitivity, this follows immediately from the compiled `AnchoredCosetBisection.card_residueWindow_mul_period` and `residueDiscrepancy_full_periods`. It has no new survival or margin assumption. It can be specialized to any incorporated-wheel/mod-12 intersection whose period divides M_N. Clipping away a nonperiod-sized portion, passing to a differently sized cofactor interval, or including external sources needs its own exact remainder calculation; the original full-tile equality must not be silently carried across those changes.

A second useful native adapter would identify `firstOwnerWaveCount` with the owned-Pven physical window on [jA,(j+1)A−1] when its W-coprimality condition is automatic, then use the native reciprocal cap above for donor-aligned subrows. It should retain any sharper prior cap by taking a minimum.

## 4. What the present continuation and survival declarations assert

`FactorialCosetSteppingSurvivalGate N₀` is exactly a quantified premise: every even E≥(N₀!)² admits a finite window W⊆[3,E/2] whose `omcWitnessPA E W` is nonempty. The capstones above `(7!)²` and `(6!)²` consume that premise. They do not derive it from `stepOMC_self_contained_promotion`.

`RepeatingMiddleRatchetSurvivalGate` requires actual lower and pinned-upper prime endpoints for every such E. Its implication to the preceding gate transports an existing pair into a singleton window.

The square-group caller similarly uses `SquareGroupLadderSurvivalGate`. Its exact statement requires every E≥(N₀!)² with E mod 6=2 to admit N,c satisfying N≥6, c∈{6,12}, the explicit midpoint and lower-endpoint guards, and a nonempty square-immune PA/PA witness set. The source comment mentions N≥N₀, but the actual signature only requires N≥6. No stronger inequality should be attributed to that declaration.

Compiled native `PrimorialWaveSteps.wave_coverage_iff` provides a useful exhaustive reduction: after the anchor-complement test, diagonal midpoint test, and each valid fixed boundary-prime donor have been tested, coverage of the whole target wave is equivalent to coverage of exactly the remaining targets. It is not necessary to restart work on the already-covered target families.

Compiled `ForwardBitmapStepping.replayed_hits_add_pven_losses` gives the exact hit-plus-owned-loss balance for any selected bank of replayed upper primes in a consecutive-prime step. Its hypotheses include the actual upper primes, the legal step endpoint, and a bound H on the translated lower endpoint. Every failed translated address is charged once to its proper LPF owner; prime seeds stay in the hit count. This is a direct bridge from physical retained primes to the all-rank owned-row accounting.

Compiled `CosetContinuation.unbounded_prime_pairs_on_coset` has quantifiers

\[
\forall W>0,M,K,\;\exists p>K\text{ prime},\;\forall B,\;\exists q>\max(p,B)\text{ prime},
\quad p+q\equiv2M\pmod W.
\]

It proves unbounded prime pairs on a target coset, not a pair for each prescribed exact target. `prime_pair_outside_both_windows` proves actual successful even targets arbitrarily far along every midpoint coset, even when specified finite central and outer windows are composite. It is a genuine existence theorem, with an existential target N, and uses the imported primes-in-progressions theorem.

## 5. Latest factorial sibling rule

Current source: [V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean](https://drive.google.com/file/d/1EnhcO7NJ7X_cuznozGKGRQ_94p-6Vy8U/view), SHA-256 `b58987c361a15123d87f369208ede53f7a530d07165836eb1a04f16656ae3b8b`. This file was source-inspected, not replayed here.

`factorial_sibling_external_depth_single_hit` assumes p prime, p>N, e≥1, and a<N!+r. It bounds the sum of the exact depth-pulse values at `t*N!+r−a`, t∈[1,N], by one. Thus a fixed external source and depth can strike a fixed physical residual/donor key in at most one sibling.

`factorial_sibling_same_source_disjoint_donor_debit` fixes that key and a finite external-prime bank. It proves disjoint hit-source sets across siblings, total debit≤the number of sources, and the existence of an unhit sibling if the number of sources is less than N. The surviving sibling is existential, not necessarily the target's prescribed sibling. Different sources may spend their single hits at different siblings.

The [current v39 research report](https://docs.google.com/document/d/1CnF2H_cnmh6M4QKUAUb6JoM2A72JGzee/edit?usp=drivesdk) explicitly distinguishes complete source generation, physical reindexing, retained sliver geometry, and per-target receipt occupancy. It reports a fixed auxiliary bank with one empty sibling despite the single-hit law, and describes these as auxiliary-window failures, not Goldbach counterexamples. Its finite tests do not themselves certify a universal target-coverage theorem.

## 6. Verification and source limits

Nine selected declarations across six compiled native modules passed fresh axiom inspection. They use only subsets of `propext`, `Classical.choice`, and `Quot.sound`; no selected dependency is `sorryAx`. All six modules passed independent `leanchecker` replay from their existing imported environments. This is not a fresh transitive rebuild of all native sources, and native source tactic conformance was not asserted.

The first replay attempt had a search-path discovery error because `reciprocal_work` precedes its nested `native_kernel` and the checker enumerates module names relative to the first parent. Reordering the replay search path resolved it. Both attempts and the successful results are preserved in the JSON; no proof source changed.

The current factorial ladder, square-group caller, and v39 file remain source-only in this audit. Their `#print axioms` commands in source are not execution evidence. The ladder's import path runs through `Mod12ZeroOverlapChildMUR`, the current mod-12 certificate portfolio, and `Stage23DonorWindow`. `MovingDonorWindow` and `PrimorialWaveStage19` have now been retrieved. Their missing Stage23 frontier is `BitmapRemainder`, `PrimorialWaveBank`, and `PeanoCofactorBand`; the larger current ladder chain also has unavailable `WitnessCommonPivots`, `SignedPseudoRSC_AbsorberBridge`, and `SignedPvenFTDMBridge` in the inspected roots. The separately replayed centered-cap branch retains its prior status and was not reclassified or rebuilt here.

The strongest actual finite-prefix source remains `goldbach_through_223093290`, with source-only status in this prepared environment. The compiled native prefix through 4,194,304 remains independently available. Neither cutoff is replaced by a smaller anchor in this analysis.

## Recommended integration order

1. Wire the native reciprocal strike identity and next-wheel reconstruction into the count ledger, retaining the full old Wave-0 alphabet.
2. Apply the existing ladder divisibility to remove the incorporated-wheel remainder on the exact middle window; use explicit remainder terms after any further clip.
3. Use the physical replayed-prime ledger and the current prime-conditioned prescribed-copy occupancy receiver to turn actual retained donor phase diversity into a winner. Preserve target-dividing absorption and prime-self exceptions.
4. Apply the already-proved exact residual-target reduction, and prove the resulting occupancy assertion for every residual target above the preserved finite anchor. Keep existential successful cosets/siblings distinct from that universal claim.

This integrates existing promotion rules into the proof path. It neither introduces a replacement unproved positive-margin receiver nor reports full closure before the prescribed-target occupancy step has been verified.
