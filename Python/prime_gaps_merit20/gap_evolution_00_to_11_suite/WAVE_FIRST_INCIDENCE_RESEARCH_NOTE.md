# 5UP / EFT — Phase-Resolved Wave First Incidence

**Research addendum to the gap evolution suite, proposed Script 13**  
**Scope:** mathematical derivations, exact finite source-phase and CRT tests; not a new compiled Lean theorem or a universal exact-gap occurrence proof.

## 1. Distinct objects

- Global exact first incidence: `F(g) = min {p prime : nextPrime(p)-p=g}`, when that set is nonempty.
- Threshold incidence: `T(A) = min {p prime : nextPrime(p)-p>A}`.
- Wave-specific first incidence: for `A>=2`, `0<=delta<A`, `j>=1`, let `I(j)=[jA+delta,(j+1)A+delta)`. Minimize `j` subject to `I(j)` having no primes. Write `J(A,delta)` and `w(A,delta)=A J+delta`.
- Stage-specific first incidence: restrict whole waves to `[L,U)` and require the stated owner horizon. If there is no dead wave in the stage, return an empty result; never call a clipped piece a whole wave.
- For offset convention `[tA+delta'+1,(t+1)A+delta']` inclusive, the physical starting phase is `(delta'+1) % A`, with a one-index carry when `delta'=A-1`.

The gap `(23,29)` has length 6 and interior `[24,29)`. Width 5 admits exactly one start, 24 (phase 4); `[25,30)` includes prime 29. The latter cannot be charged as a full-wave obstruction. If the stage begins at 25, the shifted block `[24,29)` also fails stage containment.

## 2. Source crosswalk

Current Drive folder `v3.18`:

- [WaveSegmentDefinition.lean](https://drive.google.com/file/d/1AeqD8fXDYBlVcyiy02uYkaP7o8-42Kk7/view): `waveSurvivorSegment`, `threeLevel_wave_coset_open_gap_displacement`, `squareHorizonSegment`, `composite_in_squareHorizonSegment_minFac_le_p_curr`.
- [WavePrefixCausalConesAndNestedSubwaves.lean](https://drive.google.com/file/d/1UzbrFxMdl7AbZzO_Qt1Mf6-6MKJEnw1n/view): `card_offsetObstructed_eq_min`, `offsetObstructedCount_three_regimes`, `composite_anchor_dead_wave_0_iff_1`, `nested_subwave_dead_equivalence`.
- [MaxNextPrimeGap.lean](https://drive.google.com/file/d/1jV-QyJFCiTqtmMmbJqvtJaV7s9iStalm/view): `oddCompositeRun_active_lpf_bound`, `post_cube_root_omega_ge_three_empty`, `cube_root_cofactor_automatic_primality`.
- [MaxNextPrimeGapInjectivity.lean](https://drive.google.com/file/d/1m3kn_HNS3m_fVl3RkcntMrepeCaHf5lr/view): `rough_odd_composite_lpf_injOn_short_cell`, `rough_cell_antitone_cofactor_spacing_and_upper_floor`.
- [MaxPrimeGapGenerator.lean](https://drive.google.com/file/d/1rTe2rYXCBU6Zpchp6lXbEJIa9HQefOhw/view): `origin_collimated_vs_decollimated_crt_modulus`, `rq_minus_tq_certifies_prime_survivors`.
- [FibonacciGapGrowthRate.lean](https://drive.google.com/file/d/1UYTaNLLxKLQ7B7q0tglMdGoj7bLNU9C2/view): `prime_gap_square_onset_wave_sum_identity`.
- [TargetedWaveSegmentGeometry.lean](https://drive.google.com/file/d/1gtU2iLlTSMSLPss6FeHFWCtwSZdpXo87/view): `single_hit_tail_at_most_one`, `wave_segment_multi_survivor_pigeonhole`, `cubic_threshold_single_owner_exact_prime_recovery`.
- [Existing Script 12](https://drive.google.com/file/d/1j_qhkt13msw-8OE03snQPgv_B8YRjI5q/view), [summary](https://drive.google.com/file/d/1Zq6Nu2CFZpEscBtz4DACZl9I7ppBp8M9/view): the global exact-gap dataset has 787 tested contiguous rows g=12..1584. The rational envelope passed 787/787 for the wider bracket, 786/787 for the tighter bracket. These are finite observations, not a uniform law. Neither a fitted mean nor the existing first-gap table supplies fixed-phase first incidence.

Source declarations inspected. No fresh Lean build performed.

## 3. Exact incidence transfer

For consecutive primes `p<q`, a whole width-A wave is contained in their open gap iff

`p+1 <= jA+delta` and `(j+1)A+delta <= q`.

Thus allowable indices are the closed integer interval

`[max(1,ceil((p+1-delta)/A)), floor((q-A-delta)/A)]`.

This is empty if lower exceeds upper. Taking the minimum over all consecutive gaps is an exact wave incidence receiver. The number of possible phases, without an extra early-index restriction, is `min(A,max(0,q-p-A))`: the set of allowable starts is `[p+1,q-A]`, a consecutive interval whose residue image has exactly that cardinality. This agrees with the native offset theorem after coordinate conversion.

A gap of length > A is necessary for a dead wave, and a gap of length >= 2A forces a dead wave in every phase (when the block falls within the admitted index domain). A bound excluding dead waves of one phase gives a gap bound of <= 2A-1 for gaps whose forced blocks fall within the verified domain. Excluding dead waves in every phase gives <= A. These are implications, not unproved global prime-gap bounds.

## 4. Symbolic source-phase construction (no target-label queries)

Fix a finite wave-index interval `[j0,J]`, `j0>=1`, with `B=(J+1)A+delta-1`. Use the complete source bank `Q={q prime:q^2<=B}`; this is generated dynamically, not a fixed table. For physical slot `a in [0,A)`, put `h=delta+a`.

Define

`L(q,a)=max(j0,ceil((q^2-h)/A))`.

A source covers this slot precisely at `j>=L(q,a)` with `q | jA+h`, in the square-onset shadow convention. This convention covers every composite through its LPF; it never erases a prime self-hit. For `q | A`, the row is either empty or all indices >=L, according to `q | h`. For `q` not dividing `A`, the row is

`j = -h A^{-1} (mod q)`, `L(q,a)<=j<=J`.

Inverse by prime Fermat power, with no carrier gcd. Each row is a clipped congruence cell. Let `H_a` be its union over sources. Then the dead-wave index set is exactly

`D = intersection_{0<=a<A} H_a`.

Proof: each `j in D` has a square-onset prime divisor at every physical slot, hence no prime. Conversely each composite in a dead wave has a least prime factor with square <= its address, and the complete bank contains it. This proves both directions, uniformly in `A,delta,j0,J`.

### Symbolic minimum via CRT cell joins

Use cells `(m,r,L)` with `j=r mod m` and `j>=L` (also `j<=J`). Joining a prime row `(q,s,l)`:

- If `q=1` or already divides `m`, reject unless phases agree, otherwise retain `(m,r)`.
- Otherwise, since `q` is prime and not a factor of `m`, new modulus is `mq` and new residue is `r + m*((s-r)*m^{-1} mod q)`.
- Lower limit becomes `max(L,l)`. The least candidate is `L' + ((r'-L') mod m')`; discard only if it exceeds `J`.

Distribute intersections over row unions, preserving all admissible cells. The smallest remaining candidate is exactly the first dead index in the declared domain. This method enumerates source-phase cells and physical *offset types*, not target integers or frame indices. Its state count can grow substantially; no polynomial-work or all-scale efficiency claim is made. The alternative phase-set method materializes sets of wave indices, and is not a zero-enumeration method. Neither method tests primality of destination addresses in the forecast.

### Universal existence and upper bound (not a fixed prime gap)

For any width A and offset delta, let F=(2A)!. Pick l in [2,A+1] with l=delta mod A. The A positions F+l,...,F+l+A-1 are all proper multiples of their respective offsets, since 2<=l<=l+A-1<=2A. F is a multiple of A. This gives a dead wave, with J(A,delta)<=F/A+1. The upper bound is enormous but constructive; it establishes existence of the wave minimum for all widths and phases. A more economical source-specific upper certificate is obtained by assigning each surviving head slot a distinct external prime and solving the CRT phase system, then shifting above all square onsets. It does not prove that every exact even prime gap occurs.

## 5. A symbolic necessary first-wave bound using owner capacity

Let W=rad(A) and H={a in [0,A): every head prime q|A avoids delta+a}. For composite A and j>=1, head-hit slots are already proper composites; for prime A and delta=0, j=1 includes A and cannot be dead. The following necessary bound still holds for any dead wave.

For an external prime q, define `C_q = max_b |{a in H : delta+a = b mod q}|`. Every external q has at most C_q physical hits, regardless of frame index. For a dead wave ending at B_j we must have

`|H| <= sum_{q prime, q not dividing A, q^2<=B_j} C_q`.

Proof: each head survivor must have an external first owner; its owner occupies only one residue class. Sum disjoint owner cardinalities bounded by the raw row caps. Let q_* be the earliest external source for which the sum reaches |H|. Then `J >= max(1,ceil((q_*^2+1-delta)/A)-1)`. It is necessary but not sufficient, because independent maxima may require mutually incompatible phases. The CRT join in Section 4 resolves that compatibility exactly. For shorter odd cells, the native LPF-injectivity and antitone-cofactor spacing theorems supply sharper caps; under the cubic horizon, SQ-A/P-2 are the only possible remaining composite species. This is the next prospective improvement, not implemented as a new bound here.

## 6. Stage and factorial-primorial integration

For consecutive p,q, the actual native stage is `[p^2,q^2)`; its width equals `(q-p)(p+q)`. Inside it, the bank through p covers every composite (and p itself is outside the stage). Hence the stage-specific dead predicate equals the absence of head survivors in the full clipped wave. This can be evaluated by the exact primorial prefix-count formula. Any block of length at least the largest cyclic gap between unit residues mod W=p# must contain a survivor and therefore a prime if the block is wholly inside the square horizon. The W-sized special case is sometimes vacuous because W can exceed the stage width.

When A=Gamma W, a macro-wave with offset delta is dead iff each of its Gamma consecutive subwaves of width W is dead on the corresponding physical starts. For delta=0 this is the existing `nested_subwave_dead_equivalence`. This is not equivalent to multiplication of the first-incidence index by Gamma. A run must be contiguous and aligned with the macro-wave. The 30-to-120 case is a concrete negative control.

## 7. Finite audit and code limits

`python -B 13_wave_first_incidence.py` runs 10 phase cases (all width-5 phases, and zero-offset widths 6,12,30,60,120); 8 cases also use symbolic CRT. The latter are the 5 width-5 phases and widths 6,12,30. Both solvers use dynamically complete square horizons, not hard-coded prime banks, and all results match the independent post-open all-integer-divisor reference. The stage `[25,49)` has no full zero-offset width-5 dead wave among j=5..8. The independent reference is intentionally enumerative and runs only after the prospective solvers. No timing guarantee, Lean compilation, global max-gap claim, or universal empirical envelope is made.

See `WAVE_FIRST_INCIDENCE_RECEIPT.json` for exact numerical receipts. The CLI supports arbitrary widths and offsets, finite `--max-index`, and `--method crt`. Large cell unions may be computationally costly. The finite prefix grows by doubling until a witness (or an explicitly requested search limit); a capped negative result is not a nonexistence proof outside the cap.

## 8. Recommended next kernel bridge

Proposed, uncompiled `WaveSpecificFirstIncidenceAndPhaseCellBridge.lean`:

1. Typed `WaveIncidenceSpec` (A, delta, j0, optional stage), separate from exact gap F(g).
2. `wave_in_open_gap_iff_index_interval` and exact phase-coordinate conversion.
3. `wave_dead_iff_slot_shadow_conjunction`, using complete square horizon.
4. `clipped_prime_phase_cell` and `crt_join_preserves_support`.
5. `first_dead_wave_eq_min_phase_cell` and constructive factorial/CRT existence.
6. `head_survivor_owner_capacity_first_incidence_lower` plus LPF/GPF and post-cubic receivers.
7. `macro_first_dead_iff_aligned_subwave_run` and stage-restricted prefix theorem.
8. Global gap comparison as a separate receiver, never equating F(g) with J(A,delta).

Priority: derive tighter correlated owner caps before fitting another first-occurrence curve. Preserve exact species and physical offsets. In the lab, add separate datasets keyed by `(A,delta,stage,origin,index_convention)` and by exact g. No existing files have been altered.
