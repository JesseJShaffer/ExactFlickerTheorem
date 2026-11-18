# 5UP P(n+1) Rules → Upper-Prime Budget / MUR / Exact Species

**Implementation:** `5UP_ExactSpecies_Catalan_MaxGap_Pn1_UpperPrimes_v2.py`  
**Regression:** `test_5UP_Pn1_UpperPrimes_v2.py`  
**Source convention:** The uploaded *The P n 1 Rule Versions.md* (prime successor; primorial replication; first LPF ownership; q² activation; paired physical phases; signed Catalan return; Burau gap coalescence).  
**Status:** Validated exact finite-domain Python arithmetic; proposed Lean interfaces below; Lean kernel not compiled in this environment.

## Goal: focus the generator on upper-prime Goldbach candidates

Let `E=2M >= 8`. Define the physical upper-prime carrier

\[
C(M)=\{g:\ M<g\le E-3,\ g\text{ prime}\},\qquad L(g)=E-g.
\]

All its complements are odd and at least `3` and below `M`. Define disjoint exact first-owner buckets

\[
B_q(M)=\{g\in C(M): L(g)\text{ composite and LPF}(L(g))=q\}.
\]

The exact finite-set identity is

\[
\boxed{|C(M)|=\sum_q |B_q(M)|+|G(M)|},
\qquad G(M)=\{g\in C(M):L(g)\text{ prime}\}.
\]

Therefore the requested strict capacity target `sum_q |B_q(M)| + 1 <= |C(M)|` is equivalent to `G(M).card >= 1` for this exact carrier.

## P(n+1) mechanisms included in Python v2

1. **V1–V3 first-survivor generation:** Given prime `p`, search `p+d`, `1<=d<p`, with the exact preceding-prime modular pulse. The first survivor is `p_next`. Starting from the greatest prime `<=M`, this enumerates all upper primes in `C(M)` as successive P(n+1) births.
2. **V4–V5 primorial replication:** For the optional `--wheel W`, verify `P_{qW}(X)=P_W(X)sum_{j=0}^{q-1} X^{jW}-P_W(X^q)` by comparing the integer exponents in the unique-struck-copy sets.
3. **V7 first ownership and square activation:** A new next-prime `q` strikes prefix-surviving `n` properly iff `q|n, q<n`; it then has `LPF(n)=q` and `q²<=n`. Prime-self `n=q` survives.
4. **V10 paired upper/lower residues:** For radius `r=g-M`, the upper root is `r=-M (mod q)` and the lower root is `r=M (mod q)`; roots coincide iff `q|E`. The simultaneous raw carrier is screened at each `q` with overlap counted once.
5. **V12 exponent/species ownership:** Each composite lower complement is factored into canonical `R*S²*C³` with the indexed `P-k/SQ-j/C-l[shared=s]` record and attributed to exactly one LPF bucket `B_q`.
6. **V13 Catalan signed transfer:** Exact rational moments `chi4(g)/g²` are partitioned into blocked and surviving upper primes. The primorial struck-copy signed transfer is also checked as `chi4(q)/q²` times the old signed mass; the physical translated denominator is always recomputed.
7. **V16 adaptive first missing prime:** Determine `q_E=min{prime q:q does not divide E}`. If `g` is an upper prime, every composite `L(g)` has LPF at least `q_E` and is at least `q_E²`. Thus every actual upper prime with `3<=L(g)<q_E²` gives a prime pair.
8. **Burau coalescence-compatible outputs:** At each `q` stage return counts of upper-only, lower-only, and simultaneous proper strikes, plus remaining one-sided and paired survivors. These exact event masks are the natural input to a span/energy coalescence scheduler.

## Particularly useful exact shield lemma

For `g∈C(M)` and prime `q` dividing `E`, if `q` divided `E-g` it would divide `g`. Since `g` is a prime strictly larger than `M` and `q|E=2M`, `q` cannot equal `g`. Therefore

\[
\boxed{q\mid E\implies B_q(M)=\varnothing.}
\]

The first possible lower-composite owner is the first prime missing from the support of `E`, namely `q_E`. More strongly, composite lower complements have least prime divisor `>=q_E` and value `>=q_E²`.

## Bounded cross-checks

| E | M | q_E | q_E² | Upper primes \|C\| | Blocked ∑\|Bq\| | Prime pairs \|G\| | Certified q_E-frontier pairs |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2688 | 1344 | 5 | 25 | 172 | 84 | 88 | 3 |
| 16968 | 8484 | 5 | 25 | 897 | 548 | 349 | 1 |
| 30030 | 15015 | 17 | 289 | 1492 | 587 | 905 | 23 |

For `E=2688`, prime-divisor shielding excludes `q=2,3,7` from the blocked-upper buckets. The exact bucket populations are

`B5=45, B11=11, B13=10, B17=8, B19=5, B23=2, B29=3`, totaling `84`.

At stage cutoff `q<=7`, before all upper and lower primes have been certified, the raw upper survivor count is `305` and the paired survivor count is `230`. Screening all active primes through `sqrt(E-3)` yields `172` upper primes and `88` prime-prime pairs. The upper-prime birth generator independently produces the same `172` prime coordinates.

For `E=30030`, the target contains factors `2,3,5,7,11,13`, giving `q_E=17` and a particularly broad guaranteed lower-complement prime window `L<289`.

The maximum consecutive-prime gap through `B=20000` is independently reproduced as `52`, between `19609` and `19661`; the first-survivor rule also gives the successor `P(n+1)=19661` from `p=19609`.

## Local run instructions

```bash
python3 5UP_ExactSpecies_Catalan_MaxGap_Pn1_UpperPrimes_v2.py \
  --bound 20000 --even 2688 16968 30030 \
  --next-prime-from 19609 --wheel 30 \
  --output pnext_upper.json
```

Partial stage:

```bash
python3 5UP_ExactSpecies_Catalan_MaxGap_Pn1_UpperPrimes_v2.py \
  --even 2688 --stage-cutoff 7 --detailed \
  --output pnext_q7.json
```

`--stage-cutoff` limits the P(n+1) *progression* but retains a full independently checked reference prime/owner dataset in the output for audit. The fields `upper_raw_survivors_after_stage`, `paired_raw_survivors_after_stage`, and `stage_blocked_upper_by_processed_Bq` are genuine truncated-stage counts. Fields prefixed `audit_full_` and the final exact `C(M)`,`B_q(M)`,`G(M)` totals are reference results.

Regression:

```bash
python3 test_5UP_Pn1_UpperPrimes_v2.py
```

Regression verified all 997 even targets `E=8,10,...,2000`, 46 tested P(n+1) generator primes through `199`, primorial transitions `6→30`, `30→210`, `210→2310`, `2310→30030`, and the three reported large targets. Assertions validate stage-to-exact-carrier equality and proper first-owner assignments.

## Suggested Lean interface (new lemmas to connect existing modules)

- `upperPrimeCarrier M` / `lowerComplement M g` and `upperFirstOwnerBucket M q` use existing physical source sets and the genuine `Nat.minFac` owner.
- `upperPn1_birth_iff_firstSurvivor`: connects Step57B/prime generator to actual upper-prime carrier membership.
- `nextPrime_properUpperStrike_eq_minFac`: first-owner rule after previous prime-prefix screening, with explicit `q²<=n` and prime-self restoration.
- `upperPrime_targetDivisor_owner_empty`: for prime `q|2*M`, no `g∈C(M)` has `LPF(2*M-g)=q`.
- `upperPrime_firstMissing_minFac_lower`: if the complement is composite, `q_E <= minFac(complement)`.
- `upperPrime_firstMissing_square_frontier`: `L<q_E²` and `g∈C(M)` imply `Nat.Prime L`.
- `upperFirstOwnerBucket_disjoint`, `upperFirstOwnerBudget_partition`: exact finite owner accounting and the strict capacity equivalence.
- `upperPn1_physicalPhaseRoots`, `upperPn1_strikeClip`: root congruences and square-frontier-clipped strike cardinality.
- `upperCatalan_weight_partition`: weighted finite-sum partition, with a parallel positive-weight sum to avoid sign-cancellation ambiguity.
- `upperPn1_Burau_stage_span`: pass the actual physical strike schedule into the existing Step57C span and coalescence-energy identities.

The **uniform strict upper-prime budget** for all admissible midpoints remains the primary research closure inequality. The exact q_E shield and newly incorporated P(n+1) stages provide concrete disjoint bucket cancellations and first-owner limits to insert into that inequality.
