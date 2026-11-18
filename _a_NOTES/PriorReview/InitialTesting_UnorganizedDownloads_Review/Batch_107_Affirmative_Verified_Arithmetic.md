# Batch 107 — Asymmetric CRT Owner Sieves and Exact Physical-Prefix Capacity

**Project:** 5UP-MUR-Space / strong Goldbach · V69 / Tracks A, B, C, BC, F.  
**Research sequence:** 107, continuing Batches 101–106.  
**Date:** 2026-10-16. **Source policy:** predecessor files read-only; new versioned artifacts.  
**Presentation:** affirmative universal theorems, explicit conditional theorems, bounded arithmetic certifications, and downstream formalization specifications.

## Executive arithmetic result

Let E≥6 be even, z=ceil_cuberoot(E), H=floor_sqrt(E−3), Q={prime q:z<q≤H}, P_x=product of primes p≤x (P_0=1), and u*=floor_sqrt(H). For 0≤u,w≤z let D107(E;u,w) count triples (q,r,s) where q,s∈Q, integer q<r≤H, b=E−qr>0, s divides b, t=b/s>H, and gcd(r,P_u)=gcd(t,P_w)=1.

**Universal theorem — proven to infinity:**

\[D_{107}(E;u_*,w)=V_{106}(E,w),\quad D_{107}(E;u_*,z)=N_{2,1}^{large}(E).\]

\[C_z(E)\le B_{107}(E;u,w):=D_{107}(E;u,w)+N_{2,1}^{square}(E)+3N_{2,2}(E).\]

**Universal conditional theorem — proven to infinity:**

\[oxed{L_2(E)>B_{107}(E;u,w)\implies G(E)>0.}\]

The exact terminal identity is B107(E;u*,z)=C_z(E), using the complete-sieve compensated fourth-order correction. The admissible cutoffs for this batch are always 0≤u,w≤z.

## Proof 1 — Distinct sieve depths

Since E≤z³ and H²≤E−3, the integer window satisfies H<z²; hence u*=floor_sqrt(H)<z. Every composite multiplier r≤H has a prime factor p≤sqrt(r)≤u*. Every prime multiplier r>z is coprime to P_{u*}. Therefore r prime iff gcd(r,P_{u*})=1 for integer z<r≤H. The complementary cofactor H<t<E/s<z² has a prime divisor p<z whenever composite. Every prime t>H is coprime to P_z. Thus t prime iff gcd(t,P_z)=1 in the long-cofactor window. Both statements hold for every admissible even E.

## Proof 2 — Nesting, recovery, and Goldbach capacity

The two prime-divisibility sieves define nested finite sets independently in u and w. The prime-supported B106 count is recovered by sieving the multiplier through u*. Sieving both coordinates to (u*,z) gives the exact N21large count. On the complete MUR half-carrier the signed inclusion–exclusion identity G=L2−C_z holds, and the owner correction is C_z=N21square+N21large+3N22. Substituting the partial upper owner count gives G≥L2−B107, and every positive margin supplies a physical prime pair.

For an identical paired cutoff u=w, the two-exclusion definition recovers the inherited Batch 105 integer-root wheel exactly: D107(E;w,w)=Ulong105(E,w). For fixed w and u=u*, it recovers the prime-supported Batch 106 wheel.

## Proof 3 — CRT local product and physical-prefix arithmetic

Let m=max(u,w), v=min(u,w), P_m=∏_{p≤m}p. Fix prime owner q,s∈Q. Each prime p≤v excludes r≡0 and r≡E q^{-1} modulo p, coinciding exactly when p divides E. Each prime v<p≤m appears in exactly one sieve and excludes one residue. Thus the exact small-wheel count is

\[K(E;u,w)=\prod_{p\le v}(p-2+\mathbf1_{p\mid E})\prod_{v<p\le m}(p-1),\]

with both products over primes. For q≠s, the external CRT root r≡Eq^{-1} (mod s) selects **K classes modulo sP_m**. For q=s|E, all residue classes modulo s satisfy the owner divisibility condition, giving **sK classes modulo sP_m**. For q=s∤E, the count is zero. CRT applies because s>z≥m and q>z≥m.

For a selected class set A⊂{0,…,M−1}, M=sP_m, and the owner prefix [L,R] with L=q+1 and R=min(H,floor((E−s(H+1))/q)), the exact number of admissible integer r is

\[N_{q,s}(L,R)=\sum_{a\in A}\left(\left\lfloorrac{R-a}{M}ightfloor-\left\lfloorrac{L-1-a}{M}ightflooright).\]

For length n=R−L+1=kM+h with 0≤h<M and W=|A|, elementary complete-period/remainder counting gives the universal bounds

\[kW+\max(0,h-(M-W))\le N_{q,s}(L,R)\le kW+\min(W,h).\]

These inequalities give exact, finite arithmetic envelopes for every phase and every physical interval. Their signed difference from nW/M defines a rigorously bounded discrepancy quantity.

## Bounded independent audits

- **504 explicitly listed targets:** every even E=6,8,…,1000 (498 cases) and E=10,000; 100,000; 1,000,000; 2,000,000; 5,000,000; 10,000,000.
- **11,644 two-axis cutoff records:** independent integer-factor enumeration and an independently organized CRT progression calculation agree on all recorded fields.
- **504/504 full multiplier-primality and full owner checks:** u=u* reproduces V106(E,0); (u*,z) reproduces N21large(E).
- **1,930 inherited diagonal wheel records:** D107(E;w,w)=Ulong105(E,w) by direct CSV reconciliation.
- **738 independent CRT-period records:** all class product formulas checked by enumerating entire periods, including 204 shared-owner, 78 target-divisor and 456 ordinary external phases.
- **738 direct vs CRT floor-prefix tests:** 516,678 integer visits with exact agreement on physical-prefix occupancy.
- **344,145 admitted composite multiplier positions:** eliminated in total by the exact multiplier cutoff u* on the 504-target w=0 census.
- **Positive w=0 owner certificate:** 504 of 504 targets at u=u*; 503 at u=11; 502 at u=7; 501 at u=5; 500 at u=3; 498 at u=2; 475 at u=0.

### Selected finite certificates

| E | z | H | u* | L2 | D107(3,0) | Margin (3,0) | D107(7,0) | Margin (7,0) | D107(u*,0) | Margin (u*,0) | G |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 22 | 99 | 9 | 139 | 54 | +85 | 33 | +106 | 33 | +106 | 127 |
| 100,000 | 47 | 316 | 17 | 913 | 622 | +273 | 415 | +480 | 322 | +573 | 808 |
| 1,000,000 | 100 | 999 | 31 | 6,328 | 7,477 | -1,281 | 5,122 | +1,074 | 3,403 | +2,793 | 5,398 |
| 2,000,000 | 126 | 1414 | 37 | 11,248 | 14,997 | -3,903 | 10,343 | +751 | 6,384 | +4,710 | 9,716 |
| 5,000,000 | 171 | 2236 | 47 | 24,457 | 36,464 | -12,303 | 25,036 | -875 | 14,691 | +9,470 | 21,286 |
| 10,000,000 | 216 | 3162 | 56 | 44,643 | 71,887 | -27,811 | 49,167 | -5,091 | 27,750 | +16,326 | 38,804 |

### First positive multiplier cutoff in tested cutoff family

| Fixed long-cofactor cutoff | First positive cutoff counts over 504 targets |
|---|---|
| w=0 (capped at z) | u=0: 475; u=2: 23; u=3: 2; u=5: 1; u=7: 1; u=11: 1; u=56: 1 |
| w=3 (capped at z) | u=0: 500; u=3: 4 |
| w=5 (capped at z) | u=0: 501; u=3: 3 |

## Relationship to 5UP-MUR and V69

The two-axis cutoff is a physical expression of **5UP composite-ray removal**: one axis removes LPF owners from the multiplier progression, while the second removes complementary cofactor obstructions. Its complete boundaries reproduce the Track C prime-supported owner classification and the Track BC weighted fourth-order correction. The CRT residue-product identities support Track B modular phase transfer and primorial anchoring. The resulting strict margin is a Track F Goldbach witness certificate on the mirrored physical carrier. OMC and Anti-Shield can reuse the weighted excess fibers as exact composite-obstruction ledgers.

## Numbered mathematical findings (50)

### PR-107-001 · Source custody

**Statement:** Eight predecessor files were read as source evidence and assigned SHA-256 custody digests.

**Domain/certainty:** SOURCE CUSTODY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** SHA-256 of individual raw source bytes; original files retained.

**Project relationship:** ProjectReview provenance. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-002 · Cube-root and square-root windows

**Statement:** For every even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), and Q contains exactly primes q with z<q≤H.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Integer power inequalities and prime-set comprehension.

**Project relationship:** Track A cube collapse. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-003 · Unique oriented double-tail endpoint

**Statement:** Every complete-sieve two-distinct-tail endpoint has the unique form qr with z<q<r≤H.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Three factors greater than z have product greater than E; unique prime factorization.

**Project relationship:** Track C LPF semiprime owners. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-004 · External long-owner decomposition

**Statement:** The large-cofactor (2,1) owner is represented by E=qr+st with q<r,s∈Q, H<t<z².

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Orientation of the double-tail endpoint plus proper single-tail cofactor.

**Project relationship:** MUR mirror and Track C. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-005 · Tail window lies below square of cube threshold

**Statement:** For every E≥6, H<z² and floor_sqrt(H)<z.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** H²≤E−3<z³≤z⁴ for z≥2.

**Project relationship:** 5UP N² collapse. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-006 · Exact multiplier prime cutoff

**Statement:** For every integer r with z<r≤H, r prime iff gcd(r,P_floor_sqrt(H))=1.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Each composite r has a prime divisor at most floor_sqrt(r)≤floor_sqrt(H); prime r>z exceeds the cutoff.

**Project relationship:** Track A/C direct prime support. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-007 · Exact long-cofactor prime cutoff

**Statement:** For long cofactor H<t<z², t prime iff gcd(t,P_z)=1.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Every composite t<z² has a prime factor less than z; prime t>H≥z is coprime to P_z.

**Project relationship:** Track C long-cofactor ownership. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-008 · Asymmetric two-cutoff owner function

**Statement:** D107(E;u,w) counts q,s∈Q, integer q<r≤H with s|(E−qr), t=(E−qr)/s>H, gcd(r,P_u)=gcd(t,P_w)=1 for 0≤u,w≤z.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Finite constrained triple set; multiplication by s is invertible modulo primes≤w.

**Project relationship:** CRT and modular procession. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-009 · Finite capacity construction

**Statement:** D107(E;u,w) is a nonnegative integer defined by a finite triple set for every admissible E,u,w.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Bounds on q,s,r by H and on t by E.

**Project relationship:** Lean Finset owner ledger. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-010 · Raw integer-root base

**Statement:** D107(E;0,0) counts the positive eligible CRT integer-root positions with multiplicity in q,s.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** P_0=1, so both gcd conditions hold.

**Project relationship:** Batch 105 starting envelope. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-011 · Multiplier-axis monotonicity

**Statement:** For 0≤u≤u′≤z, D107(E;u′,w)≤D107(E;u,w).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Additional prime factors in P_u′ enforce nested conditions.

**Project relationship:** Track BC capacity refinement. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-012 · Cofactor-axis monotonicity

**Statement:** For 0≤w≤w′≤z, D107(E;u,w′)≤D107(E;u,w).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Divisibility exclusions on t form nested primorial sieves.

**Project relationship:** Track C long-owner sieve. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-013 · Two-axis product partial order

**Statement:** For u≤u′ and w≤w′, D107(E;u′,w′)≤D107(E;u,w).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Apply the two coordinatewise monotonicity inclusions.

**Project relationship:** CRT adaptive wheel. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-014 · Batch 105 diagonal recovery

**Statement:** For 0≤w≤z, D107(E;w,w)=Ulong105(E,w) with the inherited integer-multiplier wheel definition.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** The small-prime exclusions on r and t match the two-sided Batch 105 congruence filter.

**Project relationship:** Exact B105→B107 compatibility. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-015 · Batch 106 prime-supported recovery

**Statement:** For every 0≤w≤z, D107(E;floor_sqrt(H),w)=V106(E,w).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** The multiplier sieve selects exactly prime r in the physical prefix.

**Project relationship:** Exact B106→B107 compatibility. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-016 · Full cofactor recovery

**Statement:** D107(E;floor_sqrt(H),z)=N21large(E).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Both r and t are prime under their factor-bound cutoff tests.

**Project relationship:** Track C exact owner count. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-017 · Upper owner capacity

**Statement:** For all admissible cutoffs, N21large(E)≤D107(E;u,w).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Every full prime-supported owner survives both partial sieves.

**Project relationship:** Track BC capacity. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-018 · Exact weighted fourth-order owner identity

**Statement:** C_z(E)=N21square(E)+N21large(E)+3N22(E).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Binomial compensation choose(h,3)−choose(h,4) equals 1 for h=3 and 3 for h=4.

**Project relationship:** V69 corrected CRT closure. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-019 · Asymmetric weighted envelope

**Statement:** B107(E;u,w)=D107(E;u,w)+N21square(E)+3N22(E) obeys C_z(E)≤B107(E;u,w).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Substitute the upper owner capacity into the exact compensated fourth-order identity.

**Project relationship:** Track BC sufficient envelope. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-020 · Terminal exact compensated recovery

**Statement:** At (u,w)=(floor_sqrt(H),z), B107(E;u,w)=C_z(E).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Use the exact long-owner recovery in the weighted formula.

**Project relationship:** Track BC exact boundary. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-021 · Universal Goldbach carrier certificate

**Statement:** For every even E≥6 and admissible u,w: L2(E)>B107(E;u,w) implies G(E)>0.

**Domain/certainty:** UNIVERSAL CONDITIONAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** G=L2−C_z and C_z≤B107.

**Project relationship:** Track F positive witness. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-022 · Exact excess fiber

**Statement:** D107(E;u,w)−N21large(E) counts admitted triples having composite r or composite t, with triple multiplicity.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Partition partial-survivor triples by their full-prime status.

**Project relationship:** Anti-shield excess capacity. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-023 · Multiplier-axis removable mass

**Statement:** D107(E;u,w)−D107(E;u′,w) counts admitted triples whose r has a prime divisor in (u,u′], for u≤u′.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Difference of nested finite sets.

**Project relationship:** 5UP composite multiplier removal. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-024 · Cofactor-axis removable mass

**Statement:** D107(E;u,w)−D107(E;u,w′) counts admitted triples whose t has a prime divisor in (w,w′], for w≤w′.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Difference of nested finite sets.

**Project relationship:** 5UP complementary progression. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-025 · Inclusion–exclusion of axis removal

**Statement:** The joint excess reduction equals the union cardinality of positions struck by the two new sieve layers, with overlap subtracted exactly.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Finite two-set inclusion–exclusion.

**Project relationship:** Track BC overlap compensation. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-026 · External CRT root

**Statement:** For q≠s, s|(E−qr) iff r≡E q^(-1) mod s.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** The inverse of q exists mod the distinct prime s.

**Project relationship:** Track B CRT phase geometry. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-027 · Shared-owner resonance

**Statement:** For q=s, s|(E−qr) holds iff s|E, throughout the integer r progression.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Reduction of qr modulo q.

**Project relationship:** Track C resonance channel. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-028 · Target-divisor external phase

**Statement:** For q≠s with s|E, the CRT root is r≡0 mod s.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** The modular inverse root of E≡0 is zero.

**Project relationship:** Track B/C divisor resonance. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-029 · Paired small-prime forbidden residues

**Statement:** If p≤min(u,w), allowable r excludes 0 and E q^(-1) modulo p; the two forbidden residues coincide iff p|E.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Invert q modulo p since q>z≥p.

**Project relationship:** MUR mirrored modular signatures. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-030 · One-sided small-prime sieve factor

**Statement:** For min(u,w)<p≤max(u,w), exactly one residue r modulo p is excluded.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Either r itself or E−qr is required coprime modulo p.

**Project relationship:** Asymmetric wheel capacity. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-031 · Two-sided small-prime sieve factor

**Statement:** For p≤min(u,w), exactly p−2+1_{p|E} residues r modulo p survive.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Count the two forbidden residues and their merging for p|E.

**Project relationship:** CRT paired residue density. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-032 · Exact local factor product

**Statement:** Writing m=max(u,w), K=∏_{p≤min(u,w)}(p−2+1_{p|E})·∏_{min<p≤m}(p−1), the number of wheel residues modulo P_m is exactly K.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** CRT multiplicativity over distinct prime moduli.

**Project relationship:** Primorial processions. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-033 · External-owner full-period class count

**Statement:** For q≠s, the number of admissible r classes modulo sP_m equals K.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** A single congruence class modulo s combines with K wheel classes modulo P_m.

**Project relationship:** Track B external-root capacity. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-034 · Shared-owner full-period class count

**Statement:** For q=s|E, the number of r classes modulo sP_m equals sK; for q=s∤E it equals 0.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** The shared-owner divisibility condition is constant in r, leaving s free residues modulo s.

**Project relationship:** Resonant capacity correction. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-035 · Exact physical-prefix floor sum

**Statement:** For eligible interval I=[L,R] and period M=sP_m, the root count equals Σ_{a∈A}(floor((R−a)/M)−floor((L−1−a)/M)).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Each allowed residue repeats every M positions; signed integer floors count interval hits exactly.

**Project relationship:** Physical MUR placement. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-036 · Uniform prefix upper bound

**Statement:** Writing n=R−L+1=qM+v with 0≤v<M and W=|A|, count(I)≤qW+min(W,v).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Each complete period holds W positions and the remaining v positions admit at most min(W,v).

**Project relationship:** CRT upper envelope. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-037 · Uniform prefix lower bound

**Statement:** For the same interval, count(I)≥qW+max(0,v−(M−W)).

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Among v remainder positions at most M−W belong to the complement of A.

**Project relationship:** CRT physical complement capacity. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-038 · Signed prefix discrepancy bound

**Statement:** The exact integer-root prefix discrepancy count(I)−W·n/M is bounded between the signed deviations from the preceding upper and lower formulas.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Subtract Wn/M from both certified period-count inequalities.

**Project relationship:** Track BC arithmetic discrepancy. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-039 · Strict-margin arithmetic certificate

**Statement:** For any admissible u,w, margin M107=L2−B107 is an integer and M107>0 yields a physical Goldbach witness.

**Domain/certainty:** UNIVERSAL—TO INFINITY; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** All counted families are integer cardinalities; apply the universal carrier implication.

**Project relationship:** Track F witness-radius bridge. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-040 · Direct and CRT enumeration agreement

**Statement:** Two separate algorithms agree on 11,644 cutoff rows for 504 even targets.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Integer r factorization and separate q,s modular-root enumeration give equal counts on recorded targets.

**Project relationship:** Independent computational custody. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-041 · Complete prime-support and owner cross-check

**Statement:** All 504 target instances satisfy D107(E;floor_sqrt(H),0)=V106(E,0) and D107(E;floor_sqrt(H),z)=N21large.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Independent recomputation against archived B106 fixture fields.

**Project relationship:** Track C owner verification. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-042 · Batch 105 diagonal wheel reconciliation

**Statement:** 1,930 overlapping (E,w) rows satisfy D107(E;w,w)=Ulong105(E,w).

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Field-level comparison with both B105 archived ledgers.

**Project relationship:** Predecessor compatibility. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-043 · Independent full-period residue census

**Statement:** 738 CRT periods pass the exact local cardinality product, including 204 shared-owner, 78 target-divisor, and 456 regular cases.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Independent scalar enumeration of each complete period.

**Project relationship:** Modular signature validation. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-044 · Independent physical-prefix floor audit

**Statement:** 738 physical intervals agree under the residue-floor formula and direct scalar iteration, examining 516,678 integer candidate positions.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Residue classes and interval enumeration evaluated independently.

**Project relationship:** Physical-prefix placement proof fixtures. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-045 · Observed composite-ray removal

**Statement:** On the audited 504 targets, the complete multiplier sieve removes 344,145 admitted integer-r owner positions at w=0.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Sum of D107(E;0,0)−D107(E;floor_sqrt(H),0) over stored targets.

**Project relationship:** 5UP composite fiber deletion. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-046 · Bounded positive-margin certification

**Statement:** At w=0, 475 targets certify at u=0, 498 at u=2, 500 at u=3, 501 at u=5, 502 at u=7, 503 at u=11, and 504 at u=floor_sqrt(H).

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Exact margin scan across the 504 recorded targets.

**Project relationship:** V69 constructive cutoff fixtures. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-047 · Small wheel cooperative certification

**Statement:** The smallest positive multiplier cutoffs at w=3 are u=0 for 500 targets and u=3 for four targets.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Cutoff-minimum computation for each complete target row.

**Project relationship:** Adaptive two-axis sieve. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-048 · Selected high-target capacity margins

**Statement:** At E=1,000,000 the u=7,w=0 margin is 1,074; at E=5,000,000 u=11,w=0 margin is 1,434; at E=10,000,000 u=floor_sqrt(H)=56,w=0 margin is 16,326.

**Domain/certainty:** FINITE CERTIFICATE; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Direct integer capacity ledger and independent CRT roots.

**Project relationship:** Finite high-range owner certificates. **Evidence:** Batch_107_Audits_and_Source_Registry.zip.

### PR-107-049 · Lean integration specification

**Statement:** Formalize dual finite-set owner sieve, mixed-wheel CRT class product, prefix floor identities, and the B107 positive-margin theorem as staged V69 modules.

**Domain/certainty:** DEFINED METHOD / LEAN HANDOFF; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Ordered theorem specifications and recorded numerical fixtures.

**Project relationship:** Lean Track A/B/C/BC/F. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

### PR-107-050 · Next uniform cutoff theorem target

**Statement:** Derive explicit target-only u(E),w(E), and E0 with L2(E)>B107(E;u(E),w(E)) for every even E≥E0, and separately certify the finite complement.

**Domain/certainty:** DEFINED METHOD / LEAN HANDOFF; universal statements use every even E≥6 with 0≤u,w≤z and the stated owner hypotheses; finite statements use the explicit audit population.

**Derivation or verification:** Combine exact CRT prefix occupancy with independent prime-phase dispersion estimates.

**Project relationship:** Strong Goldbach closure construction. **Evidence:** Batch 105–106 arithmetic identity + current derivation.

## Reproducibility and continuity

The paired census uses predecessor fields only as verification targets. Independent algorithms iterate (q, integer r, prime s divisors of E−qr) and separately (q, prime s, CRT progressions for integer r). The local period oracle uses independent scalar trial-prime generation and direct residue scans. Archive members, SHA-256 data and command lines are supplied in the audit ZIP. The existing source files were retained unchanged. A staged Lean theorem handoff is included separately.

**Next research theorem target — Batch 108:** derive a uniform, target-only choice of u(E),w(E) and a provable lower bound for L2 exceeding the asymmetric CRT prefix envelope on all even E above a specific threshold, with an explicitly certified finite complement.
