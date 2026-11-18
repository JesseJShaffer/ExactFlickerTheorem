# Batch 104 — External-Root Collision Cancellation and Uniform Capacity Improvement

**Project:** 5UP-MUR-Space · Strong Goldbach · V69 / Tracks C, BC, F
**Date:** 2026-10-16
**Evidence standard:** Affirmative universal arithmetic, universal conditional implications, bounded certifications, source custody and staged Lean specifications.
**Archive rule:** Original Batch 101–103 sources preserved; all Batch 104 outputs versioned as new files.

## Executive mathematical findings

This batch establishes a universal placement-sensitive external-root ceiling U104 by coupling the CRT unique-root identity with a physical endpoint tail-factor floor. The capacity certificate holds for all even E≥6 on the defined half-carrier. The exact complete-sieve semiprime classification recovers prime squares and large prime cofactors above H as two distinct one-tail classes. Numerical validations cover all 998 consecutive even targets from 6 through 2000 and three larger regressions.

## Carrier, depth and compensated capacity

Fix even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={q prime:z<q≤H}, and physical half-carrier A_E={odd a:z<a≤E/2}, b=E−a. For 0≤c≤z, S_c contains physically admissible mirrored pairs whose endpoints avoid all prime divisors ≤c. Each distinct proper tail hit is q|d and q<d. Each endpoint has tail depth ≤2, so h≤4.

Write F_{j,c}=Σ_{a∈S_c} binom(h(a),j); C_c=F_{3,c}−F_{4,c}; T=|S_z|; L₂=T−F_{1,z}+F_{2,z}. Denote by G the Goldbach prime-pair count in A_E. Universal identities:

```text
G = L₂ − C_z
C_z ≤ C_c ≤ F_{3,c}
G ≥ L₂ − C_c
```

## Universal placement-sensitive ceiling

For each oriented double-tail anchor A=qr (q<r in Q), take the finite odd multiplier family M whose placements a=mA, b=E−mA belong to S_c, respecting the half-carrier and counting two orientations at a=b. Put r_m=#proper resonant hits among {q,r} on b_m. For external prime s∈Q\{q,r}, the modular inverse residue m_s=(E*A^{-1}) mod s gives its unique possible multiplier in [1,z).

Let q₀<q₁ be the first two tail primes and ell(c) the smallest odd prime exceeding c. Define a physical upper-capacity profile kappa_c(b) by 0 for b<q₀·ell(c), by 1 for q₀·ell(c)≤b<q₀q₁, and by 2 for b≥q₀q₁. Every mirrored endpoint surviving c has proper tail depth ≤kappa_c(b).

For any inspected external tail-prime set W, put K_m(W)=#{s∈W:s|b_m, s<b_m} and K=Σ_m K_m. The **universal family upper bound** is:

```text
R + K + min( |(Q\{q,r})\W|, Σ_{m∈M} [kappa_c(b_m) − r_m − K_m(W)] )
R = Σ_{m∈M} r_m
```

The external-root uniqueness theorem bounds the remaining external prime hits by the number of unchecked prime classes. The per-multiplier physical bound controls the remaining capacity slots. Summing this expression over all oriented anchor families defines U104(E,c,W). If Q has fewer than two primes, set the summed double-tail envelope to 0.

**Universal arithmetic theorem — to infinity:**

```text
F_{3,c} ≤ U104(E,c,W) ≤ U3(E,c)
W ⊆ V  ⇒  U104(E,c,V) ≤ U104(E,c,W)
U104(E,c,Q\{q,r} for every family) = F_{3,c}
```

**Universal conditional theorem — to infinity:**

```text
L₂(E) > U104(E,c,W)  ⇒  G(E)>0
```

## Complete-sieve semiprime identities

On S_z every composite endpoint is a semiprime (Ω=2). A depth-one composite is q² for q∈Q or q*r where q∈Q and r is prime above H. A depth-two composite is qr with distinct q,r∈Q. Define N_{2,1} and N_{2,2} from the two-endpoint depth patterns (2,1)/(1,2) and (2,2). Then, universally:

```text
F_{3,z} = N_{2,1} + 4 N_{2,2}
F_{4,z} = N_{2,2}
C_z = N_{2,1} + 3 N_{2,2}
N_{2,1} = N_{2,1}^{square} + N_{2,1}^{large-cofactor}
```

## Selected independently audited finite certificates

| Even E | Cutoff c | L₂ | Batch 103 U3 | Batch 104 U104 (98% roots) | L₂−U104 |
|---:|---:|---:|---:|---:|---:|
| 100,000 | 7 | 913 | 1,238 | 774 | +139 |
| 100,000 | 11 | 913 | 1,038 | 655 | +258 |
| 100,000 | 13 | 913 | 902 | 572 | +341 |
| 1,000,000 | 31 | 6,328 | 5,966 | 5,893 | +435 |

The root inspection chooses the first floor(98%·|Q\{q,r}|) external primes per anchor family. The capacity of every remaining prime is retained in the bound.

## Independent verification summary

| Audit channel | Certified data |
|---|---:|
| Complete consecutive even targets E=6,…,2000 | 998 |
| Additional regression targets (10000, 100000, 1000000) | 3 |
| Direct oracle rows | 1,036 |
| New CRT/oriented-root capacity rows | 41 |
| Independent F3/F4/C field matches | 123 |
| Complete carrier classification matches | 54 |
| Archived Batch 102 reconciliation rows | 24 |
| Archived Batch 103 reconciliation rows | 8 |
| Refined 98%-root certificate gains beyond U3 within 41 rows | 5 |
| U3 certified rows / improved U104(98%) certified rows | 24 / 29 |

The independent oracle uses a separate boolean Eratosthenes sieve and direct physical endpoint divisibility; the CRT engine uses modular inverses, anchor families and an independently constructed least-prime-factor sieve.

## Numbered mathematical findings (50 records)

### PR-104-001 · DEFINED DOMAIN · Physical Goldbach half-carrier

**Statement.** For every even E≥6, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), A_E={odd a:z<a≤E/2} and b=E−a.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** The half-carrier contains one ordering of each admitted unordered pair, retaining its diagonal.

**5UP-MUR relationship.** 5UP mirrored windows and MUR summation

**Source.** B103 carrier; B104 scalar oracle

### PR-104-002 · DEFINED DOMAIN · Sieve survivor set

**Statement.** For every 0≤c≤z, S_c(E) selects pairs in A_E whose endpoints avoid all prime divisors p≤c.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Finite divisibility filter evaluated at each endpoint.

**5UP-MUR relationship.** Unit/inverse sieve alignment, BC/F

**Source.** B101 and B103 definitions

### PR-104-003 · DEFINED DOMAIN · Tail prime alphabet

**Statement.** Q(E)={prime q:z<q≤H}; a proper hit is q|d with q<d; h(a) is total distinct proper hits on both endpoints.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Literal predicate fixes the endpoint and diagonal conventions.

**5UP-MUR relationship.** LPF geometry; CRT physical carrier

**Source.** B103 and B104 scripts

### PR-104-004 · DEFINED DOMAIN · Compensated capacities

**Statement.** F_{j,c}=sum_{a∈S_c} binom(h(a),j); C_c=F_{3,c}−F_{4,c}; L₂=|S_z|−F_{1,z}+F_{2,z}.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** The quantities are finite sums over a specified integer carrier.

**5UP-MUR relationship.** MUR high-order occupancy and V69 BC/F

**Source.** B101 base; B104 code

### PR-104-005 · DEFINED DOMAIN · Oriented double-tail anchor family

**Statement.** For each q<r in Q and orientation, M(A,side,c) contains odd 1≤m<z with d=mqr and the physical mirrored endpoints in S_c.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Unique factorization fixes A=qr; the diagonal contributes two orientations to F3.

**5UP-MUR relationship.** Track C owner fibers and Track BC/F

**Source.** B103 handoff

### PR-104-006 · UNIVERSAL—TO INFINITY · Endpoint tail depth

**Statement.** Every d<E has at most two distinct prime factors exceeding z.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Three such prime factors would produce d>z³≥E.

**5UP-MUR relationship.** Prime-depth N²/cube-root collapse

**Source.** B101/B103

### PR-104-007 · UNIVERSAL—TO INFINITY · Joint tail depth

**Statement.** Every physical carrier pair satisfies 0≤h≤4.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Both endpoints carry at most two distinct tail-prime hits.

**5UP-MUR relationship.** Fourth-order termination of inclusion–exclusion

**Source.** B101/B103

### PR-104-008 · UNIVERSAL—TO INFINITY · Complete-sieve composite semiprime theorem

**Statement.** For a∈S_z, each composite endpoint d has exactly two prime factors counted with multiplicity, and both factors exceed z.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** All prime factors exceed z; three prime factors counted with multiplicity have product >z³≥E>d.

**5UP-MUR relationship.** 5UP inverse-factor structure and Track C semiprimes

**Source.** B104 direct SPF and scalar oracle

### PR-104-009 · UNIVERSAL—TO INFINITY · Tail-zero complete classification

**Statement.** On S_z, an endpoint with zero proper Q hits is prime.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** A composite endpoint has a least prime divisor q≤sqrt(d)≤H and q>z, giving a proper hit.

**5UP-MUR relationship.** Prime-only boundary of the complete carrier

**Source.** B104 classification

### PR-104-010 · UNIVERSAL—TO INFINITY · One-tail complete classification

**Statement.** On S_z, every depth-one composite equals q² for q∈Q or q*r with q∈Q and prime r>H.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** The endpoint has exactly two prime factors counted with multiplicity; if the second distinct factor lay in Q the depth would be two.

**5UP-MUR relationship.** Prime squares and long-cofactor 5UP fibers

**Source.** B104 classification

### PR-104-011 · UNIVERSAL—TO INFINITY · Two-tail complete classification

**Statement.** On S_z, depth two is equivalent to a squarefree semiprime qr with distinct q<r in Q.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** The complete-sieve composite has exactly two prime factors; two distinct proper hits identify both.

**5UP-MUR relationship.** Track C prime cofactor/semiprime ownership

**Source.** B104 classification

### PR-104-012 · UNIVERSAL—TO INFINITY · Three-hit complete pattern

**Statement.** On S_z, h=3 corresponds to endpoint depths (2,1) or (1,2): a squarefree tail semiprime paired with a single-tail semiprime.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Use h=u+v, 0≤u,v≤2 and the complete-sieve endpoint classification.

**5UP-MUR relationship.** Oriented MUR third-order load

**Source.** B101+ B104

### PR-104-013 · UNIVERSAL—TO INFINITY · Four-hit complete pattern

**Statement.** On S_z, h=4 corresponds to depths (2,2), a pair of squarefree tail semiprimes.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Both endpoint tail depths equal two and both factors belong to Q.

**5UP-MUR relationship.** Track C semiprime-semiprime fourth-order overlap

**Source.** B104

### PR-104-014 · UNIVERSAL—TO INFINITY · Complete third-order identity

**Statement.** F_{3,z}=N_{2,1}+4N_{2,2}.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Binomial coefficients choose(3,3)=1 and choose(4,3)=4 are summed by pattern.

**5UP-MUR relationship.** MUR exact third-order decomposition

**Source.** B104 direct oracle

### PR-104-015 · UNIVERSAL—TO INFINITY · Complete fourth-order identity

**Statement.** F_{4,z}=N_{2,2}.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** The binomial coefficient choose(h,4) is one precisely for h=4.

**5UP-MUR relationship.** CRT double-double correction

**Source.** B104 direct oracle

### PR-104-016 · UNIVERSAL—TO INFINITY · Compensated semiprime identity

**Statement.** C_z=N_{2,1}+3N_{2,2}.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Subtract F4 from F3 using the two exact pattern identities.

**5UP-MUR relationship.** 5UP semiprime owner ↔ BC/F capacity bridge

**Source.** B104 direct oracle

### PR-104-017 · UNIVERSAL—TO INFINITY · Prime square / large cofactor split

**Statement.** N_{2,1}=N_{2,1}^{square}+N_{2,1}^{large}, where the depth-one endpoint is respectively q² or qr with prime r>H.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Disjoint and exhaustive one-tail complete classification.

**5UP-MUR relationship.** Track C exponent depth and long-cofactor owner geometry

**Source.** B104 full classifications

### PR-104-018 · UNIVERSAL—TO INFINITY · Full compensated Goldbach identity

**Statement.** For every even E≥6, G=L₂−C_z.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** The finite inclusion–exclusion identity terminates at fourth order by h≤4 and counts zero-hit endpoints.

**5UP-MUR relationship.** MUR Goldbach surplus in V69

**Source.** B101 and B104 independent direct audit

### PR-104-019 · UNIVERSAL—TO INFINITY · Partial compensation monotonicity

**Statement.** For every 0≤c≤d≤z, C_z≤C_d≤C_c.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** S_z⊆S_d⊆S_c and the weight choose(h,3)−choose(h,4) takes values 0,0,0,1,3.

**5UP-MUR relationship.** Adaptive cutoff monotone upper envelopes

**Source.** B101 identity

### PR-104-020 · UNIVERSAL—TO INFINITY · Physical external-root congruence

**Statement.** For s∈Q\{q,r}, s|(E−mqr) iff m≡E(qr)^(−1) (mod s).

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Since s is a distinct tail prime, qr is invertible modulo s.

**5UP-MUR relationship.** CRT prime-wave phase

**Source.** B102/B103

### PR-104-021 · UNIVERSAL—TO INFINITY · External multiplier uniqueness

**Statement.** For a fixed q<r, side and external s, at most one m∈[1,z) produces a proper s hit.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** The congruence has one residue class modulo s and s>z.

**5UP-MUR relationship.** Disjoint CRT multiplier fibers

**Source.** B102/B103

### PR-104-022 · UNIVERSAL—TO INFINITY · External difference separation

**Statement.** For different multipliers m,n∈[1,z), every external s∈Q\{q,r} divides at most one of E−mqr and E−nqr.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Common s divisibility implies s|(m−n)qr, and s>z>|m−n| with s∤qr.

**5UP-MUR relationship.** Physical-prefix collision cancellation

**Source.** B104 new gcd formulation

### PR-104-023 · UNIVERSAL—TO INFINITY · Minimum allowed odd cofactor

**Statement.** If odd b∈S_c has proper tail divisor s, then b≥q₀·ell(c), where q₀=min Q and ell(c) is the smallest odd prime exceeding c.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Write b=s*k with odd k>1; small-sieve survival forces every prime factor of k to exceed c.

**5UP-MUR relationship.** Small-prime prefilter for CRT root capacities

**Source.** B104 size envelope

### PR-104-024 · UNIVERSAL—TO INFINITY · Minimum two-tail product

**Statement.** If b has two distinct proper tail prime divisors then b≥q₀q₁, the product of the first two primes in Q.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Distinct ordered tail divisors are bounded below by q₀ and q₁.

**5UP-MUR relationship.** Physical semiprime floor and overlap suppression

**Source.** B104 size envelope

### PR-104-025 · UNIVERSAL—TO INFINITY · Endpoint geometric capacity

**Statement.** For |Q|≥2, kappa_c(b)=0 for b<q₀ell(c), 1 for q₀ell(c)≤b<q₀q₁, and 2 for b≥q₀q₁ bounds the proper tail-hit count on b∈S_c.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Combine the proper-divisor threshold, distinct-pair threshold and depth-two theorem.

**5UP-MUR relationship.** Placement-sensitive geometric envelope

**Source.** B104 partial root engine

### PR-104-026 · UNIVERSAL—TO INFINITY · Resonant local incidence

**Statement.** For s∈{q,r}, a proper mirrored s-hit at b=E−mqr is equivalent to s|E and s<b.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** The anchor product qr is divisible by s, reducing s|b to s|E.

**5UP-MUR relationship.** Target-resonance owner class

**Source.** B102/B103

### PR-104-027 · UNIVERSAL—TO INFINITY · Remaining tail-slot budget

**Statement.** For every anchor multiplier m, the number of uninspected proper external hits is at most kappa_c(b_m)−R_m−K_m(W).

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Decompose all proper tail hits into resonant, inspected external, and other external categories and apply kappa.

**5UP-MUR relationship.** Multi-channel local capacity accounting

**Source.** B104 size engine

### PR-104-028 · UNIVERSAL—TO INFINITY · Family partial-root ceiling

**Statement.** Each oriented family has F3 contribution at most R+K+min(|(Q\{q,r})\W|, sum_m[kappa_c(b_m)−R_m−K_m(W)]).

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Every remaining external prime hits at most one multiplier, and every multiplier retains a bounded number of hit slots.

**5UP-MUR relationship.** Exact CRT placement with finite residual capacity

**Source.** B104 size engine

### PR-104-029 · UNIVERSAL—TO INFINITY · Global improved envelope

**Statement.** Summing the family ceilings gives F_{3,c}≤U104(E,c,W)≤U3(E,c).

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Oriented double-tail family identity for F3; kappa≤2 and nested min bounds.

**5UP-MUR relationship.** V69 BC/F upper capacity input

**Source.** B104 new theorem

### PR-104-030 · UNIVERSAL—TO INFINITY · Monotone root inspection

**Statement.** If inspected root sets W⊆V then U104(E,c,V)≤U104(E,c,W).

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** A newly inspected root either occupies one capacity slot or excludes one hypothetical prime hit; the residual maximum weakly decreases.

**5UP-MUR relationship.** Adaptive multi-stage CRT audit and certification

**Source.** B104 new theorem

### PR-104-031 · UNIVERSAL—TO INFINITY · Complete root exact recovery

**Statement.** For W=Q\{q,r} in each oriented family, U104(E,c,W)=F_{3,c}(E).

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** All external hits are known and zero external primes remain to be bounded.

**5UP-MUR relationship.** Exact MUR/CRT counting bridge

**Source.** B104 root engine

### PR-104-032 · UNIVERSAL—TO INFINITY · Equal-anchor complete resonance

**Statement.** On S_z, if both four-hit endpoints have the same unordered tail factor pair qr, then a=b=qr and E=2qr.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** Complete small sieving forces the anchor multipliers m=n=1; the same-product equality is then diagonal.

**5UP-MUR relationship.** Diagonal semiprime resonance in Track C

**Source.** B103 + B104 complete sieve

### PR-104-033 · UNIVERSAL CONDITIONAL—TO INFINITY · Combined capacity certificate

**Statement.** For every even E≥6 and 0≤c≤z, L₂(E)>U104(E,c,W) implies a prime pair in the physical Goldbach half-carrier.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** G=L₂−C_z, C_z≤C_c≤F3_c≤U104.

**5UP-MUR relationship.** Constructive V69 Goldbach sufficient condition

**Source.** B101/B104

### PR-104-034 · UNIVERSAL CONDITIONAL—TO INFINITY · Positive margin from weighted F4 floor

**Statement.** For any certified arithmetic lower bound B4≤F4_c, L₂>U104−B4 implies G>0 whenever C_z≤C_c.

**Domain.** Every even E≥6 satisfying the explicit predicates and cutoffs

**Derivation and method.** C_c=F3_c−F4_c≤U104−B4; substitute into the exact Goldbach identity.

**5UP-MUR relationship.** Compensated fourth-order adaptive certificate

**Source.** B104 algebra

### PR-104-035 · FINITE CERTIFICATE · Consecutive finite-domain audit

**Statement.** All 998 consecutive even E in [6,2000] satisfy the full-carrier identity by independent scalar enumeration; all 998 possess a physical prime/prime carrier pair.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Independent boolean prime sieve and direct divisibility oracle; 998 complete records.

**5UP-MUR relationship.** Finite complement certification methodology

**Source.** Batch_104_Independent_Direct_Oracle.csv

### PR-104-036 · FINITE CERTIFICATE · CRT/census cross check

**Statement.** 41 multiplier-anchor rows agree with the independent direct oracle in 123 separately compared F3/F4/C fields.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Join rows by (E,c), compare exact integer quantities.

**5UP-MUR relationship.** Source-independent BC/F accounting

**Source.** Batch_104_Cross_Audit.json

### PR-104-037 · FINITE CERTIFICATE · Inherited Batch 102 reconciliation

**Statement.** 24 matching Batch 102 census rows reproduce the fourth-order compensated counts.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Compare direct partial N3+4N4=F3, N4=F4, and C with new outputs.

**5UP-MUR relationship.** Source custody and successor consistency

**Source.** Batch_104_Cross_Audit.json

### PR-104-038 · FINITE CERTIFICATE · Inherited Batch 103 reconciliation

**Statement.** Eight Batch 103 prefix bound records match the new F3,F4,C and U3 fields.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Exact integer joins against archived CSV snapshot.

**5UP-MUR relationship.** Proof dependency baseline consistency

**Source.** Batch_104_Cross_Audit.json

### PR-104-039 · FINITE CERTIFICATE · 100000 cutoff-7 improvement

**Statement.** For E=100000, c=7, L₂=913, U3=1238 and U104 at 98% scanned roots equals 774, giving certified margin 139.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Independent partial-root engine and direct physical oracle validate each field.

**5UP-MUR relationship.** Earlier successful BC/F capacity cutoff

**Source.** Batch_104_PartialRoot_Certificates.csv

### PR-104-040 · FINITE CERTIFICATE · 100000 cutoff-11 improvement

**Statement.** For E=100000,c=11, L₂=913, U3=1038 and U104(98%)=655, giving margin 258.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Deterministic modular prefix and independent direct audit.

**5UP-MUR relationship.** Adaptive CRT root gain

**Source.** Batch_104_PartialRoot_Certificates.csv

### PR-104-041 · FINITE CERTIFICATE · 100000 cutoff-13 improvement

**Statement.** For E=100000,c=13, L₂=913, U3=902 and U104(98%)=572, giving margin 341.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Independent integer arithmetic and binomial verification.

**5UP-MUR relationship.** Increased certificate margin

**Source.** Batch_104_PartialRoot_Certificates.csv

### PR-104-042 · FINITE CERTIFICATE · 1000000 cutoff-31 certificate

**Statement.** For E=1000000,c=31, L₂=6328, U3=5966 and U104(98%)=5893, giving margin 435.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Two independent arithmetic algorithms agree on F3,F4,C.

**5UP-MUR relationship.** Large-range placement-sensitive certificate

**Source.** Batch_104_PartialRoot_Certificates.csv

### PR-104-043 · FINITE CERTIFICATE · Prime-square subtype regression

**Statement.** For E=432, the full-carrier high-order (2,1) type includes one prime-square instance and F3_z=1.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Independent scalar sieve recovers 143+289=432 where 143=11·13 and 289=17².

**5UP-MUR relationship.** Prime-square/exponent-depth regression

**Source.** Batch_104_FullSieve_Classifications.csv

### PR-104-044 · FINITE CERTIFICATE · Large cofactor subtype at 100000

**Statement.** For E=100000, N_{2,1}=87 and all 87 instances have a depth-one cofactor prime greater than H=316.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Complete-candidate SPF factorization and independent scalar divisibility checks.

**5UP-MUR relationship.** Long-cofactor semiprime ownership census

**Source.** Batch_104_FullSieve_Classifications.csv

### PR-104-045 · FINITE CERTIFICATE · Large cofactor subtype at one million

**Statement.** For E=1000000, N_{2,1}=798 and all 798 instances have depth-one cofactor prime greater than H=999.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Complete-candidate SPF factorization and independent direct oracle.

**5UP-MUR relationship.** High-range Track C ownership/correction

**Source.** Batch_104_FullSieve_Classifications.csv

### PR-104-046 · FINITE CERTIFICATE · Strict improvement count

**Statement.** Among 41 enumerated cutoff rows, the 98%-root bound strictly certifies five rows where U3 is at least L₂; the original U3 certifies 24 and the refined bound 29.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Exact comparisons of integer margins across the B104 CSV.

**5UP-MUR relationship.** Measured constructive certificate efficiency

**Source.** Batch_104_Cross_Audit.json

### PR-104-047 · PROVENANCE / HANDOFF · Read-only source lineage

**Statement.** The B101–B103 source archives serve as preserved predecessor snapshots; B104 adds independent new scripts, logs, numerical ledgers and source checksums.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** File digests and ZIP member hashes recorded in the source registry.

**5UP-MUR relationship.** ProjectReview chain of custody

**Source.** Batch_104_Source_Registry.json

### PR-104-048 · PROVENANCE / HANDOFF · Audit runtime and resource profile

**Statement.** The primary source run completed 41 rows in 26.313 seconds; the independent oracle completed 1036 rows in 8.794 seconds.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Scripts report elapsed wall time and finite input sizes.

**5UP-MUR relationship.** HPC bounded PoC, CPU-friendly and restartable output

**Source.** B104 run/oracle logs

### PR-104-049 · PROVENANCE / HANDOFF · Lean theorem transfer path

**Statement.** The staged Lean handoff enumerates the complete-sieve semiprime class, endpoint kappa bound, external-root uniqueness, residual slot bound, combined certificate and diagonal fixture.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** Each definition and quantified theorem dependency is recorded in the handoff.

**5UP-MUR relationship.** Tracks C, BC and F in V69

**Source.** Batch_104_Lean_Handoff.md

### PR-104-050 · PROVENANCE / HANDOFF · Constructive next objective

**Statement.** Develop a target-only adaptive cutoff c(E) and a uniform analytically controlled root-selection W(E) yielding L₂(E)>U104(E,c(E),W(E)) above an explicit threshold.

**Domain.** Precisely stated finite data or defined source and method

**Derivation and method.** The quantified target connects the universal sufficient theorem to a finite complement certification plan.

**5UP-MUR relationship.** Project-wide strong Goldbach closure objective

**Source.** Batch_104_Lean_Handoff.md

## Research continuation / Track BC–F

The next quantified target is an explicit target-only cutoff c(E), a provably bounded root selection W(E), and an analytic lower estimate for L₂(E) that together yield L₂(E)>U104(E,c(E),W(E)) above an explicit E₀. A finite carrier certification through E<E₀ completes the associated universal proof package. The next batch will prioritize analytic CRT dispersion and long-cofactor ownership cancellation, integrating the Track C factorization classes.

## Preservation and archival trace

Existing Batch 101, 102 and 103 source objects remain intact. Independent Batch 104 scripts, CSV outputs, logs and custody registry are packaged as a separately versioned ZIP. Mathematical derivations are classified by universal quantification, while bounded audits carry their exact enumerated input sets.
