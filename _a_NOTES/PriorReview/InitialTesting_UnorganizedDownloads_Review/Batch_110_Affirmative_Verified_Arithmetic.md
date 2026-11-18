# Batch 110 — Uniform Root-Collision Cancellation and Physical-Quotient Capacity Inequality

**Project:** 5UP-MUR-Space, Goldbach capacity / V69 Tracks A, B, C, BC, F.  
**Arithmetic domain:** all even E≥6 with the physical half-carrier; E=4 is the explicit 2+2 base case.  
**Result classes:** universal arithmetic theorems to infinity, universal conditional certificates to infinity, independently audited finite arithmetic results, and formalization handoff.  
**Custody:** all predecessor files are read-only; new versioned outputs belong to `ProjectReview/InitialTesting_UnorganizedDownloads_Review`.

## Executive arithmetic result — quantified to infinity

Write z=⌈E^(1/3)⌉, H=⌊√(E−3)⌋ and Q={prime p:z<p≤H}; consider the retained Batch 109 odd owner triples indexed by multiplier sieve u and complementary cofactor sieve w, with 0≤u,w≤z. A physical pair x is {a,E−a}; M(x) is its number of retained triple descriptions. The short-owner and long-owner partition gives

\[\boxed{M(x)\in\{0,1,2,4\}\quad\text{for every admissible even }E\ge6.}\]

**Exact triple definition.** The retained Batch 109 triples are (q,r,s) with q,s∈Q; integer q<r≤H, r odd; b=E−qr>0; s∣b and b/s>H; gcd(r,P_u)=gcd(b,P_w)=1; and prime r whenever s=q or s∣E. The physical key is min(qr,E−qr). The primorial P_c is the product of primes p≤c, and P_0=1.

The prior maximum-eight owner-fiber depth contracts to **four**. Let A_j=Σ_x binom(M(x),j), N₄=|{x:M(x)=4}| and D_phys=|{x:M(x)>0}|. Then

\[\boxed{A_3=4A_4,\quad A_4=N_4,\quad D_{\rm phys}=A_1-A_2+3N_4.}\]

The second-moment capacity envelope is

\[\boxed{D_{\rm phys}\le U_2:=A_1-\lceil A_2/2\rceil,\qquad U_2-D_{\rm phys}=\lfloor N_2/2\rfloor.}\]

Write K=N₂,₁^square+3N₂,₂ as in Batch 109. The universal Goldbach capacity certificate is

\[\boxed{L_2(E)>K(E)+U_2(E;u,w)\Longrightarrow G(E)>0.}\]

The physical 5UP/MUR owner structure is the proof mechanism: endpoint Q-factor depth two, disjoint short and long owners, exact odd prime support in resonance branches, and CRT arithmetic on the physical prefix.

## Proof of the owner-fiber theorem

For 0<d<E define S(d)={q∈Q:q|d, q<d/q≤H} and T(d)={s∈Q:s|d, d/s>H}. The sets are disjoint and |S(d)|+|T(d)|≤2. In a physical pair {a,b}, the two oriented triple populations lie in S(a)×T(b) and S(b)×T(a).

When both orientations are occupied, each endpoint has one short owner and one long owner; hence each orientation contributes at most one triple and the physical multiplicity is two.

When one orientation is occupied, it has at most two short and at most two long owner choices. If a has two short owners q₁<q₂, then a=mq₁q₂ with odd 3≤m<z, and its short cofactor multipliers are mq₂ and mq₁. Both multipliers share the same gcd(m,P_u) sieve status and are composite. The exact Batch 108 resonance prime-support condition selects the same allowed long-prime columns for both short owners. Therefore the oriented multiplicity is 0, 2 or 4 in the two-short case, and 0, 1 or 2 in the one-short case. This establishes the global spectrum {0,1,2,4}.

For M∈{0,1,2,4}, the scalar identity 1_{M>0}=M−binom(M,2)+3binom(M,4) holds by four-case evaluation. Summing yields the exact fourth-order quotient. Also M−1_{M>0}≥binom(M,2)/2 in all four cases, giving the integer-rounded quadratic upper bound. The exact slack is floor(N₂/2) after substituting the three possible nonempty fiber sizes.

## Independent four-owner CRT placement theorem

Every M=4 pair has two distinct short-side primes q₁<q₂ and two distinct long-side primes s₁<s₂. Let A=q₁q₂, B=s₁s₂. Then

\[\boxed{E=mA+nB,\quad 3\le m,n<z,\quad m,n\text{ odd},\quad \gcd(A,B)=1.}\]

The short/long constraints are q₂<mq₁, mq₂≤H and ns₁>H. The CRT phase is

\[\boxed{m\equiv E A^{-1}\pmod B,\quad 3\le m<z<B.}\]

Thus every distinct ordered pair of tail-prime *pairs* has at most one compatible small multiplier. The gcd(m,P_u) and gcd(n,P_w) factors enforce the asymmetric wheel cutoffs. This yields an exact finite CRT formula for N₄ for each input E, and the target-only geometric ceiling

\[\boxed{N_4\le U_4^{geom}(E,u):=\sum_{q_1<q_2\in Q}\#\{m\text{ odd}:3\le m<z,\ q_2<mq_1,\ mq_2\le H,\ \gcd(m,P_u)=1\}.}\]

Consequently the **hybrid envelope**

\[\boxed{B_{110}^{hyb}=K+\min\bigl(A_1-\lceil A_2/2\rceil,\ A_1-A_2+3U_4^{geom}\bigr)}\]

is a universal upper bound on the exact compensated capacity C_z, and L₂>B₁₁₀^hyb supplies a positive physical prime-pair certificate.

## Independently verified bounded arithmetic

Two implementations enumerate physical fibers by distinct methods: (1) direct odd q,r product enumeration with least-prime-factor arithmetic for b=E−qr; (2) CRT odd root lifts and separately enumerated exceptional prime-support branches. All **4,059 rows** and **44,649 compared numerical fields** agree over **512 even targets**. Each audited row satisfies the fourth-order exact count, the quadratic upper bound, and all predecessor Batch 109 physical occupancy counts. An independent (q₁,q₂,m) multiplier oracle matches **157** four-owner rows; another independent (q₁q₂,m) versus (s₁s₂,n) product-join oracle matches **45** rows over five specified targets. The geometric quadruple bound was checked for all 4,059 rows.

At the zero-wheel cutoff (u,w)=(0,0), the quadratic certificate has a positive margin on **500 of the 512** audited even targets, exactly the verified bounded population. The other sample entries have explicit positive margins at selected larger cutoffs. The table below displays auditable examples, each based on the source CSVs.

| Even E | u | Raw A₁ | Collision A₂ | Four-owner N₄ | Exact physical D | Quadratic upper | Quadratic margin | Exact margin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 0 | 939 | 145 | 0 | 794 | 866 | 29 | 101 |
| 100,000 | 3 | 622 | 89 | 0 | 533 | 577 | 318 | 362 |
| 100,000 | 5 | 486 | 63 | 0 | 423 | 454 | 441 | 472 |
| 100,000 | 7 | 415 | 55 | 0 | 360 | 387 | 508 | 535 |
| 1,000,000 | 0 | 11,242 | 2,417 | 72 | 9,041 | 10,033 | -3,837 | -2,845 |
| 1,000,000 | 3 | 7,477 | 1,371 | 18 | 6,160 | 6,791 | -595 | 36 |
| 1,000,000 | 5 | 5,947 | 980 | 2 | 4,973 | 5,457 | 739 | 1,223 |
| 1,000,000 | 7 | 5,122 | 829 | 0 | 4,293 | 4,707 | 1,489 | 1,903 |
| 2,000,000 | 0 | 22,582 | 5,032 | 157 | 18,021 | 20,066 | -8,972 | -6,927 |
| 2,000,000 | 3 | 14,997 | 2,888 | 43 | 12,238 | 13,553 | -2,459 | -1,144 |
| 2,000,000 | 5 | 12,065 | 2,105 | 9 | 9,987 | 11,012 | 82 | 1,107 |
| 2,000,000 | 7 | 10,343 | 1,754 | 0 | 8,589 | 9,466 | 1,628 | 2,505 |
| 5,000,000 | 0 | 54,630 | 12,492 | 390 | 43,308 | 48,384 | -24,223 | -19,147 |
| 5,000,000 | 3 | 36,464 | 7,297 | 125 | 29,542 | 32,815 | -8,654 | -5,381 |
| 5,000,000 | 5 | 29,204 | 5,291 | 26 | 23,991 | 26,558 | -2,397 | 170 |
| 5,000,000 | 7 | 25,036 | 4,407 | 0 | 20,629 | 22,832 | 1,329 | 3,532 |
| 10,000,000 | 0 | 107,861 | 24,896 | 761 | 85,248 | 95,413 | -51,337 | -41,172 |
| 10,000,000 | 3 | 71,887 | 14,781 | 266 | 57,904 | 64,496 | -20,420 | -13,828 |
| 10,000,000 | 5 | 57,393 | 10,657 | 70 | 46,946 | 52,064 | -7,988 | -2,870 |
| 10,000,000 | 7 | 49,167 | 8,795 | 9 | 40,399 | 44,769 | -693 | 3,677 |
| 56,000,002 | 0 | 574,434 | 133,310 | 4,045 | 453,259 | 507,779 | -358,946 | -304,426 |
| 56,000,002 | 3 | 382,956 | 79,522 | 1,391 | 307,607 | 343,195 | -194,362 | -158,774 |
| 56,000,002 | 5 | 306,980 | 59,178 | 500 | 249,302 | 277,391 | -128,558 | -100,469 |
| 56,000,002 | 7 | 262,711 | 48,391 | 113 | 214,659 | 238,515 | -89,682 | -65,826 |
| 56,000,002 | 86 | 135,092 | 24,473 | 0 | 110,619 | 122,855 | 25,978 | 38,214 |

## 50 numbered arithmetic findings

### PR-110-001 — Endpoint tail depth

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Each integer d with 0<d<E has at most two distinct Q-prime divisors.  
**Arithmetic proof / verification:** Three such prime divisors have product greater than z³≥E.  
**5UP-MUR relationship:** Track C factor-owner depth.

### PR-110-002 — Multiplicity depth

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Each 0<d<E has at most two Q-prime factors counted with multiplicity.  
**Arithmetic proof / verification:** The product of three Q prime factors exceeds E.  
**5UP-MUR relationship:** Track C PrimeEX.

### PR-110-003 — Short-owner definition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** S(d)={q∈Q:q∣d and q<d/q≤H} is the short owner set.  
**Arithmetic proof / verification:** This selects exactly the admissible q,r anchor orientation q<r≤H.  
**5UP-MUR relationship:** 5UP semiprime rays.

### PR-110-004 — Long-owner definition

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** T(d)={s∈Q:s∣d and d/s>H} is the long cofactor set.  
**Arithmetic proof / verification:** Integer division selects the exact long cofactor condition.  
**5UP-MUR relationship:** Track C long-cofactor owners.

### PR-110-005 — Short-long disjointness

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For every d, S(d)∩T(d)=∅.  
**Arithmetic proof / verification:** A single quotient d/p satisfies either d/p≤H or d/p>H.  
**5UP-MUR relationship:** Track BC complementary carrier.

### PR-110-006 — Endpoint owner-capacity inequality

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For every 0<d<E, |S(d)|+|T(d)|≤2.  
**Arithmetic proof / verification:** Disjoint subsets of the at-most-two Q-prime divisors of d.  
**5UP-MUR relationship:** Physical anti-shield capacity.

### PR-110-007 — Oriented triple upper product

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For a mirrored pair (a,b), retained triples oriented from a are bounded by |S(a)|·|T(b)|.  
**Arithmetic proof / verification:** Every triple selects one short owner of a and one long owner of b.  
**5UP-MUR relationship:** Track C owner fibers.

### PR-110-008 — Two-orientation sum ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Physical fiber multiplicity M(a,b)≤|S(a)||T(b)|+|S(b)||T(a)|.  
**Arithmetic proof / verification:** Partition triples by anchor orientation; compare each count to the Cartesian product.  
**5UP-MUR relationship:** MUR mirror projection.

### PR-110-009 — Mirror coexistence rigidity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When both orientations support triples, each endpoint has exactly one short owner and one long owner.  
**Arithmetic proof / verification:** Each endpoint then has a nonempty disjoint S and T, whose sizes sum to at most two.  
**5UP-MUR relationship:** MUR overlap removal.

### PR-110-010 — Mirror-overlap pair capacity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When both orientations support triples, each contributes at most one triple and M≤2.  
**Arithmetic proof / verification:** Apply the preceding singleton short and long sets to both orientations.  
**5UP-MUR relationship:** Track B mirror collision.

### PR-110-011 — Double-short factorization

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When S(a)={q₁,q₂}, q₁<q₂, a=mq₁q₂ with 1≤m<z.  
**Arithmetic proof / verification:** Two tail prime factors exceed z²; a<E≤z³.  
**5UP-MUR relationship:** Track C multiplier anchor.

### PR-110-012 — Double-short multiplier parity

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For an odd double-short endpoint, m is odd and m≥3.  
**Arithmetic proof / verification:** q₂<mq₁ is the strict short-owner inequality for q₂, giving m>1.  
**5UP-MUR relationship:** 5UP odd multiplier geometry.

### PR-110-013 — Double-short composite multipliers

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Both short cofactors mq₁ and mq₂ are composite for m≥3.  
**Arithmetic proof / verification:** Each contains factors m and the other tail prime, both exceeding one.  
**5UP-MUR relationship:** Track C exact prime support.

### PR-110-014 — Shared short-owner sieve status

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For any u≤z, gcd(mq₁,P_u)=gcd(mq₂,P_u)=gcd(m,P_u).  
**Arithmetic proof / verification:** Tail primes q₁,q₂ exceed every prime at most u.  
**5UP-MUR relationship:** Asymmetric CRT multiplier wheel.

### PR-110-015 — Resonant column selection

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For double-short orientations, every retained long-owner choice s satisfies s∤E.  
**Arithmetic proof / verification:** The Batch 108 exceptional rule requires prime r whenever s∣E, while both r are composite.  
**5UP-MUR relationship:** Track B resonance isolation.

### PR-110-016 — Double-short paired incidence

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** With two eligible short owners, each eligible long owner contributes exactly two triples or zero according to the common multiplier sieve.  
**Arithmetic proof / verification:** The same u-sieve test and composite exceptional rule apply to both q choices.  
**5UP-MUR relationship:** Owner multiplicity pairing.

### PR-110-017 — Single-orientation fiber spectrum

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every oriented physical pair supports 0, 1, 2, or 4 retained owner triples.  
**Arithmetic proof / verification:** At most one short owner gives ≤2; two short owners contribute in pairs and there are ≤2 long owners.  
**5UP-MUR relationship:** Track BC multiplicity spectrum.

### PR-110-018 — Physical fiber power-of-two spectrum

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every physical mirrored pair has owner multiplicity M∈{0,1,2,4}.  
**Arithmetic proof / verification:** A single orientation uses the preceding spectrum; two orientations produce at most one triple each.  
**5UP-MUR relationship:** MUR physical-pair saturation.

### PR-110-019 — Universal maximum four

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every physical fiber has M≤4.  
**Arithmetic proof / verification:** Consequence of the complete multiplicity spectrum.  
**5UP-MUR relationship:** Fourth-order physical capacity.

### PR-110-020 — Four-owner fourth moment

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A₄=N₄, the number of physical fibers with M=4.  
**Arithmetic proof / verification:** binom(M,4) equals 1 exactly at M=4 in the permitted spectrum.  
**5UP-MUR relationship:** Fourth-order intersection ownership.

### PR-110-021 — Third-fourth coupling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A₃=4A₄.  
**Arithmetic proof / verification:** binom(4,3)=4; M=0,1,2 give zero third and fourth moments.  
**5UP-MUR relationship:** Exact higher-order cancellation.

### PR-110-022 — Two-owner extraction

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** N₂=A₂−6A₄.  
**Arithmetic proof / verification:** Fibers M=2 contribute one pair collision; fibers M=4 contribute six.  
**5UP-MUR relationship:** Track BC pair collisions.

### PR-110-023 — Single-owner extraction

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** N₁=A₁−2A₂+8A₄.  
**Arithmetic proof / verification:** Solve A₁=N₁+2N₂+4N₄ using the preceding extraction.  
**5UP-MUR relationship:** Owner-fiber stratification.

### PR-110-024 — Exact fourth-order physical quotient

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys=A₁−A₂+3A₄.  
**Arithmetic proof / verification:** Evaluate the expression on M=0,1,2,4; each occupied fiber contributes one.  
**5UP-MUR relationship:** MUR physical occupancy identity.

### PR-110-025 — Exact duplicate count

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A₁−D_phys=A₂−3A₄.  
**Arithmetic proof / verification:** Subtract the exact fourth-order identity from A₁.  
**5UP-MUR relationship:** Owner-overlap removal.

### PR-110-026 — Quadratic collision upper envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤A₁−ceil(A₂/2).  
**Arithmetic proof / verification:** For M∈{0,1,2,4}, M−1_{M>0}≥binom(M,2)/2; sum and round the integer result.  
**5UP-MUR relationship:** Uniform Track BC upper bound.

### PR-110-027 — Exact quadratic envelope slack

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** A₁−ceil(A₂/2)−D_phys=floor(N₂/2).  
**Arithmetic proof / verification:** Use A₂=N₂+6N₄, A₁=N₁+2N₂+4N₄ and D=N₁+N₂+N₄.  
**5UP-MUR relationship:** Exact error accounting.

### PR-110-028 — Complete multiplier removes four fibers

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When u≥u*=floor(sqrt H), every admitted r is prime and A₄=0.  
**Arithmetic proof / verification:** The full small-prime sieve forces primality of r≤H; a short endpoint then has one ordered q<r.  
**5UP-MUR relationship:** Track C prime-supported shell.

### PR-110-029 — Complete long sieve removes four fibers

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** When w=z, every admitted t=(E−qr)/s>H is prime and A₄=0.  
**Arithmetic proof / verification:** The cube-root cofactor bound t<z² and complete p≤z sieve identify prime t and a unique long tail factor s.  
**5UP-MUR relationship:** Track C cube-depth collapse.

### PR-110-030 — Four-owner factor-pair equation

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every M=4 pair has a unique oriented representation E=mq₁q₂+ns₁s₂ with q₁<q₂, s₁<s₂, all in Q.  
**Arithmetic proof / verification:** Exactly two short owners on one endpoint and two long owners on the other; both multipliers are below z.  
**5UP-MUR relationship:** 5UP multiplier pair geometry.

### PR-110-031 — Four-owner multiplier bounds

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** Every four-owner representation satisfies odd 3≤m,n<z, q₂<mq₁, mq₂≤H and ns₁>H.  
**Arithmetic proof / verification:** Strict short-owner and long-owner inequalities and the product bound d<E.  
**5UP-MUR relationship:** Physical placement inequalities.

### PR-110-032 — Four-owner disjoint supports

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The two tail-prime pairs in a four-owner representation are disjoint; gcd(q₁q₂,s₁s₂)=1.  
**Arithmetic proof / verification:** A shared prime would divide E and invoke exceptional prime support on composite r.  
**5UP-MUR relationship:** Resonance-free generic CRT.

### PR-110-033 — Unique four-owner CRT root

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** For A=q₁q₂ and B=s₁s₂, m≡E A⁻¹ (mod B), and the interval 3≤m<z<B contains at most one solution.  
**Arithmetic proof / verification:** Reduce E=mA+nB modulo B; use coprimality and the residue-period inequality.  
**5UP-MUR relationship:** Generic CRT physical-prefix uniqueness.

### PR-110-034 — Exact four-owner root predicate

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** The CRT root produces a four-owner pair precisely when m and n=(E−mA)/B satisfy the short/long inequalities, oddness, and gcd(m,P_u)=gcd(n,P_w)=1.  
**Arithmetic proof / verification:** The owner multiplication and long-cofactor conditions reconstruct all four retained triples.  
**5UP-MUR relationship:** Exact N₄ CRT enumerator.

### PR-110-035 — Geometric four-owner ceiling

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** N₄≤U₄^geom(E,u), the count of odd m with 3≤m<z, q₂<mq₁, mq₂≤H and gcd(m,P_u)=1 summed over q₁<q₂∈Q.  
**Arithmetic proof / verification:** Map every four-owner pair to its unique double-short (q₁,q₂,m) and retain all potential complementary endpoints.  
**5UP-MUR relationship:** Target-only 5UP multiplier span.

### PR-110-036 — Hybrid fourth-order envelope

**Classification:** UNIVERSAL—TO INFINITY  
**Statement:** D_phys≤min(A₁−ceil(A₂/2), A₁−A₂+3U₄^geom).  
**Arithmetic proof / verification:** Combine the quadratic bound, exact identity and geometric upper bound on A₄.  
**5UP-MUR relationship:** Physical-quotient capacity improvement.

### PR-110-037 — Universal quadratic capacity certificate

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement:** For every even E≥6 and admissible u,w: L₂(E)>K(E)+A₁−ceil(A₂/2) implies G(E)>0.  
**Arithmetic proof / verification:** Use C_z=K+N21large, N21large≤D_phys and the quadratic upper envelope.  
**5UP-MUR relationship:** Track F positive Goldbach carrier.

### PR-110-038 — Universal hybrid capacity certificate

**Classification:** UNIVERSAL CONDITIONAL—TO INFINITY  
**Statement:** For every admissible E,u,w: L₂(E)>K(E)+min(A₁−ceil(A₂/2), A₁−A₂+3U₄^geom) implies G(E)>0.  
**Arithmetic proof / verification:** Physical carrier capacity is bounded by the hybrid expression and G=L₂−C_z.  
**5UP-MUR relationship:** Track BC/F Goldbach margin.

### PR-110-039 — Direct audit population

**Classification:** FINITE CERTIFICATE  
**Statement:** Direct physical enumeration certifies 512 exact even targets and 4,059 selected cutoff rows.  
**Arithmetic proof / verification:** Run Batch_110_Direct_Collision_Moments.csv; each row reconstructs predecessor raw and physical counts.  
**5UP-MUR relationship:** Bounded arithmetic custody.

### PR-110-040 — Independent CRT moment agreement

**Classification:** FINITE CERTIFICATE  
**Statement:** Independent CRT progression enumeration matches 4,059 physical collision rows and 44,649 compared numeric fields.  
**Arithmetic proof / verification:** Compare eleven collision fields row by row with Batch_110_Independent_CRT_Collision_Moments.csv.  
**5UP-MUR relationship:** Second implementation verification.

### PR-110-041 — Independent four-owner multiplier oracle

**Classification:** FINITE CERTIFICATE  
**Statement:** A direct (q₁,q₂,m) factorization count matches 157 four-owner cutoff rows.  
**Arithmetic proof / verification:** Separate multiplier-geometry enumeration reconstructs N₄ from endpoint factorization.  
**5UP-MUR relationship:** Track C owner validation.

### PR-110-042 — Independent four-prime CRT product oracle

**Classification:** FINITE CERTIFICATE  
**Statement:** The prime-pair-product join matches 45 four-owner cutoff entries across E=100,000;1,000,000;2,000,000;5,000,000;10,000,000.  
**Arithmetic proof / verification:** Enumerate candidate q₁q₂m and ns₁s₂ products and verify unique CRT phase.  
**5UP-MUR relationship:** Generic CRT validation.

### PR-110-043 — Quadratic shape census

**Classification:** FINITE CERTIFICATE  
**Statement:** For the 512 audited even targets, the quadratic envelope certifies a positive margin at u=w=0 for 500 targets.  
**Arithmetic proof / verification:** Read positive_quadratic_00 in the direct audited summary; compare independently to CRT summary.  
**5UP-MUR relationship:** Finite adaptive-cutoff evidence.

### PR-110-044 — 100,000 unfiltered quadratic certificate

**Classification:** FINITE CERTIFICATE  
**Statement:** At E=100,000 and (u,w)=(0,0): A₁=939, A₂=145, quadratic upper=866, L₂=913, K=18, margin=+29.  
**Arithmetic proof / verification:** Integer subtraction 913−18−866=29 and direct/CRT row agreement.  
**5UP-MUR relationship:** Physical-capacity numerical fixture.

### PR-110-045 — 1,000,000 cutoff-5 certificate

**Classification:** FINITE CERTIFICATE  
**Statement:** At E=1,000,000, u=5,w=0: quadratic upper=5,457 and K=132; L₂=6,328 gives margin +739.  
**Arithmetic proof / verification:** Exact audited row arithmetic 6328−132−5457=739.  
**5UP-MUR relationship:** Asymmetric multiplier cutoff fixture.

### PR-110-046 — 10,000,000 cutoff-11 certificate

**Classification:** FINITE CERTIFICATE  
**Statement:** The quadratic certificate at E=10,000,000 has a positive cutoff-11 margin; the exact physical certificate has a positive cutoff-7 margin.  
**Arithmetic proof / verification:** Read the cutoff rows and compare first successful enumerated u values.  
**5UP-MUR relationship:** Placement-sensitive cutoff selection.

### PR-110-047 — 56,000,002 terminal quadratic certificate

**Classification:** FINITE CERTIFICATE  
**Statement:** At E=56,000,002 and u=86,w=0, L₂=150,480, K=1,647, quadratic upper=122,855 and margin=+25,978.  
**Arithmetic proof / verification:** Integer subtraction 150480−1647−122855=25978, with independent CRT match.  
**5UP-MUR relationship:** High-range stress fixture.

### PR-110-048 — Geometric-four ceiling validation

**Classification:** FINITE CERTIFICATE  
**Statement:** U₄^geom bounds N₄ in all 4,059 audited rows and returns exact zero where double-short multipliers are absent.  
**Arithmetic proof / verification:** Evaluate Batch_110_Geometric_Quadruple_Ceiling.csv against the direct four-owner counts.  
**5UP-MUR relationship:** Target-only multiplier ceiling.

### PR-110-049 — Research source lineage

**Classification:** SOURCE CUSTODY  
**Statement:** The batch incorporates the original Batch 109 owner-cutoff and certificate-comparison data as read-only snapshots.  
**Arithmetic proof / verification:** Source byte hashes, filenames, and archive membership are recorded in the SHA-256 registry.  
**5UP-MUR relationship:** ProjectReview research custody.

### PR-110-050 — Lean kernel handoff

**Classification:** DEFINED METHOD  
**Statement:** The staged V69/Track BC handoff formalizes physical fiber ≤4, spectrum {0,1,2,4}, fourth-order identity, geometric upper bound and the conditional Goldbach certificate.  
**Arithmetic proof / verification:** Lean theorem interfaces and dependency order appear in Batch_110_Lean_Handoff.md.  
**5UP-MUR relationship:** Tracks A, B, C, BC, F.

## Closure and Lean integration target

The next uniform construction is explicit functions u(E), w(E), a certified lower envelope L_min(E)≤L₂(E) and an upper estimate U_max(E)≥K(E)+U₂(E;u(E),w(E)), with an explicit E₀ and a proof L_min(E)>U_max(E) for all even E≥E₀. The remaining finite interval [4,E₀) is the target of independent exact arithmetic certification. The fourth-order CRT uniqueness formula offers an additional placement-sensitive route to estimating N₄.

**Formal stage:** arithmetic derivations and finite computations verified here; Lean interfaces are staged for integration, compilation and explicit axiom audits in the user's kernel.

**Source registry:** `Batch_110_Source_Registry.json`; independent `Batch_110_Direct_Collision_Moments.csv`, `Batch_110_Independent_CRT_Collision_Moments.csv`, `Batch_110_Multiplier_Quadruple_Oracle.csv`, `Batch_110_Independent_FourPair_CRT.csv`, and `Batch_110_Geometric_Quadruple_Ceiling.csv`. Original Batch 109 files remain unchanged.
