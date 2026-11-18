# Batch 115 — Dual CRT Prime-Axis Dispersion and Exact Semiprime Excess

**Project:** 5UP-MUR-Space, Batches 101–115, Tracks A/B/C/BC/F.  
**Scope:** universal arithmetic over all admissible even E>=6, one universal Goldbach conditional certificate, bounded independent audits, and Lean/V71 handoff.  
**Provenance:** B114 sources used as read-only reference.  
**Date:** 2026-10-16 (project local).

## Executive mathematical result

Batch 114 enumerated generic owner triples by prime q and multiplier r, then recorded exact signed CRT discrepancies. Batch 115 transposes the same triples and counts the short prime owner q inside a physical residue interval for each s,r. This yields an *exact independent enumeration*, an auxiliary prime-axis small-factor sieve, and a semiprime correction when v^3>=H.

For E even >=6, define z=ceil_cuberoot(E), H=floor(sqrt(E-3)) and Q={p prime:z<p<=H}. Fix s∈Q with s∤E, and odd r in (z,H] coprime to s. Let

    C_s=E-s(H+1),  B_{s,r}=min(r-1, floor(C_s/r)).

Then the generic owner triple condition is exactly

    z<q<=B_{s,r},  q prime,  q ≡ E*(r^-1) (mod s).

Sum over eligible (s,r) to obtain N_gen^raw(E). The transposition is a bijection for every even E>=6, regardless of sign or size of the CRT phase remainder. The exceptional s|E branch stays in the inherited exception term R, never in the generic sum.

## Universal auxiliary q-axis sieve

For 0<=v<=v_star=floor(sqrt H), replace prime q with integer q>z satisfying gcd(q,P_v)=1, with P_v the primorial through v. Call the count U115(E;v). Universally:

    N_gen^raw(E) <= U115(E;v2) <= U115(E;v1)   (v1<=v2)
    U115(E;v_star) = N_gen^raw(E).

For fixed (s,r), write a=E*r^-1 (mod s); its rough q-population has the exact squarefree Möbius representation

    U_{s,r}(v) = sum_{d|P_v} mu(d) · #{z<q<=B_{s,r}:q≡a (mod s),d|q}.

Because gcd(s,d)=1, each summand is one physical residue-class floor count modulo sd. This is an exact statement even when sd exceeds the interval length. It is naturally compatible with the V71 C5 inverse laws, C6 signed interval floors and planned C10 residue-cap work.

## Exact semiprime excess theorem

Define J_v(E)=U115(E;v)-N_gen^raw(E). This is exactly the total number of v-rough *composite* short-owner integers q counted with their admissible physical (s,r) incidences.

If v^3>=H, each such q has exactly two prime factors counted with multiplicity. Consequently

    J_v(E)=J_v^square(E)+J_v^mixed(E),

where the disjoint species are q=p² and q=p*t, p<t, with p,t prime>v, respectively. For an ordered p<=t, the prime t lies in the exact integer window

    max(p, floor(z/p)+1) <= t <= floor(B_{s,r}/p),

and obeys t ≡ E*(p*r)^-1 (mod s). This uses the **actual physical prefix**, not an average-density approximation. The two populations link to V71 C7's accepted prime-square and mixed-semiprime interval specifications.

## Conditional capacity and margin identity

In the inherited B114 nomenclature, A1=N_gen^raw-F+R, where F is the exact generic sieve-removal count and R the retained exceptional owner count. Let K denote the fixed square/double-semiprime correction, and let C_ext be the certified external shared-short collision credit. At u>=u_dagger, the universal inequality

    L2-K-U115(E;v)+F-R+C_ext > 0   ==>  G(E)>0

holds under the precise inherited small-sieve and physical carrier guards. Write M_star=L2-K-A1+C_ext. Then the stronger exact quantitative relation is

    M_v=M_star-J_v(E).

This measures exactly the cost of leaving composite q candidates in the auxiliary sieve, rather than attributing the difference to an unproved distribution heuristic.

## Bounded independent certification

| Even E | u | first positive v | first margin | complete v* | complete external margin |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 4 | 2 | +3 | 9 | +88 |
| 100,000 | 5 | 5 | +130 | 17 | +472 |
| 1,000,000 | 9 | 13 | +618 | 31 | +1,903 |
| 2,000,000 | 11 | 17 | +1120 | 37 | +3,268 |
| 5,000,000 | 12 | 23 | +2502 | 47 | +5,444 |
| 10,000,000 | 14 | 29 | +3538 | 56 | +10,160 |
| 56,000,002 | 19 | none | — | 86 | -13,057 |
| 56,000,002 | 29 | 73 | +103 | 86 | +379 |

The eight configurations comprise seven E values and two u values at E=56,000,002. On seven configurations the complete-cutoff margin is strictly positive; the remaining stress configuration at u=19 has exact margin -13,057. The successful E=56,000,002 row at u=29 first becomes positive at v=73 (+103), while the exact complete margin is +379 at v_star=86.

The independent audit has 123 prime-axis rows, 1964 generic per-s rows, 4,068,443 eligible (s,r) root queries, 413 q-first inverse checks across 49 owner phases, and 42 square/mixed factorization checks. All compared exact counts agree.

The grouped B114 reference has one additional zero-valued exceptional-prime row at s=613 for E=56,000,002; B115 correctly omits this from its nonresonant groups. All nonzero contributions and final totals match exactly.

## Operating parameters and limitations

Runs are bounded and restartable, with no memory allocation on scale E: the dual primality sieve is only constructed to H=floor(sqrt(E-3)), and group scans are processed per s. The historic host controls remain <=570 s and <=7.5 GiB process-group PSS, leaving 1 GiB reserve, with two Lean threads. These Python computations are arithmetic audits, not Lean-accepted theorems. No existing Google Drive research file was modified.

**Universality:** the transpose bijection, roughness monotonicity, full-cutoff prime recovery, semiprime excess decomposition, Möbius/CRT floor identities and conditional capacity implications hold for all targets in their domains. **Finiteness:** all numerical cutoff successes above are established for the eight named configurations. An unconditional strict margin for all sufficiently large E requires independently proved uniform residue-cap and carrier/credit-floor estimates.

## Latest LedgerLog integration

The latest inspected `LedgerLog/2026-10-16` handoff reports V71 C9 host accepted as an isolated stage: 151 core and four separate importing consumer axiom reports, preserved V70 parent, and `installed=false`. It transfers the midpoint countercase equivalence to even targets while retaining the all-midpoint strict-margin hypothesis. C10 plans exact native residue upper caps and excludes replacing varying prime tests with an unqualified fixed-period heuristic.

**Primary latest source:** https://drive.google.com/file/d/1YA2_lya8-eL4gf47XXgWwOoCobelPT63/view

**Predecessor B114:** https://drive.google.com/file/d/10RlFew_YwXO_-tQgLgWcylk3uYO-CvdW/view

## Batch 116 mathematical target

Prove a physical-prefix residue upper bound for the transposed q progression that is uniform over E,s,r and strong enough to control U115(E;v), while independently bounding L2, generic sieve removals and collision credit. Develop the semiprime square/mixed corrections with native C7 interval terms and stage the unconditional arithmetic lemmas against C9/C10. Preserve the explicit threshold E0 and separately certify [4,E0).

## 50 numbered findings

### B115-001 — Even target and root domain

**UNIVERSAL—TO INFINITY**. For each even E>=6, z=ceil_cuberoot(E), H=floor_sqrt(E-3), and Q consists of primes z<p<=H. E=4 is the separate 2+2 base. **Derivation/verification:** Definitions fix the physical multiplier domain for every admissible target. **Project relation:** A/BC.

### B115-002 — Tail-prime scarcity

**UNIVERSAL—TO INFINITY**. Every d with 0<d<E contains at most two Q-prime factors counted with multiplicity. **Derivation/verification:** Three Q factors have product >z^3>=E. **Project relation:** C/PrimeEX.

### B115-003 — Generic target split

**UNIVERSAL—TO INFINITY**. For s in Q with s not dividing E, an admissible long cofactor owner obeys s | (E-qr), q in Q, q<r<=H, and r odd. **Derivation/verification:** This is the inherited generic B114 owner predicate, excluding exceptional resonant branches. **Project relation:** B/BC.

### B115-004 — Long cofactor lower inequality

**UNIVERSAL—TO INFINITY**. For s>0, t=(E-qr)/s>H implies qr<=E-s(H+1). **Derivation/verification:** Multiply the strict integer inequality t>=H+1 by s. **Project relation:** BC/C7.

### B115-005 — Transposed prime-owner cap

**UNIVERSAL—TO INFINITY**. For fixed s,r, eligible q obey z<q<=B_{s,r}=min(r-1,floor((E-s(H+1))/r)). **Derivation/verification:** Combine q<r with qr<=E-s(H+1). **Project relation:** A/BC.

### B115-006 — Nonempty cap necessary condition

**UNIVERSAL—TO INFINITY**. If B_{s,r}<=z, no eligible q exists. **Derivation/verification:** The strict short-owner floor z<q conflicts with q<=B. **Project relation:** BC.

### B115-007 — Odd multiplier interval

**UNIVERSAL—TO INFINITY**. The transposed index runs over odd integers z<r<=H, with r coprime to s when s does not divide E. **Derivation/verification:** If s divides r and qr is divisible by s, the congruence forces s|E, contrary to the generic hypothesis. **Project relation:** B/C5.

### B115-008 — Cofactor inversion

**UNIVERSAL—TO INFINITY**. For gcd(r,s)=1, s | (E-qr) iff q ≡ E*r^{-1} (mod s). **Derivation/verification:** Multiplicative inverse cancellation in the field Z/sZ; s is prime. **Project relation:** A/C5.

### B115-009 — Prime-source representation

**UNIVERSAL—TO INFINITY**. The generic raw CRT count equals the sum over s in Q, s∤E and eligible odd r of primes q in (z,B_{s,r}] satisfying q≡E*r^{-1} mod s. **Derivation/verification:** Swap the two indices in the same finite set of generic owner triples. **Project relation:** BC/C10.

### B115-010 — Physical duality bijection

**UNIVERSAL—TO INFINITY**. The q-first and r-first counts of generic owner triples are exactly equal. **Derivation/verification:** Identity maps (s,q,r) to itself; both finite descriptions impose identical inequalities and congruence. **Project relation:** BC/F.

### B115-011 — Owner-prime exception exclusion

**UNIVERSAL—TO INFINITY**. The possibility q=s is absent from the transposed generic count when s∤E. **Derivation/verification:** q=s forces E-qr≡E (mod s), which cannot vanish. **Project relation:** B/C5.

### B115-012 — Auxiliary prime-axis rough set

**UNIVERSAL—TO INFINITY**. For 0<=v<=floor(sqrt H), define U_115(E;v) by replacing prime q with z<q<=B and gcd(q,P_v)=1. **Derivation/verification:** This is an exact finite set/cardinality definition with P_v product of primes <=v. **Project relation:** A/C10.

### B115-013 — Auxiliary monotonicity

**UNIVERSAL—TO INFINITY**. v1<=v2 implies U_115(E;v2)<=U_115(E;v1). **Derivation/verification:** P_v1 divides P_v2, so the later roughness test only removes candidates. **Project relation:** BC.

### B115-014 — Prime-axis upper envelope

**UNIVERSAL—TO INFINITY**. The generic prime count N_gen^raw(E) is bounded above by U_115(E;v). **Derivation/verification:** Every prime q>z>v is coprime to P_v. **Project relation:** BC/F.

### B115-015 — Complete rough cutoff

**UNIVERSAL—TO INFINITY**. At v_star=floor(sqrt H), U_115(E;v_star)=N_gen^raw(E). **Derivation/verification:** Every composite q<=H has a prime factor at most floor(sqrt H); primes q>z survive. **Project relation:** A/BC.

### B115-016 — Small-prime cutoff scale

**UNIVERSAL—TO INFINITY**. For E>=6, sqrt H<z whenever Q is nonempty, so v_star<z. **Derivation/verification:** H<=sqrt(E), hence sqrt H<=E^(1/4)<E^(1/3)<=z for E>1. **Project relation:** A/C4.

### B115-017 — Root class cardinality

**UNIVERSAL—TO INFINITY**. For each coprime r,s, the q congruence has exactly one class modulo s. **Derivation/verification:** E*r^{-1} gives the unique class. **Project relation:** C5/BC.

### B115-018 — Raw q-prefix formula

**UNIVERSAL—TO INFINITY**. For q≡a (mod s), z<q<=B, the exact integer class population is floor((B-a)/s)-floor((z-a)/s) for B>=z. **Derivation/verification:** Subtract two infinite arithmetic-progression prefixes; negative floors are valid. **Project relation:** A/C6.

### B115-019 — Möbius exact q-sieve

**UNIVERSAL—TO INFINITY**. The rough progression count equals sum_{d|P_v} mu(d) times the class count subject to d|q. **Derivation/verification:** Inclusion-exclusion expresses 1_{gcd(q,P_v)=1}. **Project relation:** A/C10.

### B115-020 — CRT coprimality of wheel

**UNIVERSAL—TO INFINITY**. For s∈Q, any d|P_v satisfies gcd(d,s)=1, hence a unique residue class modulo sd solves q≡a mod s and q≡0 mod d. **Derivation/verification:** s>z>v and d has prime factors <=v. **Project relation:** A/C5.

### B115-021 — Exact signed floor CRT wheel

**UNIVERSAL—TO INFINITY**. The inclusion-exclusion counts can be evaluated through integer floors modulo sd with physical endpoints z and B_{s,r}. **Derivation/verification:** Use unique CRT residues from the preceding theorem and signed interval-floor counts. **Project relation:** BC/C6.

### B115-022 — Prime-axis slack definition

**UNIVERSAL—TO INFINITY**. The excess J_v(E)=U_115(E;v)-N_gen^raw(E) is a nonnegative integer and is nonincreasing in v. **Derivation/verification:** Set difference counts composite rough q with their physical owner multiplicity. **Project relation:** BC/C.

### B115-023 — Local completeness criterion

**UNIVERSAL—TO INFINITY**. If B_{s,r}<p_+(v)^2 where p_+(v) is the least prime greater than v, every eligible v-rough q in the cell is prime. **Derivation/verification:** A composite with no factor <=v has two factors each >=p_+(v), so its product is at least p_+(v)^2. **Project relation:** A/C.

### B115-024 — No deep rough factorization

**UNIVERSAL—TO INFINITY**. If v^3>=H, a composite q<=H with gcd(q,P_v)=1 has exactly two prime factors counted with multiplicity. **Derivation/verification:** Three factors all greater than v would have product >v^3>=H. **Project relation:** C/PrimeEX.

### B115-025 — Semiprime excess partition

**UNIVERSAL—TO INFINITY**. For v^3>=H, J_v(E)=J_v^square(E)+J_v^mixed(E), counting q=p^2 and q=pt, p<t, respectively, with p,t>v. **Derivation/verification:** Unique factorization yields disjoint square and mixed species. **Project relation:** A/C7.

### B115-026 — Prime-square excess

**UNIVERSAL—TO INFINITY**. The square contribution counts admissible CRT triples with q=p^2, p prime>v, and z<p^2<=B_{s,r}. **Derivation/verification:** Specialize the exact slack population to equal prime factors. **Project relation:** C7.

### B115-027 — Mixed semiprime excess

**UNIVERSAL—TO INFINITY**. The mixed contribution counts admissible CRT triples with q=pt, v<p<t prime, and z<pt<=B_{s,r}. **Derivation/verification:** Specialize the factorization and order the two distinct prime factors. **Project relation:** C7.

### B115-028 — Cofactor inverse in excess

**UNIVERSAL—TO INFINITY**. For p,t,s prime with s∤E and s∤pr, q=pt obeys q r≡E (mod s) iff t≡E(pr)^{-1} (mod s). **Derivation/verification:** All factors p,r invertible modulo s; apply modular cancellation. **Project relation:** C5/C7.

### B115-029 — Cofactor physical quotient window

**UNIVERSAL—TO INFINITY**. A semiprime q=pt contributes precisely when max(p, floor(z/p)+1)<=t<=floor(B_{s,r}/p), with p<=t. **Derivation/verification:** Divide the strict lower and weak upper product inequalities by p>0 and retain ordering. **Project relation:** A/C7.

### B115-030 — Exact semiprime incidence weights

**UNIVERSAL—TO INFINITY**. Each composite q has one unordered prime-factor pair p<=t; each valid (s,r) produces exactly one excess incidence. **Derivation/verification:** Fundamental theorem of arithmetic and indexed-triple bijection. **Project relation:** C/BC.

### B115-031 — Exact raw-to-sieved ownership

**UNIVERSAL—TO INFINITY**. At inherited multiplier cutoff u and cofactor cutoff w, A1=N_gen^raw-F_{u,w}+R_{u,w}, with F generic sieve removals and R exact exceptional retained triples. **Derivation/verification:** Partition raw generic owner positions into removed/retained and add exceptional families; inherited B114 identity. **Project relation:** BC.

### B115-032 — Exact margin transfer

**UNIVERSAL—TO INFINITY**. Define M_star=L2-K-A1+C_ext. Then M_v=M_star-J_v(E). **Derivation/verification:** Substitute U_115=N_gen^raw+J_v into the B114 external-only capacity expression. **Project relation:** F/BC.

### B115-033 — Positive margin certificate

**UNIVERSAL CONDITIONAL—TO INFINITY**. For u>=u_dagger and a valid cofactor cutoff, L2-K-U_115(E;v)+F-R+C_ext>0 implies the physical Goldbach count G(E)>0. **Derivation/verification:** U_115 upper bounds generic raw owners; B113–B114 external collision credits are sound; use G=L2-C_z and compensated capacity. **Project relation:** F.

### B115-034 — Constructive cutoff selection

**UNIVERSAL CONDITIONAL—TO INFINITY**. If explicit functions u(E),w(E),v(E), E0 and verified bounds make the B115 margin positive for every even E>=E0, plus the finite complement is certified, strong Goldbach follows. **Derivation/verification:** Apply the previous implication to each target and use the E=4 base case. **Project relation:** F/V71.

### B115-035 — Seven-target prime-axis equality

**FINITE CERTIFICATE**. Seven tested targets E=10000,100000,1000000,2000000,5000000,10000000,56000002 match the inherited exact raw CRT count at v_star. **Derivation/verification:** Independent dual per-s rows reconciled to B114 grouped-phase inputs. **Project relation:** BC.

### B115-036 — Eight multiplier configurations

**FINITE CERTIFICATE**. The census includes eight (E,u,w) records, with two different u values at E=56000002. **Derivation/verification:** See Batch_115_Certificate_Census.csv and each E cutoff CSV. **Project relation:** BC.

### B115-037 — 123 prime-axis cutoff records

**FINITE CERTIFICATE**. All 123 computed cutoff rows satisfy monotonicity, nonnegative excess, and exact complete-cutoff recovery. **Derivation/verification:** Independent finalize audit of seven target CSVs. **Project relation:** BC.

### B115-038 — 413 inverse progression checks

**FINITE CERTIFICATE**. A separate q-first CRT oracle matched 413 s-v combinations from 49 selected owner phases. **Derivation/verification:** Independent modular inversion program and saved CSV. **Project relation:** C5.

### B115-039 — 42 semiprime excess checks

**FINITE CERTIFICATE**. A factorization-based oracle exactly reproduced square-plus-mixed overcount on 42 target-cutoff records. **Derivation/verification:** Separate q-first factoring and odd root progression computation. **Project relation:** C7.

### B115-040 — Smallest success at E=10000

**FINITE CERTIFICATE**. With u=4,w=0, v=2 yields the first positive tested dual margin +3; v_star=9 yields +88. **Derivation/verification:** Exact census and prime-stage progression. **Project relation:** F.

### B115-041 — Intermediate successes E=100000 to 2000000

**FINITE CERTIFICATE**. At E=100000,1000000,2000000, first successful v are 5,13,17, with margins +130,+618,+1120. **Derivation/verification:** Exact cutoff stage census and cross-audits. **Project relation:** F.

### B115-042 — Intermediate successes E=5000000 and 10000000

**FINITE CERTIFICATE**. First successful v are 23 and 29, with margins +2502 and +3538 at the recorded u cutoffs. **Derivation/verification:** Exact cutoff stage census and cross-audits. **Project relation:** F.

### B115-043 — Large-target 56-million cutoff

**FINITE CERTIFICATE**. For E=56000002,u=29,w=0, first successful v=73 with +103; v_star=86 gives +379. **Derivation/verification:** Exact cutoff stage census; factorization oracle confirms excess=276 at v=73. **Project relation:** F.

### B115-044 — Structural-only cutoff countercheck

**FINITE CERTIFICATE**. For E=56000002,u=19,w=0, even v_star=86 yields margin -13057. **Derivation/verification:** Exact archived B114 base margin and verified zero excess at v_star. **Project relation:** BC.

### B115-045 — Independent grouped-phase reconciliation

**FINITE CERTIFICATE**. Seven per-s prime-axis lists sum to 1965 inherited B114 phase groups (one zero-valued resonant group is intentionally omitted in the new generic ledger). **Derivation/verification:** Rational predecessor rows compared to both counting orders. **Project relation:** BC.

### B115-046 — Four-million physical root queries

**FINITE CERTIFICATE**. The transposed enumerator processed 4,068,443 eligible s-r residue queries in the bounded seven-target study. **Derivation/verification:** Sum of per-target source metadata; limit is finite, not universal. **Project relation:** BC.

### B115-047 — LedgerLog native receiving baseline

**DEFINED METHOD / SOURCE CUSTODY**. C9 accepted staged host receipt: 151 core and four consumer reports with permitted foundations; protected V70 parent unchanged, installed=false. **Derivation/verification:** 2026-10-16 LedgerLog C9 acceptance and C10 planning handoff. **Project relation:** V71.

### B115-048 — C10 interoperability map

**DEFINED METHOD / SOURCE CUSTODY**. Transposed CRT modulus-s finite q prefixes and semiprime excess support C10 native residue caps and C7 upper/lower species interval bridges; formal adaption is staged. **Derivation/verification:** Theorem-to-module mapping in Lean handoff; no new Lean build is claimed. **Project relation:** A/BC.

### B115-049 — Predecessor source custody

**DEFINED METHOD / SOURCE CUSTODY**. Original B114 report, theorem register, Lean handoff, and ZIP remain read-only; reproduce from versioned snapshots and hashes. **Derivation/verification:** SHA-256 package registry and ZIP integrity audit. **Project relation:** Research custody.

### B115-050 — Subsequent analytic objective

**DEFINED METHOD / SOURCE CUSTODY**. Derive a target-uniform bound on prime-residue progressions and on the carrier/collision terms, obtaining L_min(E)>U_max(E) above an explicit E0. **Derivation/verification:** Explicit project plan, with all-target strict inequality retained as a research objective. **Project relation:** F/V71.

