# Batch 116 — Physical Prime-Residue Caps and Constructive Semiprime-Factor Credits

**Project:** 5UP-MUR-Space / Batches 101–116; Tracks A/B/C/BC/F; receiving Lean V71 chain.  
**Arithmetic domain:** every even E≥6, with E=4 handled by 2+2.  
**Result classes:** universal exact arithmetic; universal conditional certificates; bounded independent arithmetic audits; source custody; staged Lean handoff.  
**New publication rule:** source files read-only; additive batch and MathReview checkpoints.

## Executive result

For E even≥6 set z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={prime s:z<s≤H}, P_v=product of primes≤v. Define W_E(q) as the **exact** number of generic external long-prime CRT placements (s,r) for integer short candidate z<q≤H, with s∈Q, s∤E, r odd, q<r≤H, s∣E−qr and (E−qr)/s>H. These are q-first physical weights, not an averaged density.

For 0≤v≤floor(sqrt H), let U115(E;v)=Σ_{q>z, q≤H, gcd(q,P_v)=1}W_E(q). Let S_v be the weighted prime-square subpopulation, and let M_(v,b) be the weighted mixed-semiprime subpopulation with smallest prime p in (v,b], p≤sqrt H. Define

\[\boxed{U_{116}(E;v,b)=U_{115}(E;v)-S_v(E)-M_{(v,b)}(E).}\]

\[\boxed{N_{\mathrm{gen}}^{\mathrm{raw}}(E)\le U_{116}(E;v,b)\le U_{115}(E;v).}\]

The precise residual difference is the weighted population of higher composites plus mixed semiprimes whose least factor exceeds b. The inequality is universal, with every actual physical and CRT guard retained. At v³≥H and b=floor(sqrt H), the correction is exact.

## Exact signed phase and factorization formula

For s∈Q with s∤E, put C_s=E−s(H+1). With s∤q, let beta be the unique odd representative of E·q^(-1) mod s, modulo 2s. For C_s>0 and R=min(H,floor(C_s/q))>q,

\[W_E(q)=\sum_s\left(\left\lfloor\frac{R-\beta}{2s}\right\rfloor-\left\lfloor\frac{q-\beta}{2s}\right\rfloor\right),\]

where the sum contains only the permitted s with nonempty intervals; each other summand is zero. The formula is an exact count, including periods longer than the physical interval.

For each q, use the complete prime-factor partition of its physical weight: genuine prime, prime-square, mixed semiprime, or higher-factor composite. This is a **partition of candidate q values**; multiple physical owner placements remain counted with their exact multiplicities W_E(q).

## Universal compensated Goldbach implication

Preserve the inherited B114/B115 definitions and guards for L2, K, F, R and C_ext at the constructive collision-collapse multiplier cutoff u≥u_dagger. The certificate is

\[\boxed{L_2-K-U_{116}(E;v,b)+F-R+C_{\mathrm{ext}}>0\ \Longrightarrow\ G(E)>0.}\]

Writing M* for the inherited exact external-only margin, the difference between M* and the B116 certified margin is exactly U116−N_gen^raw≥0. No independent global positive margin is inferred solely from this identity.

## Audited finite improvement

**Method:** A new q-first physical-weight implementation was compared against the inherited s/r-first B115 census; a second independent prime-product oracle computed square and mixed credits without using the weight file; direct triple loops covered 998 consecutive small even targets. Every produced result was checked arithmetically, not represented as Lean acceptance.

| Even target E | Constructive u | Earliest positive v with partial-factor credit | Least tested b at that v | Certified external-only margin | Remaining uncredited composite placements |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 4 | 2 | 2 | +21 | 67 |
| 100,000 | 5 | 2 | 11 | +7 | 465 |
| 1,000,000 | 9 | 3 | 23 | +96 | 1,807 |
| 2,000,000 | 11 | 5 | 17 | +770 | 2,498 |
| 5,000,000 | 12 | 5 | 29 | +1,101 | 4,343 |
| 10,000,000 | 14 | 5 | 41 | +696 | 9,464 |
| 56,000,002 | 29 | 17 | 73 | +229 | 150 |

- Full small-range oracle: **998 even targets, 4,534 cutoff records**, all direct CRT and category comparisons passed.
- Seven inherited large targets: **98 cutoff rows**, all exact raw counts agree with B115.
- Separate prime-product CRT oracle: **98 square/mixed credit comparisons**, all passed.
- Partial least-prime-factor frontier: **724 (E,v,b) records**, all disjointness and residual-slack identities passed.

## Constructive physical upper bound on the uncredited tail

At v³≥H, every uncredited composite q has the form pt with primes b<p<t, so q>(b)². If A=max(z+1,(floor(b)+1)²), then using only phase spacing 2s≥2(z+1):

\[0\le U_{116}-N_{\rm gen}^{\rm raw}\le |Q|\sum_{q=A}^{H-1}\left\lceil\frac{H-q}{2(z+1)}\right\rceil.\]

This is a fully explicit, target-only (but generally coarse) residual bound. In contrast the sharper finite records use exact phase and factorization credits; obtaining a universal strict margin requires a sufficiently strong joint upper cap and **independent** carrier/credit floors.

## Verified LedgerLog continuity

- Latest inspected `LedgerLog/2026-10-16`: C9 host accepted, 151 core and four consumer axiom reports, staged only; V70 parent unchanged.
- C10 native residue caps v1 actual host run **BUILD_FAILED** on the interval equivalence at `v71_c10_cofactor_placed_mem`, line 93. It is not accepted.
- C10 ProofFix1 changes only the failing proof body and was source prepared, awaiting the next host compilation at this checkpoint; accepted predecessor sources and original 56+6 proposal register remain unchanged.
- Sources: [C10 v1 failure / proof plan](https://drive.google.com/file/d/1qHlEpXHuvrjtAhRNPumnbNajTORg2R11/view); [ProofFix1 handoff](https://drive.google.com/file/d/1wmBF6wiFIQVjhpbZfktagIb2WHJnu4cm/view).

## Closure boundary and next mathematical task

**Established to infinity:** exact physical CRT weights, monotone rough cap, uniquely factored square/mixed credits, partial least-owner frontier, residual decomposition and the *conditional* capacity theorem.
**Finite arithmetic evidence:** specified E values and cutoffs only; no extrapolation beyond audited sets.
**Formal state:** B116 Lean interfaces proposed, not host compiled or axiom audited.
**Next target:** an independently established uniform residue/phase upper bound for the residual uncredited composite population together with independent V71 A6.11a carrier/credit floors and a strict target-independent sign proof for every even E≥E0. Keep the finite complement and E=4 base explicit.

## 50 numbered research findings

### B116-001 — Even physical domain

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** Let E≥6 be even, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and Q={s prime:z<s≤H}. All defined populations are finite.

**Proof or audit.** The endpoints and cutoffs are explicit integers; E=4 is separately 2+2.

### B116-002 — Empty tail domain

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If Q=∅, the generic external tail-owner population and all its weighted upper bounds vanish.

**Proof or audit.** Every generic owner triple contains a prime s∈Q.

### B116-003 — Physical cube bound

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For every E≥6, z^3≥E and H<z².

**Proof or audit.** H²≤E−3<E; for E≥6, H≤sqrt(E)≤E^(2/3)≤z² with strict inequality since E−3<E.

### B116-004 — External-root nonresonance

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For s∈Q with s∤E, s|E−qr implies s∤q and s∤r.

**Proof or audit.** Otherwise s would divide E.

### B116-005 — Long cofactor clipping

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For q,r,s>0 and t=(E−qr)/s integral, t>H iff qr≤C_s=E−s(H+1), subject to s|E−qr.

**Proof or audit.** Integer t>H iff t≥H+1; multiply by s.

### B116-006 — Odd CRT root

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For s∈Q, s∤E and s∤q, the congruence qr≡E (mod s) determines one odd residue beta modulo 2s.

**Proof or audit.** Invert q modulo s and use the unique parity lift because s is odd.

### B116-007 — Physical multiplier interval

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For fixed q,s the valid odd multiplier r lies in [q+1,R_qs], R_qs=min(H,floor(C_s/q)), and its residue is beta mod 2s.

**Proof or audit.** Combine q<r≤H, long-cofactor clipping and the CRT root.

### B116-008 — Empty interval convention

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If C_s≤0 or R_qs≤q, the physical CRT root count is zero.

**Proof or audit.** No positive r>q satisfies qr≤C_s.

### B116-009 — Exact owner weight

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** Define W_E(q)=sum_{s∈Q,s∤E,s∤q} N_qs; for nonempty intervals, N_qs=max(0,floor((R_qs−beta)/(2s))−floor((q−beta)/(2s))).

**Proof or audit.** Count the arithmetic progression beta+2sk in (q,R_qs]; retain empty intervals as zero.

### B116-010 — Weight is nonnegative

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** Every W_E(q) is a nonnegative integer.

**Proof or audit.** It is a finite sum of exact cardinalities.

### B116-011 — Transposed count by q

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** The generic prime-supported CRT count N_gen^raw(E) equals sum_{q∈Q} W_E(q).

**Proof or audit.** Each generic triple has a unique short prime owner q; count by q instead of (s,r).

### B116-012 — Auxiliary roughness predicate

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For 0≤v≤floor(sqrt H), q survives the q-axis sieve iff gcd(q,P_v)=1, with P_v=product of primes≤v.

**Proof or audit.** This is the definition of excluding every prime divisor≤v.

### B116-013 — Weighted auxiliary count

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** U115(E;v)=sum_{z<q≤H,gcd(q,P_v)=1}W_E(q).

**Proof or audit.** Transpose every surviving integer q candidate and sum its exact physical placement weight.

### B116-014 — Auxiliary capacity dominance

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** N_gen^raw(E)≤U115(E;v).

**Proof or audit.** Every prime q>z has gcd(q,P_v)=1 for v≤sqrt H<z.

### B116-015 — Auxiliary sieve monotonicity

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If v1≤v2≤sqrt H, U115(E;v2)≤U115(E;v1).

**Proof or audit.** Survival sets are nested; all weights are nonnegative.

### B116-016 — Complete auxiliary sieve

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For v*=floor(sqrt H), U115(E;v*)=N_gen^raw(E).

**Proof or audit.** Any composite q≤H has a prime divisor≤sqrt H; all primes q>z remain.

### B116-017 — Least prime factor partition

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** Each surviving composite q has a uniquely defined least prime divisor p>v.

**Proof or audit.** Unique factorization and the roughness predicate.

### B116-018 — Prime-square species

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** A surviving square semiprime is q=p², with prime p>v, z<p²≤H. Such q is never a prime.

**Proof or audit.** The square has two prime factors counted with multiplicity and unique root p.

### B116-019 — Mixed semiprime species

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** A surviving mixed semiprime is q=pt, primes v<p<t, z<pt≤H, with uniquely determined ordered factors.

**Proof or audit.** Take p=lpf(q); distinct-prime semiprimes have unique increasing factor order.

### B116-020 — Higher composite species

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** Any other surviving composite q has at least three prime factors counted with multiplicity.

**Proof or audit.** The only two-factor species are squares and distinct-prime products.

### B116-021 — Disjoint weighted species

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** U115=N_gen^raw+S_v+M_v+T_v, where S_v,M_v,T_v are weighted squares, mixed semiprimes and higher composites.

**Proof or audit.** Partition every surviving q according to its exact prime-factor multiplicity; sum W_E(q).

### B116-022 — Exact square CRT count

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** S_v=sum_{p prime>v,z<p²≤H} W_E(p²); each term uses the signed floor progression for r modulo 2s.

**Proof or audit.** Substitute q=p² in the exact weight formula, retaining q<s exceptions and physical clipping.

### B116-023 — Exact mixed CRT count

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** M_v=sum_{v<p<t primes,z<pt≤H}W_E(pt), with each ordered product counted once.

**Proof or audit.** Uniqueness of p<t avoids double counting; the same CRT placement formula holds.

### B116-024 — Partial first-owner credit

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** M_(v,b)=sum_{v<p≤min(b,sqrt H), t>p prime, z<pt≤H}W_E(pt) for v≤b≤sqrt H.

**Proof or audit.** Restrict the disjoint mixed species by least-prime factor p.

### B116-025 — Safe composite correction

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** U116(E;v,b)=U115(E;v)−S_v−M_(v,b) is an upper bound for N_gen^raw(E).

**Proof or audit.** The subtracted populations consist solely of retained, disjoint composites; the remaining candidates contain all genuine prime q.

### B116-026 — Upper-envelope comparison

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** N_gen^raw≤U116(E;v,b)≤U115(E;v).

**Proof or audit.** Apply the disjoint species identity and nonnegativity of both correction terms.

### B116-027 — Cutoff monotonicity

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For fixed b and admissible v1≤v2, U116(E;v2,b)≤U116(E;v1,b).

**Proof or audit.** The corrected set consists precisely of v-rough candidates excluding every eligible square and mixed semiprime with least factor≤b; nested survivors.

### B116-028 — Semiprime-frontier monotonicity

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For fixed v and b1≤b2≤sqrt H, U116(E;v,b2)≤U116(E;v,b1).

**Proof or audit.** The mixed-semiprime credit gains exactly the disjoint factors with b1<p≤b2.

### B116-029 — Exact frontier increment

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** U116(E;v,b1)−U116(E;v,b2)=sum_{b1<p≤b2, p>v, t>p prime,z<pt≤H}W_E(pt).

**Proof or audit.** Subtract definitions of the partial mixed-prime credits.

### B116-030 — Cubic composite collapse

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If v³≥H, T_v=0.

**Proof or audit.** Three prime factors each exceeding v yield product>v³≥H, contradicting q≤H.

### B116-031 — Complete semiprime frontier

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If v³≥H and b≥sqrt H (with v≤sqrt H), then U116(E;v,b)=N_gen^raw(E).

**Proof or audit.** T_v=0 and every mixed semiprime has least prime≤sqrt H, so all composite q are subtracted.

### B116-032 — Exact residual composite occupancy

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** U116−N_gen^raw=T_v+sum_{p>b,t>p prime,z<pt≤H}W_E(pt).

**Proof or audit.** Use the disjoint species identity; squares and all mixed species with p≤b have been removed.

### B116-033 — Geometric remaining mixed support

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If v³≥H, all residual mixed q satisfy q>(b)² and q≤H, so a residual mixed population requires b<sqrt H.

**Proof or audit.** Both prime factors satisfy t>p>b, yielding q> b².

### B116-034 — Universal physical residual ceiling

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** If v³≥H and b≤sqrt H, put A=max(z+1,(floor(b)+1)²); the residual satisfies 0≤U116−N_gen^raw≤|Q|·sum_{q=A}^{H−1}ceil((H−q)/(2(z+1))).

**Proof or audit.** Each q has at most |Q| long owners s; the number of r in (q,H] in one class modulo 2s is at most ceil((H−q)/(2s))≤ceil((H−q)/(2(z+1))). Empty sums are zero. This bound is generally coarse.

### B116-035 — Closed arithmetic tail sum

**UNIVERSAL—TO INFINITY** · Tracks A/C/BC

**Statement.** For m=2(z+1), N=max(H−A,0)=km+t, 0≤t<m, sum_{q=A}^{H−1}ceil((H−q)/m)=m·k(k+1)/2+(k+1)t.

**Proof or audit.** Set j=H−q from 1 to N and group consecutive runs of length m.

### B116-036 — Universal margin decomposition

**UNIVERSAL—TO INFINITY** · Tracks BC/F

**Statement.** Let M*=L2−K−N_gen^raw+F−R+C_ext be the inherited external-only margin. The B116 certified margin M(v,b)=L2−K−U116+F−R+C_ext satisfies M*=M(v,b)+(U116−N_gen^raw).

**Proof or audit.** Substitute the definitions and cancel common terms; all quantities retain the inherited physical restrictions.

### B116-037 — Goldbach conditional physical certificate

**UNIVERSAL CONDITIONAL—TO INFINITY** · Tracks B/BC/F

**Statement.** For E even≥6 and the inherited collision-collapse hypotheses u≥u_dagger(E), M(v,b)>0 implies G(E)>0.

**Proof or audit.** The inherited B113/B114 capacity inequality gives G≥L2−K−A1+C_ext, with A1=N_gen^raw−F+R. Replacing N_gen^raw with its verified upper U116 yields G≥M(v,b).

### B116-038 — 998-target direct census

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** 998 consecutive even targets E=6,8,...,2000; 4,534 (E,v) rows reproduce exact CRT multiplier counts and all disjoint prime-factor categories using direct enumeration.

**Proof or audit.** Direct (q,r,s) triple loops versus signed CRT floors, all checks passed.

### B116-039 — Seven large weighted censuses

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** For the seven inherited large targets, 98 prime-axis cutoff rows and 7 exact prime-supported raw populations equal Batch 115 values.

**Proof or audit.** New q-weight enumeration compared with all inherited B115 certificates.

### B116-040 — Independent factor-product oracle

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** 98 square and mixed-semiprime credit pairs agree across the seven large target censuses.

**Proof or audit.** Separate unique-prime-product generator and next-CRT-hit count, without consuming the q-weight table.

### B116-041 — Bounded partial semiprime frontier

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** 724 distinct (E,v,b) frontier records show monotonic correction and exact residual composite differences.

**Proof or audit.** Reconstruct from seven weighted owner ledgers; check identity against complete margin.

### B116-042 — E=100000 finite positive margin

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** E=100000: v=2, b=11, certified external margin +7.

**Proof or audit.** Source Batch_116_Best_Frontier.csv; direct inherited margin reconciled.

### B116-043 — E=1000000 finite positive margin

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** E=1000000: v=3, b=23, certified external margin +96.

**Proof or audit.** Source Batch_116_Best_Frontier.csv.

### B116-044 — E=5000000 finite positive margin

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** E=5000000: v=5, b=29, certified external margin +1101.

**Proof or audit.** Source Batch_116_Best_Frontier.csv.

### B116-045 — E=10000000 finite positive margin

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** E=10000000: v=5, b=41, certified external margin +696.

**Proof or audit.** Source Batch_116_Best_Frontier.csv.

### B116-046 — E=56000002 partial credit certificate

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** E=56000002 at u=29: v=17, b=73, square credit 11,711, mixed credit 205,478, certified external margin +229, residual uncredited composite weight 150; B115 uncorrected first positive v=73.

**Proof or audit.** Independent CRT + factor-product + inherited B115 threshold cross-check.

### B116-047 — C10 Lean status receipt

**FINITE CERTIFICATE** · Tracks A/B/C/BC/F

**Statement.** Latest reviewed LedgerLog C10 v1 BUILD_FAILED at line 93; ProofFix1 package source prepared awaiting host. C9 is host accepted with 151 core and four consumer reports; no C10 host acceptance claimed.

**Proof or audit.** Actual failure and proof-fix checkpoint docs from LedgerLog/2026-10-16; detailed IDs in source index.

### B116-048 — Lean bridge staging

**DEFINED METHOD / LEAN HANDOFF** · Tracks Track A/BC

**Statement.** A 24-stage Lean interface translates B116 exact physical q weights, square/mixed finite sums, monotonicity, residual formula, and strict-margin implication into the accepted V71 native cofactor/interval/counting APIs.

**Proof or audit.** The separate Lean handoff specifies definitions, correct domains, required source references and independent acceptance gate.

### B116-049 — Immutable custody

**SOURCE CUSTODY** · Tracks ProjectReview

**Statement.** No existing Drive research files are rewritten; B115 and earlier source snapshots are read-only, and B116 publishes new versioned documents and per-target audited outputs.

**Proof or audit.** All packaged source bytes are SHA-256 registered, with one registry and integrity-checked ZIP.

### B116-050 — Next uniform closure target

**DEFINED METHOD / LEAN HANDOFF** · Tracks B/BC/F

**Statement.** Derive independently proved bounds Nraw≤Umax(E), L2≥Lmin(E), and credits/floors such that the signed B116 margin is ≥1 for all even E≥E0, then prove a finite complement and integrate in the native C9/C10 chain.

**Proof or audit.** This is a defined research objective rather than an asserted unconditional Goldbach conclusion.

## Source provenance

Original B115 and preceding archives are used as read-only input references. Primary measured CSVs, independent Python scripts, host ledger links, exact source hashes and the canonical JSON finding records are included in the accompanying reproducibility ZIP.

