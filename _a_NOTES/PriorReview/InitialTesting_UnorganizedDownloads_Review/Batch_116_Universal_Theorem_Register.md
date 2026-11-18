# Batch 116 — Universal Theorem, Finite Audit and Custody Register

**Domain:** even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), Q primes in (z,H], 0≤v≤floor(sqrt H), v≤b≤floor(sqrt H).

**Total:** 50 individually numbered entries. Evidence categories are not conflated with Lean acceptance.

## Reusable theorem register

### B116-001 | UNIVERSAL—TO INFINITY | Even physical domain

**Formal statement:** Let E≥6 be even, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and Q={s prime:z<s≤H}. All defined populations are finite.

**Derivation:** The endpoints and cutoffs are explicit integers; E=4 is separately 2+2.

**Track:** A/C/BC

### B116-002 | UNIVERSAL—TO INFINITY | Empty tail domain

**Formal statement:** If Q=∅, the generic external tail-owner population and all its weighted upper bounds vanish.

**Derivation:** Every generic owner triple contains a prime s∈Q.

**Track:** A/C/BC

### B116-003 | UNIVERSAL—TO INFINITY | Physical cube bound

**Formal statement:** For every E≥6, z^3≥E and H<z².

**Derivation:** H²≤E−3<E; for E≥6, H≤sqrt(E)≤E^(2/3)≤z² with strict inequality since E−3<E.

**Track:** A/C/BC

### B116-004 | UNIVERSAL—TO INFINITY | External-root nonresonance

**Formal statement:** For s∈Q with s∤E, s|E−qr implies s∤q and s∤r.

**Derivation:** Otherwise s would divide E.

**Track:** A/C/BC

### B116-005 | UNIVERSAL—TO INFINITY | Long cofactor clipping

**Formal statement:** For q,r,s>0 and t=(E−qr)/s integral, t>H iff qr≤C_s=E−s(H+1), subject to s|E−qr.

**Derivation:** Integer t>H iff t≥H+1; multiply by s.

**Track:** A/C/BC

### B116-006 | UNIVERSAL—TO INFINITY | Odd CRT root

**Formal statement:** For s∈Q, s∤E and s∤q, the congruence qr≡E (mod s) determines one odd residue beta modulo 2s.

**Derivation:** Invert q modulo s and use the unique parity lift because s is odd.

**Track:** A/C/BC

### B116-007 | UNIVERSAL—TO INFINITY | Physical multiplier interval

**Formal statement:** For fixed q,s the valid odd multiplier r lies in [q+1,R_qs], R_qs=min(H,floor(C_s/q)), and its residue is beta mod 2s.

**Derivation:** Combine q<r≤H, long-cofactor clipping and the CRT root.

**Track:** A/C/BC

### B116-008 | UNIVERSAL—TO INFINITY | Empty interval convention

**Formal statement:** If C_s≤0 or R_qs≤q, the physical CRT root count is zero.

**Derivation:** No positive r>q satisfies qr≤C_s.

**Track:** A/C/BC

### B116-009 | UNIVERSAL—TO INFINITY | Exact owner weight

**Formal statement:** Define W_E(q)=sum_{s∈Q,s∤E,s∤q} N_qs; for nonempty intervals, N_qs=max(0,floor((R_qs−beta)/(2s))−floor((q−beta)/(2s))).

**Derivation:** Count the arithmetic progression beta+2sk in (q,R_qs]; retain empty intervals as zero.

**Track:** A/C/BC

### B116-010 | UNIVERSAL—TO INFINITY | Weight is nonnegative

**Formal statement:** Every W_E(q) is a nonnegative integer.

**Derivation:** It is a finite sum of exact cardinalities.

**Track:** A/C/BC

### B116-011 | UNIVERSAL—TO INFINITY | Transposed count by q

**Formal statement:** The generic prime-supported CRT count N_gen^raw(E) equals sum_{q∈Q} W_E(q).

**Derivation:** Each generic triple has a unique short prime owner q; count by q instead of (s,r).

**Track:** A/C/BC

### B116-012 | UNIVERSAL—TO INFINITY | Auxiliary roughness predicate

**Formal statement:** For 0≤v≤floor(sqrt H), q survives the q-axis sieve iff gcd(q,P_v)=1, with P_v=product of primes≤v.

**Derivation:** This is the definition of excluding every prime divisor≤v.

**Track:** A/C/BC

### B116-013 | UNIVERSAL—TO INFINITY | Weighted auxiliary count

**Formal statement:** U115(E;v)=sum_{z<q≤H,gcd(q,P_v)=1}W_E(q).

**Derivation:** Transpose every surviving integer q candidate and sum its exact physical placement weight.

**Track:** A/C/BC

### B116-014 | UNIVERSAL—TO INFINITY | Auxiliary capacity dominance

**Formal statement:** N_gen^raw(E)≤U115(E;v).

**Derivation:** Every prime q>z has gcd(q,P_v)=1 for v≤sqrt H<z.

**Track:** A/C/BC

### B116-015 | UNIVERSAL—TO INFINITY | Auxiliary sieve monotonicity

**Formal statement:** If v1≤v2≤sqrt H, U115(E;v2)≤U115(E;v1).

**Derivation:** Survival sets are nested; all weights are nonnegative.

**Track:** A/C/BC

### B116-016 | UNIVERSAL—TO INFINITY | Complete auxiliary sieve

**Formal statement:** For v*=floor(sqrt H), U115(E;v*)=N_gen^raw(E).

**Derivation:** Any composite q≤H has a prime divisor≤sqrt H; all primes q>z remain.

**Track:** A/C/BC

### B116-017 | UNIVERSAL—TO INFINITY | Least prime factor partition

**Formal statement:** Each surviving composite q has a uniquely defined least prime divisor p>v.

**Derivation:** Unique factorization and the roughness predicate.

**Track:** A/C/BC

### B116-018 | UNIVERSAL—TO INFINITY | Prime-square species

**Formal statement:** A surviving square semiprime is q=p², with prime p>v, z<p²≤H. Such q is never a prime.

**Derivation:** The square has two prime factors counted with multiplicity and unique root p.

**Track:** A/C/BC

### B116-019 | UNIVERSAL—TO INFINITY | Mixed semiprime species

**Formal statement:** A surviving mixed semiprime is q=pt, primes v<p<t, z<pt≤H, with uniquely determined ordered factors.

**Derivation:** Take p=lpf(q); distinct-prime semiprimes have unique increasing factor order.

**Track:** A/C/BC

### B116-020 | UNIVERSAL—TO INFINITY | Higher composite species

**Formal statement:** Any other surviving composite q has at least three prime factors counted with multiplicity.

**Derivation:** The only two-factor species are squares and distinct-prime products.

**Track:** A/C/BC

### B116-021 | UNIVERSAL—TO INFINITY | Disjoint weighted species

**Formal statement:** U115=N_gen^raw+S_v+M_v+T_v, where S_v,M_v,T_v are weighted squares, mixed semiprimes and higher composites.

**Derivation:** Partition every surviving q according to its exact prime-factor multiplicity; sum W_E(q).

**Track:** A/C/BC

### B116-022 | UNIVERSAL—TO INFINITY | Exact square CRT count

**Formal statement:** S_v=sum_{p prime>v,z<p²≤H} W_E(p²); each term uses the signed floor progression for r modulo 2s.

**Derivation:** Substitute q=p² in the exact weight formula, retaining q<s exceptions and physical clipping.

**Track:** A/C/BC

### B116-023 | UNIVERSAL—TO INFINITY | Exact mixed CRT count

**Formal statement:** M_v=sum_{v<p<t primes,z<pt≤H}W_E(pt), with each ordered product counted once.

**Derivation:** Uniqueness of p<t avoids double counting; the same CRT placement formula holds.

**Track:** A/C/BC

### B116-024 | UNIVERSAL—TO INFINITY | Partial first-owner credit

**Formal statement:** M_(v,b)=sum_{v<p≤min(b,sqrt H), t>p prime, z<pt≤H}W_E(pt) for v≤b≤sqrt H.

**Derivation:** Restrict the disjoint mixed species by least-prime factor p.

**Track:** A/C/BC

### B116-025 | UNIVERSAL—TO INFINITY | Safe composite correction

**Formal statement:** U116(E;v,b)=U115(E;v)−S_v−M_(v,b) is an upper bound for N_gen^raw(E).

**Derivation:** The subtracted populations consist solely of retained, disjoint composites; the remaining candidates contain all genuine prime q.

**Track:** A/C/BC

### B116-026 | UNIVERSAL—TO INFINITY | Upper-envelope comparison

**Formal statement:** N_gen^raw≤U116(E;v,b)≤U115(E;v).

**Derivation:** Apply the disjoint species identity and nonnegativity of both correction terms.

**Track:** A/C/BC

### B116-027 | UNIVERSAL—TO INFINITY | Cutoff monotonicity

**Formal statement:** For fixed b and admissible v1≤v2, U116(E;v2,b)≤U116(E;v1,b).

**Derivation:** The corrected set consists precisely of v-rough candidates excluding every eligible square and mixed semiprime with least factor≤b; nested survivors.

**Track:** A/C/BC

### B116-028 | UNIVERSAL—TO INFINITY | Semiprime-frontier monotonicity

**Formal statement:** For fixed v and b1≤b2≤sqrt H, U116(E;v,b2)≤U116(E;v,b1).

**Derivation:** The mixed-semiprime credit gains exactly the disjoint factors with b1<p≤b2.

**Track:** A/C/BC

### B116-029 | UNIVERSAL—TO INFINITY | Exact frontier increment

**Formal statement:** U116(E;v,b1)−U116(E;v,b2)=sum_{b1<p≤b2, p>v, t>p prime,z<pt≤H}W_E(pt).

**Derivation:** Subtract definitions of the partial mixed-prime credits.

**Track:** A/C/BC

### B116-030 | UNIVERSAL—TO INFINITY | Cubic composite collapse

**Formal statement:** If v³≥H, T_v=0.

**Derivation:** Three prime factors each exceeding v yield product>v³≥H, contradicting q≤H.

**Track:** A/C/BC

### B116-031 | UNIVERSAL—TO INFINITY | Complete semiprime frontier

**Formal statement:** If v³≥H and b≥sqrt H (with v≤sqrt H), then U116(E;v,b)=N_gen^raw(E).

**Derivation:** T_v=0 and every mixed semiprime has least prime≤sqrt H, so all composite q are subtracted.

**Track:** A/C/BC

### B116-032 | UNIVERSAL—TO INFINITY | Exact residual composite occupancy

**Formal statement:** U116−N_gen^raw=T_v+sum_{p>b,t>p prime,z<pt≤H}W_E(pt).

**Derivation:** Use the disjoint species identity; squares and all mixed species with p≤b have been removed.

**Track:** A/C/BC

### B116-033 | UNIVERSAL—TO INFINITY | Geometric remaining mixed support

**Formal statement:** If v³≥H, all residual mixed q satisfy q>(b)² and q≤H, so a residual mixed population requires b<sqrt H.

**Derivation:** Both prime factors satisfy t>p>b, yielding q> b².

**Track:** A/C/BC

### B116-034 | UNIVERSAL—TO INFINITY | Universal physical residual ceiling

**Formal statement:** If v³≥H and b≤sqrt H, put A=max(z+1,(floor(b)+1)²); the residual satisfies 0≤U116−N_gen^raw≤|Q|·sum_{q=A}^{H−1}ceil((H−q)/(2(z+1))).

**Derivation:** Each q has at most |Q| long owners s; the number of r in (q,H] in one class modulo 2s is at most ceil((H−q)/(2s))≤ceil((H−q)/(2(z+1))). Empty sums are zero. This bound is generally coarse.

**Track:** A/C/BC

### B116-035 | UNIVERSAL—TO INFINITY | Closed arithmetic tail sum

**Formal statement:** For m=2(z+1), N=max(H−A,0)=km+t, 0≤t<m, sum_{q=A}^{H−1}ceil((H−q)/m)=m·k(k+1)/2+(k+1)t.

**Derivation:** Set j=H−q from 1 to N and group consecutive runs of length m.

**Track:** A/C/BC

### B116-036 | UNIVERSAL—TO INFINITY | Universal margin decomposition

**Formal statement:** Let M*=L2−K−N_gen^raw+F−R+C_ext be the inherited external-only margin. The B116 certified margin M(v,b)=L2−K−U116+F−R+C_ext satisfies M*=M(v,b)+(U116−N_gen^raw).

**Derivation:** Substitute the definitions and cancel common terms; all quantities retain the inherited physical restrictions.

**Track:** BC/F

### B116-037 | UNIVERSAL CONDITIONAL—TO INFINITY | Goldbach conditional physical certificate

**Formal statement:** For E even≥6 and the inherited collision-collapse hypotheses u≥u_dagger(E), M(v,b)>0 implies G(E)>0.

**Derivation:** The inherited B113/B114 capacity inequality gives G≥L2−K−A1+C_ext, with A1=N_gen^raw−F+R. Replacing N_gen^raw with its verified upper U116 yields G≥M(v,b).

**Track:** B/BC/F

### B116-038 | FINITE CERTIFICATE | 998-target direct census

**Formal statement:** 998 consecutive even targets E=6,8,...,2000; 4,534 (E,v) rows reproduce exact CRT multiplier counts and all disjoint prime-factor categories using direct enumeration.

**Derivation:** Direct (q,r,s) triple loops versus signed CRT floors, all checks passed.

**Track:** A/B/C/BC/F

### B116-039 | FINITE CERTIFICATE | Seven large weighted censuses

**Formal statement:** For the seven inherited large targets, 98 prime-axis cutoff rows and 7 exact prime-supported raw populations equal Batch 115 values.

**Derivation:** New q-weight enumeration compared with all inherited B115 certificates.

**Track:** A/B/C/BC/F

### B116-040 | FINITE CERTIFICATE | Independent factor-product oracle

**Formal statement:** 98 square and mixed-semiprime credit pairs agree across the seven large target censuses.

**Derivation:** Separate unique-prime-product generator and next-CRT-hit count, without consuming the q-weight table.

**Track:** A/B/C/BC/F

### B116-041 | FINITE CERTIFICATE | Bounded partial semiprime frontier

**Formal statement:** 724 distinct (E,v,b) frontier records show monotonic correction and exact residual composite differences.

**Derivation:** Reconstruct from seven weighted owner ledgers; check identity against complete margin.

**Track:** A/B/C/BC/F

### B116-042 | FINITE CERTIFICATE | E=100000 finite positive margin

**Formal statement:** E=100000: v=2, b=11, certified external margin +7.

**Derivation:** Source Batch_116_Best_Frontier.csv; direct inherited margin reconciled.

**Track:** A/B/C/BC/F

### B116-043 | FINITE CERTIFICATE | E=1000000 finite positive margin

**Formal statement:** E=1000000: v=3, b=23, certified external margin +96.

**Derivation:** Source Batch_116_Best_Frontier.csv.

**Track:** A/B/C/BC/F

### B116-044 | FINITE CERTIFICATE | E=5000000 finite positive margin

**Formal statement:** E=5000000: v=5, b=29, certified external margin +1101.

**Derivation:** Source Batch_116_Best_Frontier.csv.

**Track:** A/B/C/BC/F

### B116-045 | FINITE CERTIFICATE | E=10000000 finite positive margin

**Formal statement:** E=10000000: v=5, b=41, certified external margin +696.

**Derivation:** Source Batch_116_Best_Frontier.csv.

**Track:** A/B/C/BC/F

### B116-046 | FINITE CERTIFICATE | E=56000002 partial credit certificate

**Formal statement:** E=56000002 at u=29: v=17, b=73, square credit 11,711, mixed credit 205,478, certified external margin +229, residual uncredited composite weight 150; B115 uncorrected first positive v=73.

**Derivation:** Independent CRT + factor-product + inherited B115 threshold cross-check.

**Track:** A/B/C/BC/F

### B116-047 | FINITE CERTIFICATE | C10 Lean status receipt

**Formal statement:** Latest reviewed LedgerLog C10 v1 BUILD_FAILED at line 93; ProofFix1 package source prepared awaiting host. C9 is host accepted with 151 core and four consumer reports; no C10 host acceptance claimed.

**Derivation:** Actual failure and proof-fix checkpoint docs from LedgerLog/2026-10-16; detailed IDs in source index.

**Track:** A/B/C/BC/F

### B116-048 | DEFINED METHOD / LEAN HANDOFF | Lean bridge staging

**Formal statement:** A 24-stage Lean interface translates B116 exact physical q weights, square/mixed finite sums, monotonicity, residual formula, and strict-margin implication into the accepted V71 native cofactor/interval/counting APIs.

**Derivation:** The separate Lean handoff specifies definitions, correct domains, required source references and independent acceptance gate.

**Track:** Track A/BC

### B116-049 | SOURCE CUSTODY | Immutable custody

**Formal statement:** No existing Drive research files are rewritten; B115 and earlier source snapshots are read-only, and B116 publishes new versioned documents and per-target audited outputs.

**Derivation:** All packaged source bytes are SHA-256 registered, with one registry and integrity-checked ZIP.

**Track:** ProjectReview

### B116-050 | DEFINED METHOD / LEAN HANDOFF | Next uniform closure target

**Formal statement:** Derive independently proved bounds Nraw≤Umax(E), L2≥Lmin(E), and credits/floors such that the signed B116 margin is ≥1 for all even E≥E0, then prove a finite complement and integrate in the native C9/C10 chain.

**Derivation:** This is a defined research objective rather than an asserted unconditional Goldbach conclusion.

**Track:** B/BC/F

## Integration dependency order

C9/C10 exact native source mask → odd CRT physical placement → q-weight function → least-prime-factor partition → square and mixed semiprime credit → residual upper cap → externally certified B114 physical margin → conditional Goldbach witness; host integration and axiom audit remain separate.

