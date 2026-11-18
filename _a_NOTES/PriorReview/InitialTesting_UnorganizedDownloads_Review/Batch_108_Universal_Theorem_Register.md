# Batch 108 — Universal and Conditional Arithmetic Theorem Register

**Domain:** even E≥6; z=ceil_cuberoot(E), H=floor_sqrt(E−3), Q={prime q:z<q≤H}; 0≤u,w≤z; u*=floor_sqrt(H).

**Certainty:** each universal result holds over the infinite quantified domain. Finite records are published in the main 50-finding report.

## Core universal proofs

1. **Tail-divisor budget:** |T_E|≤2 by the product of three primes q>z exceeding z³≥E.
2. **Resonant CRT collapse:** for q=s, s|(E−qr) iff s|E; for q≠s and s|E, r≡0 (mod s), yielding prime-supported r=s.
3. **Single-sum resonance identity:** R(E,w)=Σ_{s∈T_E}Σ_{p∈Q\{s}}[E/s−p>H][gcd(E/s−p,P_w)=1].
4. **Uniform resonance capacity:** R(E,w)≤|T_E|·max(|Q|−1,0)≤2·max(|Q|−1,0)≤2H.
5. **Hybrid owner envelope:** D108=D_gen+R, N21large≤D108≤D107, with nested cutoffs.
6. **Exact terminal:** D108(E;u*,z)=N21large(E), B108(E;u*,z)=C_z(E).
7. **Compensated witness inequality:** G(E)≥L₂(E)−B108(E;u,w), and L₂>B108 implies G>0.

## Quantified theorem statements and proof methods

### PR-108-001 — Even physical carrier

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** Fix any even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), and Q={prime q:z<q≤H}. The physical half-carrier is odd a with z<a≤E/2 and b=E−a.

**Proof.** Set comprehension supplies a finite index and a mirrored complement.

**5UP-MUR relationship.** MUR physical windows, Track A.

### PR-108-002 — Cube-root cutoff inequality

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** z³≥E and every tail prime q∈Q satisfies q>z.

**Proof.** The definition of the integer cube ceiling gives z³≥E.

**5UP-MUR relationship.** 5UP cube collapse, Track A.

### PR-108-003 — Tail-divisor restriction

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** T_E={s∈Q:s|E} has cardinality at most two.

**Proof.** Three distinct tail divisors would have product exceeding z³≥E, contradicting divisibility of E.

**5UP-MUR relationship.** Track C tail owner population.

### PR-108-004 — Tail-prime exponent budget

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** The sum of multiplicities of prime divisors of E in Q is at most two.

**Proof.** Three tail prime factors, including repetitions, have product greater than E.

**5UP-MUR relationship.** Track C exponent-strike ownership.

### PR-108-005 — Tail-divisor resonance sparsity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** All shared-owner and target-divisor CRT resonance families are indexed by T_E, a set of size ≤2.

**Proof.** In each exceptional congruence branch its modulus prime divides E.

**5UP-MUR relationship.** Track B resonant CRT fibers.

### PR-108-006 — Shared owner modular equation

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For q=s∈Q, s|(E−qr) iff s|E.

**Proof.** Modulo s, the term qr vanishes.

**5UP-MUR relationship.** CRT same-owner resonance.

### PR-108-007 — External owner modular equation

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For distinct q,s∈Q, s|(E−qr) iff r≡E·q^(−1) (mod s).

**Proof.** Distinct primes admit a multiplicative inverse q^(−1) modulo s.

**5UP-MUR relationship.** Track B CRT roots.

### PR-108-008 — Target-divisor root

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For q≠s in Q and s|E, the external root is r≡0 (mod s).

**Proof.** Substitute E≡0 into the external owner congruence.

**5UP-MUR relationship.** Track B divisor resonance.

### PR-108-009 — Prime root collapse

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** If s is prime and r is prime, s|r iff r=s.

**Proof.** A prime has positive divisors exactly 1 and itself.

**5UP-MUR relationship.** Track C prime multiplier support.

### PR-108-010 — Ordered target-divisor placement

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For q≠s∈Q, s|E and prime r with q<r≤H, the tail root condition holds exactly when r=s and q<s.

**Proof.** Combine the external zero root with prime-root collapse and q<r.

**5UP-MUR relationship.** Track C owner orientation.

### PR-108-011 — Target-divisor cofactor formula

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** In this external resonance branch r=s, t=(E−qs)/s=E/s−q.

**Proof.** Divide E−qs by s using s|E.

**5UP-MUR relationship.** MUR mirrored complement.

### PR-108-012 — Shared-owner cofactor formula

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** In the shared branch q=s|E, t=(E−qr)/q=E/q−r.

**Proof.** Use q|E and divide E−qr by q.

**5UP-MUR relationship.** Complementary modular procession.

### PR-108-013 — Even recursive target

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For q∈Q with q|E, E/q is even and strictly smaller than E.

**Proof.** E is even, q is odd, and q≥3.

**5UP-MUR relationship.** Recursive even-target geometry, Track F.

### PR-108-014 — Shared-owner Goldbach projection

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** At the complete cofactor sieve w=z, the shared-owner placements correspond to prime r,t with r+t=E/q, r∈Q, r>q and t>H.

**Proof.** The full cofactor sieve certifies primality t and the resonant formula supplies the sum.

**5UP-MUR relationship.** MUR projection to smaller Goldbach target.

### PR-108-015 — Target-divisor prime projection

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** At w=z, external divisor placements correspond to prime q,t with q+t=E/s, q∈Q, q<s and t>H.

**Proof.** The cofactor criterion certifies t, and r=s is prime by definition.

**5UP-MUR relationship.** Track F smaller even Goldbach subcarrier.

### PR-108-016 — Owner residual primality

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For H<t<z², t is prime iff gcd(t,P_z)=1, where P_z is the product of primes p≤z.

**Proof.** Every composite t<z² has a prime divisor below z; the long endpoint t>H exceeds z in the active branch.

**5UP-MUR relationship.** Track C long-cofactor LPF.

### PR-108-017 — Multiplier exact primality

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For z<r≤H, r is prime iff gcd(r,P_{u*})=1 with u*=floor_sqrt(H).

**Proof.** Composite r has a prime factor ≤floor_sqrt(H), while r>z>u*.

**5UP-MUR relationship.** Track A/C multiplication ray sieve.

### PR-108-018 — Partial cofactor nesting

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For w≤w′≤z, gcd(t,P_{w′})=1 implies gcd(t,P_w)=1.

**Proof.** P_w divides P_w′.

**5UP-MUR relationship.** 5UP small-prime progression inclusion.

### PR-108-019 — Resonant cofactor count

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** R(E,w)=Σ_{s∈T_E}Σ_{p∈Q,p≠s}1_{E/s−p>H}·1_{gcd(E/s−p,P_w)=1}.

**Proof.** Partition p<s as external target-divisor placements and p>s as shared-owner placements.

**5UP-MUR relationship.** Track B/C exact resonance extraction.

### PR-108-020 — Resonance independence of multiplier cutoff

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** The prime-supported resonance term R(E,w) is independent of u.

**Proof.** The surviving resonant multiplier equals a prime in Q, and its partial multiplier sieve always accepts it.

**5UP-MUR relationship.** Track BC two-axis separation.

### PR-108-021 — Per-divisor resonance capacity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** Each s∈T_E contributes at most max(|Q|−1,0) to R(E,w).

**Proof.** The inner count chooses p in Q distinct from s, subject to further exclusions.

**5UP-MUR relationship.** Track BC uniform resonance budget.

### PR-108-022 — Universal resonance capacity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** R(E,w)≤|T_E|·max(|Q|−1,0)≤2·max(|Q|−1,0).

**Proof.** Sum the preceding per-divisor bound and apply |T_E|≤2.

**5UP-MUR relationship.** Track BC physical capacity envelope.

### PR-108-023 — Elementary square-root resonance budget

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** R(E,w)≤2H.

**Proof.** The prime set Q lies in [1,H], so |Q|≤H.

**5UP-MUR relationship.** Track F asymptotic decomposition.

### PR-108-024 — Generic external owner domain

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** The generic branch has q≠s, s∤E and r≡E·q^(−1) (mod s).

**Proof.** The three mutually exclusive classes q=s, q≠s∧s|E, q≠s∧s∤E partition the owner triples.

**5UP-MUR relationship.** Track B nonresonant root analysis.

### PR-108-025 — Exact generic owner count

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D_gen(E;u,w) counts generic owner triples with q<r≤H, t=(E−qr)/s>H and two-axis primorial exclusions.

**Proof.** Finite set comprehension on the generic CRT branch.

**5UP-MUR relationship.** Track B physical-prefix roots.

### PR-108-026 — Resonance-corrected owner count

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D108(E;u,w)=D_gen(E;u,w)+R(E,w).

**Proof.** Replace the two exceptional branches by their exactly prime-supported forms.

**5UP-MUR relationship.** Track C/BC hybrid owner sieve.

### PR-108-027 — Old wheel partition

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D107(E;u,w) is the disjoint sum of generic and the two raw exceptional branches at the same cutoffs.

**Proof.** Partition the Batch 107 finite triple set by q=s and s|E.

**5UP-MUR relationship.** B107→B108 conservation ledger.

### PR-108-028 — Resonance removal identity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D107(E;u,w)−D108(E;u,w) counts raw exceptional triples whose multiplier r is composite.

**Proof.** The new exceptional sieve retains exactly prime multipliers; the generic membership is identical.

**5UP-MUR relationship.** Track C composite-owner mass removal.

### PR-108-029 — Capacity envelope order

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D108(E;u,w)≤D107(E;u,w).

**Proof.** The removed exceptional triples form a subset of the raw Batch 107 owner set.

**5UP-MUR relationship.** Track BC sharper capacity ceiling.

### PR-108-030 — Full-owner containment

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** N21large(E)≤D108(E;u,w).

**Proof.** Every exact long-owner has prime r,t and survives the generic partial sieve or the exact resonant branch.

**5UP-MUR relationship.** Track C physical prime-owner inclusion.

### PR-108-031 — Multiplier-axis monotonicity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For u≤u′≤z, D108(E;u′,w)≤D108(E;u,w).

**Proof.** Generic CRT survivors shrink under the higher r sieve, while R(E,w) is unchanged.

**5UP-MUR relationship.** Track BC constructive cutoff.

### PR-108-032 — Cofactor-axis monotonicity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** For w≤w′≤z, D108(E;u,w′)≤D108(E;u,w).

**Proof.** Both generic and resonant counts use nested cofactor primorial exclusions.

**5UP-MUR relationship.** Track BC two-axis refinement.

### PR-108-033 — Exact multiplier terminal

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D108(E;u*,w)=D107(E;u*,w)=V106(E,w).

**Proof.** The complete r sieve already selects exactly prime multipliers on every branch.

**5UP-MUR relationship.** Track C prime-supported compatibility.

### PR-108-034 — Exact two-axis terminal

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** D108(E;u*,z)=N21large(E).

**Proof.** Both long-owner cofactors and multipliers satisfy their exact primality tests.

**5UP-MUR relationship.** Track C complete long-owner ledger.

### PR-108-035 — Compensated full-owner identity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** C_z(E)=N21square(E)+N21large(E)+3N22(E).

**Proof.** The fourth-order binomial weight is one for three tail strikes and three for four tail strikes.

**5UP-MUR relationship.** Track BC fourth-order compensation.

### PR-108-036 — New compensated capacity

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** B108(E;u,w)=D108(E;u,w)+N21square(E)+3N22(E) satisfies C_z(E)≤B108(E;u,w)≤B107(E;u,w).

**Proof.** Add the exact nonnegative square/four-hit correction to the owner containment and envelope order.

**5UP-MUR relationship.** V69 Goldbach capacity.

### PR-108-037 — Physical Goldbach lower bound

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** G(E)≥L2(E)−B108(E;u,w) for all admissible E,u,w.

**Proof.** Combine G=L2−C_z with C_z≤B108.

**5UP-MUR relationship.** Track F mirrored witness capacity.

### PR-108-038 — Strict-margin witness criterion

**Certainty:** UNIVERSAL CONDITIONAL—TO INFINITY

**Statement.** For any admissible E,u,w, L2(E)>B108(E;u,w) implies G(E)>0.

**Proof.** The preceding lower bound is then a positive integer.

**5UP-MUR relationship.** Track F Goldbach carrier witness.

### PR-108-039 — New terminal Goldbach margin

**Certainty:** UNIVERSAL—TO INFINITY

**Statement.** B108(E;u*,z)=C_z(E) and L2(E)−B108(E;u*,z)=G(E).

**Proof.** Apply exact terminal recovery and the compensated identity.

**5UP-MUR relationship.** Track BC/F terminal equality.
