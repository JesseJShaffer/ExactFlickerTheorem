# Batch 108 — Resonance-Isolated Asymmetric CRT Capacity and Constructive Cutoff Analysis

**Project:** 5UP-MUR-Space | `ProjectReview/InitialTesting_UnorganizedDownloads_Review`  
**Predecessor:** Batch 107, asynchronous two-axis integer-root owner sieve  
**Arithmetic horizon:** Universal identities and conditional theorems for every even \(E\ge6\), with explicit finitary tests stated separately.  
**Documentation:** Affirmative mathematical reporting standard dated 2026-10-16.  
**Source integrity:** Original research artifacts remain under read-only provenance; this report and its audit package are newly versioned outputs.

## Executive mathematical conclusion

The exceptional CRT owner phases are controlled by the **tail prime divisors of the target**, of which there are at most two. Exact prime support in those exceptional fibers produces a sharper asymmetric capacity envelope

\[
\boxed{C_z(E)\le B_{108}(E;u,w)\le B_{107}(E;u,w)}.
\]

The corresponding all-target arithmetic certificate is

\[
\boxed{L_2(E)>B_{108}(E;u,w)\ \Longrightarrow\ G(E)>0}.
\]

The resonant part has an independent target-only cardinality bound

\[
\boxed{R(E,w)\le |T_E|\max(|Q|-1,0)\le2\max(|Q|-1,0)}.
\]

The next uniform estimate is localized to the **generic nonresonant CRT root population** and its interaction with the lower bound for \(L_2(E)\).

## Mathematical domain and physical carrier

Let \(E\ge6\) be even, \(z=\lceil E^{1/3}\rceil\), \(H=\lfloor\sqrt{E-3}\rfloor\), and \(Q=\{q\text{ prime}:z<q\le H\}\). Let \(P_v=\prod_{p\le v,\ p\text{ prime}}p\), with \(P_0=1\). Fix \(0\le u,w\le z\) and \(u_*=\lfloor\sqrt H\rfloor\).

The half-carrier \(A_E\) consists of odd \(a\) with \(z<a\le E/2\), paired to \(b=E-a\). The complete small-prime sieve yields the baseline \(L_2(E)=T-I_1+I_2\), the fourth-order correction \(C_z(E)\), and the physical prime-pair cardinality \(G(E)=L_2(E)-C_z(E)\).

The Batch 107 long-owner triples are \((q,r,s)\) with \(q,s\in Q\), \(q<r\le H\) an integer, \(s\mid(E-qr)\), and \(t=(E-qr)/s>H\), subject to \(\gcd(r,P_u)=\gcd(t,P_w)=1\). Their count is \(D_{107}(E;u,w)\).

## Proof A — At most two tail prime divisors of E

Define \(T_E=\{s\in Q:s\mid E\}\). If three distinct primes from \(Q\) divided \(E\), their product would divide \(E\), while the product exceeds \(z^3\ge E\). Thus \(|T_E|\le2\). The same product argument bounds their total factor multiplicity by two.

This is a universal arithmetic theorem for every admissible even target.

## Proof B — Exceptional CRT root collapse and exact resonance sum

For \(q=s\), divisibility \(s\mid(E-qr)\) is equivalent to \(s\mid E\). With an exactly prime-supported multiplier, the cofactor is \(t=E/s-r\), with \(r>s\).

For \(q\ne s\) with \(s\mid E\), the root equation reduces to \(r\equiv0\pmod s\). Exactly prime-supported multipliers therefore have \(r=s\), with \(q<s\), and \(t=E/s-q\).

Both branches combine into one exact formula:

\[
\boxed{R(E,w)=\sum_{s\in T_E}\sum_{p\in Q\setminus\{s\}}
\mathbf1_{E/s-p>H}\mathbf1_{\gcd(E/s-p,P_w)=1}.}
\]

There are at most \(|Q|-1\) possible \(p\) for each \(s\), giving the universal bound \(R(E,w)\le |T_E|\max(|Q|-1,0)\le2\max(|Q|-1,0)\). Since \(|Q|\le H\), the elementary square-root bound \(R(E,w)\le2H\) also follows. The resonance count is independent of the multiplier cutoff \(u\).

At \(w=z\), the long-cofactor criterion certifies primality of \(t=E/s-p\). Because \(E/s\) is even, the resonant count is an exact restricted prime-pair count at the smaller even target \(E/s\), with \(p\in Q\setminus\{s\}\), \(t>H\).

## Proof C — Sharper asymmetric long-owner envelope

Separate the generic triples, where \(q\ne s\) and \(s\nmid E\), from the two exceptional branches. Let \(D_{\mathrm{gen}}(E;u,w)\) count generic triples after the two partial sieves. Define

\[
\boxed{D_{108}(E;u,w)=D_{\mathrm{gen}}(E;u,w)+R(E,w).}
\]

Every exact prime-supported long-owner belongs to this set, and the new set is contained in the full Batch 107 integer-root set. Hence

\[
\boxed{N_{2,1}^{\mathrm{large}}(E)\le D_{108}(E;u,w)\le D_{107}(E;u,w).}
\]

More precisely, \(D_{107}-D_{108}\) counts exactly the raw exceptional triples having composite multiplier \(r\). Both axes are monotone: raising \(u\) reduces generic root survivors; raising \(w\) reduces both generic and exceptional cofactor survivors. At \(u_*=\lfloor\sqrt H\rfloor\), every eligible multiplier passing the sieve is prime, and at \(w=z\), every long cofactor passing the sieve is prime. Thus

\[
D_{108}(E;u_*,w)=D_{107}(E;u_*,w),\qquad
\boxed{D_{108}(E;u_*,z)=N_{2,1}^{\mathrm{large}}(E).}
\]

## Proof D — Compensated Goldbach capacity

The inherited fourth-order correction is

\[
C_z(E)=N_{2,1}^{\mathrm{square}}(E)+N_{2,1}^{\mathrm{large}}(E)+3N_{2,2}(E).
\]

Define \(K(E)=N_{2,1}^{\mathrm{square}}(E)+3N_{2,2}(E)\) and

\[
B_{108}(E;u,w)=D_{108}(E;u,w)+K(E).
\]

The ordered owner bounds give \(C_z\le B_{108}\le B_{107}\), and the physical signed-capacity identity gives

\[
\boxed{G(E)\ge L_2(E)-B_{108}(E;u,w).}
\]

The sufficient condition \(L_2(E)>B_{108}(E;u,w)\) therefore certifies a physical Goldbach prime pair. At the exact terminal cutoff \((u_*,z)\), the margin equals \(G(E)\) identically.

## Project relationships

- **5UP modular processions / Track A:** prime-support removal from integer multiplier rays via \(\lfloor\sqrt H\rfloor\); primorial residue geometry remains exact.
- **MUR mirrored windows / Track B:** the root \(r\equiv Eq^{-1}\pmod s\) is split into generic and target-divisor phases. Shared-owner resonance maps to \(E/s\) mirror windows.
- **LPF/GPF ownership / Track C:** exact prime-root support removes composite-multiplier exceptional fibers while preserving every long-cofactor semiprime owner.
- **Track BC:** the fourth-order compensated capacity gains a smaller universal envelope with monotone two-axis cutoffs.
- **Track F / Anti-Shield / OMC:** the strict margin remains an exact sufficient Goldbach witness certificate; the generic CRT root set is the next capacity population to bound uniformly.

## Independent finite certification

The inherited population contains 498 consecutive even targets \(6,8,\ldots,1000\), plus \(10,000\), \(100,000\), \(1,000,000\), \(2,000,000\), \(5,000,000\), and \(10,000,000\). The held-out targets are \(10,500,002\), \(12,500,002\), \(15,000,002\), and \(18,000,002\).

The direct SPF and independently structured CRT progression audit agree on **11,756** two-axis cutoff records across **508** even targets. The separate scalar trial-primality oracle evaluates **1,961** resonance wheel records; the physical-half-carrier oracle audits **11** targets over **16,777,011** odd-pair visits.

At the zero wheel, the new strict-margin certificate succeeds for **497/504** inherited targets, alongside **475/504** under Batch 107. An earlier tested cutoff is attained by **22** targets, comprising 21 transitions \(2	o0\) and one transition \(3	o0\). The resonance extraction removes **4,509** counted composite multiplier placements from the 508-target zero-wheel census.

### Positive-margin first cutoff census, w=0

| First successful u | Batch 107 count | Batch 108 count |
|---:|---:|---:|
| 0 | 475 | 497 |
| 2 | 23 | 2 |
| 3 | 2 | 1 |
| 5 | 1 | 1 |
| 7 | 1 | 1 |
| 11 | 1 | 1 |
| 56 | 1 | 1 |

### Representative physical and capacity values

| E | L₂ | Exact G | Removed resonant raw placements, u=w=0 | Margin B108, u=w=0 | Margin B108, u=u*, w=0 |
|---:|---:|---:|---:|---:|---:|
| 154 | 9 | 6 | 2 | +6 | +6 |
| 182 | 8 | 5 | 4 | +4 | +4 |
| 572 | 11 | 10 | 14 | +4 | +4 |
| 962 | 16 | 16 | 16 | +1 | +8 |
| 100,000 | 913 | 808 | 0 | -971 | +573 |
| 1,000,000 | 6,328 | 5,398 | 0 | -16,310 | +2,793 |
| 10,000,000 | 44,643 | 38,804 | 0 | -171,899 | +16,326 |
| 10,500,002 | 35,065 | 30,391 | 3,913 | -193,764 | +4,783 |
| 12,500,002 | 41,159 | 35,846 | 0 | -223,482 | +6,976 |
| 15,000,002 | 49,785 | 43,313 | 0 | -269,315 | +8,410 |
| 18,000,002 | 56,592 | 49,274 | 0 | -322,964 | +7,974 |

The specialized 10,500,002 ledger has 2,801 raw shared-owner placements and 1,521 raw target-divisor placements; exact prime support retains 372 and 37 respectively, for 3,913 removals. The physical half-carrier identity independently reports \(L_2=35,065\), \(G=30,391\), \(N_{2,1}^{\mathrm{large}}=4,192\).

## Certainty classification

**UNIVERSAL—TO INFINITY** indicates complete arithmetic identities for every even \(E\ge6\) and indicated admissible cutoffs. **UNIVERSAL CONDITIONAL—TO INFINITY** records the strict-margin witness implication. **FINITE CERTIFICATE** records an exact input population with independent cross-checks. **DEFINED METHOD / HANDOFF** records the constructive next proof and Lean module interface.

The next target is a quantified target-only cutoff pair \((u(E),w(E))\), a lower bound for \(L_2(E)\), and a generic-root upper bound with explicit threshold \(E_0\), such that their arithmetic difference is positive for every even \(E\ge E_0\). The finite complement is handled by independently reproducible physical certificates.

## Fifty numbered findings

### PR-108-001 · UNIVERSAL—TO INFINITY · Even physical carrier

**Statement.** Fix any even E≥6, z=ceil_cuberoot(E), H=floor_sqrt(E−3), and Q={prime q:z<q≤H}. The physical half-carrier is odd a with z<a≤E/2 and b=E−a.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Set comprehension supplies a finite index and a mirrored complement.

**Project relationship.** MUR physical windows, Track A.


### PR-108-002 · UNIVERSAL—TO INFINITY · Cube-root cutoff inequality

**Statement.** z³≥E and every tail prime q∈Q satisfies q>z.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The definition of the integer cube ceiling gives z³≥E.

**Project relationship.** 5UP cube collapse, Track A.


### PR-108-003 · UNIVERSAL—TO INFINITY · Tail-divisor restriction

**Statement.** T_E={s∈Q:s|E} has cardinality at most two.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Three distinct tail divisors would have product exceeding z³≥E, contradicting divisibility of E.

**Project relationship.** Track C tail owner population.


### PR-108-004 · UNIVERSAL—TO INFINITY · Tail-prime exponent budget

**Statement.** The sum of multiplicities of prime divisors of E in Q is at most two.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Three tail prime factors, including repetitions, have product greater than E.

**Project relationship.** Track C exponent-strike ownership.


### PR-108-005 · UNIVERSAL—TO INFINITY · Tail-divisor resonance sparsity

**Statement.** All shared-owner and target-divisor CRT resonance families are indexed by T_E, a set of size ≤2.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** In each exceptional congruence branch its modulus prime divides E.

**Project relationship.** Track B resonant CRT fibers.


### PR-108-006 · UNIVERSAL—TO INFINITY · Shared owner modular equation

**Statement.** For q=s∈Q, s|(E−qr) iff s|E.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Modulo s, the term qr vanishes.

**Project relationship.** CRT same-owner resonance.


### PR-108-007 · UNIVERSAL—TO INFINITY · External owner modular equation

**Statement.** For distinct q,s∈Q, s|(E−qr) iff r≡E·q^(−1) (mod s).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Distinct primes admit a multiplicative inverse q^(−1) modulo s.

**Project relationship.** Track B CRT roots.


### PR-108-008 · UNIVERSAL—TO INFINITY · Target-divisor root

**Statement.** For q≠s in Q and s|E, the external root is r≡0 (mod s).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Substitute E≡0 into the external owner congruence.

**Project relationship.** Track B divisor resonance.


### PR-108-009 · UNIVERSAL—TO INFINITY · Prime root collapse

**Statement.** If s is prime and r is prime, s|r iff r=s.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** A prime has positive divisors exactly 1 and itself.

**Project relationship.** Track C prime multiplier support.


### PR-108-010 · UNIVERSAL—TO INFINITY · Ordered target-divisor placement

**Statement.** For q≠s∈Q, s|E and prime r with q<r≤H, the tail root condition holds exactly when r=s and q<s.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Combine the external zero root with prime-root collapse and q<r.

**Project relationship.** Track C owner orientation.


### PR-108-011 · UNIVERSAL—TO INFINITY · Target-divisor cofactor formula

**Statement.** In this external resonance branch r=s, t=(E−qs)/s=E/s−q.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Divide E−qs by s using s|E.

**Project relationship.** MUR mirrored complement.


### PR-108-012 · UNIVERSAL—TO INFINITY · Shared-owner cofactor formula

**Statement.** In the shared branch q=s|E, t=(E−qr)/q=E/q−r.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Use q|E and divide E−qr by q.

**Project relationship.** Complementary modular procession.


### PR-108-013 · UNIVERSAL—TO INFINITY · Even recursive target

**Statement.** For q∈Q with q|E, E/q is even and strictly smaller than E.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** E is even, q is odd, and q≥3.

**Project relationship.** Recursive even-target geometry, Track F.


### PR-108-014 · UNIVERSAL—TO INFINITY · Shared-owner Goldbach projection

**Statement.** At the complete cofactor sieve w=z, the shared-owner placements correspond to prime r,t with r+t=E/q, r∈Q, r>q and t>H.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The full cofactor sieve certifies primality t and the resonant formula supplies the sum.

**Project relationship.** MUR projection to smaller Goldbach target.


### PR-108-015 · UNIVERSAL—TO INFINITY · Target-divisor prime projection

**Statement.** At w=z, external divisor placements correspond to prime q,t with q+t=E/s, q∈Q, q<s and t>H.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The cofactor criterion certifies t, and r=s is prime by definition.

**Project relationship.** Track F smaller even Goldbach subcarrier.


### PR-108-016 · UNIVERSAL—TO INFINITY · Owner residual primality

**Statement.** For H<t<z², t is prime iff gcd(t,P_z)=1, where P_z is the product of primes p≤z.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Every composite t<z² has a prime divisor below z; the long endpoint t>H exceeds z in the active branch.

**Project relationship.** Track C long-cofactor LPF.


### PR-108-017 · UNIVERSAL—TO INFINITY · Multiplier exact primality

**Statement.** For z<r≤H, r is prime iff gcd(r,P_{u*})=1 with u*=floor_sqrt(H).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Composite r has a prime factor ≤floor_sqrt(H), while r>z>u*.

**Project relationship.** Track A/C multiplication ray sieve.


### PR-108-018 · UNIVERSAL—TO INFINITY · Partial cofactor nesting

**Statement.** For w≤w′≤z, gcd(t,P_{w′})=1 implies gcd(t,P_w)=1.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** P_w divides P_w′.

**Project relationship.** 5UP small-prime progression inclusion.


### PR-108-019 · UNIVERSAL—TO INFINITY · Resonant cofactor count

**Statement.** R(E,w)=Σ_{s∈T_E}Σ_{p∈Q,p≠s}1_{E/s−p>H}·1_{gcd(E/s−p,P_w)=1}.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Partition p<s as external target-divisor placements and p>s as shared-owner placements.

**Project relationship.** Track B/C exact resonance extraction.


### PR-108-020 · UNIVERSAL—TO INFINITY · Resonance independence of multiplier cutoff

**Statement.** The prime-supported resonance term R(E,w) is independent of u.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The surviving resonant multiplier equals a prime in Q, and its partial multiplier sieve always accepts it.

**Project relationship.** Track BC two-axis separation.


### PR-108-021 · UNIVERSAL—TO INFINITY · Per-divisor resonance capacity

**Statement.** Each s∈T_E contributes at most max(|Q|−1,0) to R(E,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The inner count chooses p in Q distinct from s, subject to further exclusions.

**Project relationship.** Track BC uniform resonance budget.


### PR-108-022 · UNIVERSAL—TO INFINITY · Universal resonance capacity

**Statement.** R(E,w)≤|T_E|·max(|Q|−1,0)≤2·max(|Q|−1,0).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Sum the preceding per-divisor bound and apply |T_E|≤2.

**Project relationship.** Track BC physical capacity envelope.


### PR-108-023 · UNIVERSAL—TO INFINITY · Elementary square-root resonance budget

**Statement.** R(E,w)≤2H.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The prime set Q lies in [1,H], so |Q|≤H.

**Project relationship.** Track F asymptotic decomposition.


### PR-108-024 · UNIVERSAL—TO INFINITY · Generic external owner domain

**Statement.** The generic branch has q≠s, s∤E and r≡E·q^(−1) (mod s).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The three mutually exclusive classes q=s, q≠s∧s|E, q≠s∧s∤E partition the owner triples.

**Project relationship.** Track B nonresonant root analysis.


### PR-108-025 · UNIVERSAL—TO INFINITY · Exact generic owner count

**Statement.** D_gen(E;u,w) counts generic owner triples with q<r≤H, t=(E−qr)/s>H and two-axis primorial exclusions.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Finite set comprehension on the generic CRT branch.

**Project relationship.** Track B physical-prefix roots.


### PR-108-026 · UNIVERSAL—TO INFINITY · Resonance-corrected owner count

**Statement.** D108(E;u,w)=D_gen(E;u,w)+R(E,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Replace the two exceptional branches by their exactly prime-supported forms.

**Project relationship.** Track C/BC hybrid owner sieve.


### PR-108-027 · UNIVERSAL—TO INFINITY · Old wheel partition

**Statement.** D107(E;u,w) is the disjoint sum of generic and the two raw exceptional branches at the same cutoffs.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Partition the Batch 107 finite triple set by q=s and s|E.

**Project relationship.** B107→B108 conservation ledger.


### PR-108-028 · UNIVERSAL—TO INFINITY · Resonance removal identity

**Statement.** D107(E;u,w)−D108(E;u,w) counts raw exceptional triples whose multiplier r is composite.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The new exceptional sieve retains exactly prime multipliers; the generic membership is identical.

**Project relationship.** Track C composite-owner mass removal.


### PR-108-029 · UNIVERSAL—TO INFINITY · Capacity envelope order

**Statement.** D108(E;u,w)≤D107(E;u,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The removed exceptional triples form a subset of the raw Batch 107 owner set.

**Project relationship.** Track BC sharper capacity ceiling.


### PR-108-030 · UNIVERSAL—TO INFINITY · Full-owner containment

**Statement.** N21large(E)≤D108(E;u,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Every exact long-owner has prime r,t and survives the generic partial sieve or the exact resonant branch.

**Project relationship.** Track C physical prime-owner inclusion.


### PR-108-031 · UNIVERSAL—TO INFINITY · Multiplier-axis monotonicity

**Statement.** For u≤u′≤z, D108(E;u′,w)≤D108(E;u,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Generic CRT survivors shrink under the higher r sieve, while R(E,w) is unchanged.

**Project relationship.** Track BC constructive cutoff.


### PR-108-032 · UNIVERSAL—TO INFINITY · Cofactor-axis monotonicity

**Statement.** For w≤w′≤z, D108(E;u,w′)≤D108(E;u,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Both generic and resonant counts use nested cofactor primorial exclusions.

**Project relationship.** Track BC two-axis refinement.


### PR-108-033 · UNIVERSAL—TO INFINITY · Exact multiplier terminal

**Statement.** D108(E;u*,w)=D107(E;u*,w)=V106(E,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The complete r sieve already selects exactly prime multipliers on every branch.

**Project relationship.** Track C prime-supported compatibility.


### PR-108-034 · UNIVERSAL—TO INFINITY · Exact two-axis terminal

**Statement.** D108(E;u*,z)=N21large(E).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Both long-owner cofactors and multipliers satisfy their exact primality tests.

**Project relationship.** Track C complete long-owner ledger.


### PR-108-035 · UNIVERSAL—TO INFINITY · Compensated full-owner identity

**Statement.** C_z(E)=N21square(E)+N21large(E)+3N22(E).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The fourth-order binomial weight is one for three tail strikes and three for four tail strikes.

**Project relationship.** Track BC fourth-order compensation.


### PR-108-036 · UNIVERSAL—TO INFINITY · New compensated capacity

**Statement.** B108(E;u,w)=D108(E;u,w)+N21square(E)+3N22(E) satisfies C_z(E)≤B108(E;u,w)≤B107(E;u,w).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Add the exact nonnegative square/four-hit correction to the owner containment and envelope order.

**Project relationship.** V69 Goldbach capacity.


### PR-108-037 · UNIVERSAL—TO INFINITY · Physical Goldbach lower bound

**Statement.** G(E)≥L2(E)−B108(E;u,w) for all admissible E,u,w.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Combine G=L2−C_z with C_z≤B108.

**Project relationship.** Track F mirrored witness capacity.


### PR-108-038 · UNIVERSAL CONDITIONAL—TO INFINITY · Strict-margin witness criterion

**Statement.** For any admissible E,u,w, L2(E)>B108(E;u,w) implies G(E)>0.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** The preceding lower bound is then a positive integer.

**Project relationship.** Track F Goldbach carrier witness.


### PR-108-039 · UNIVERSAL—TO INFINITY · New terminal Goldbach margin

**Statement.** B108(E;u*,z)=C_z(E) and L2(E)−B108(E;u*,z)=G(E).

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Apply exact terminal recovery and the compensated identity.

**Project relationship.** Track BC/F terminal equality.


### PR-108-040 · FINITE CERTIFICATE · Inherited independent dual census

**Statement.** All 504 inherited targets, including every even E from 6 through 1000 and six larger checks, match the new direct and CRT counters.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Independent candidate enumeration and CRT-root enumeration agree for every tested cutoff.

**Project relationship.** Physical 5UP owner audit.


### PR-108-041 · FINITE CERTIFICATE · Reconciled asymmetric cutoff population

**Statement.** Exactly 11,756 dual-cutoff records agree across direct and CRT calculations over 508 audited targets.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Fieldwise equality verified by the deterministic Batch 108 core script.

**Project relationship.** Track BC witness capacity data.


### PR-108-042 · FINITE CERTIFICATE · Zero-wheel inherited improvement

**Statement.** At (u,w)=(0,0), 497 of 504 inherited targets have L2>B108, alongside 475 with L2>B107.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Recomputed compensated margins using the immutable Batch 107 L2 and correction fields.

**Project relationship.** Adaptive cutoff capacity.


### PR-108-043 · FINITE CERTIFICATE · Earlier first-positive cutoff

**Statement.** Twenty-two inherited targets attain an earlier first-positive multiplier cutoff at w=0: 21 transition 2→0 and one transitions 3→0.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Compare first strictly positive cutoffs over the identical tested cutoff family.

**Project relationship.** Constructive small-wheel selection.


### PR-108-044 · FINITE CERTIFICATE · Zero-wheel resonance removal

**Statement.** Resonance filtering removes 4,509 raw exceptional count units across 508 targets at u=w=0, including 596 over the inherited 504.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Subtract D108(0,0) from D107(0,0) in the audited census.

**Project relationship.** Track C removed composite-fiber ledger.


### PR-108-045 · FINITE CERTIFICATE · Large-target resonance specialization

**Statement.** At E=10,500,002, 3,913 raw exceptional placements are removed at zero cutoffs; 372 shared and 37 target-divisor placements retain prime support.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Direct SPF and independent CRT computation plus resonance closed forms.

**Project relationship.** Target-divisor owner sparsity.


### PR-108-046 · FINITE CERTIFICATE · Independent physical-carrier compensation

**Statement.** For 11 selected even targets including four new targets through 18,000,002, the direct half-carrier audit matches the full compensated identity and long-owner terminal exactly.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Independent SPF-based physical enumeration over 16,777,011 odd-pair visits.

**Project relationship.** MUR prime pair and fourth-order ledger.


### PR-108-047 · FINITE CERTIFICATE · Closed-form resonance verification

**Statement.** The scalar trial-primality oracle agrees on shared/target-divisor zero-wheel placements across 508 targets; 1,961 exact cofactor cutoff records satisfy the residue capacity bound.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Independent trial-primality and direct cofactor evaluation using the single-sum resonance formula.

**Project relationship.** Track B resonance phase audit.


### PR-108-048 · SOURCE CUSTODY · Read-only predecessor custody

**Statement.** The historical Batch 107 report, theorem register, handoff and source ZIP remain registered as immutable predecessor inputs; Batch 108 products have fresh names.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Source digests and named predecessor snapshots are included in the archive registry.

**Project relationship.** ProjectReview historical chain.


### PR-108-049 · DEFINED METHOD / HANDOFF · Formal Lean stages

**Statement.** The handoff defines Finset resonant carriers, exact collapse, cardinality bounds, D108 monotonicity, terminal recovery and strict-margin closure lemmas.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Lean specifications use the exact arithmetic predicates and explicit q=s and s|E branches.

**Project relationship.** V69 Tracks A, B, C, BC, F.


### PR-108-050 · DEFINED METHOD / HANDOFF · Next generic-root theorem objective

**Statement.** Derive a target-only bound for D_gen(E;u(E),w(E)) and a separately quantified lower bound for L2(E) which together exceed the resonance budget above an explicit threshold.

**Domain.** Every even E≥6 with the named admissible cutoffs and owner predicates, except finite-certificate entries whose tested populations are specified.

**Derivation or verification.** Apply the exact decomposition B108=D_gen+R+N21square+3N22 and the finite complement protocol.

**Project relationship.** Goldbach closure, primorial placement and Anti-Shield.


## Reproducibility and source registry

The attached ZIP contains isolated input snapshots, the three independent algorithm implementations, full cutoff CSVs, summaries, logs, the 50-item JSON register, and SHA-256 checks for every recorded archive member. Every output is newly versioned in `ProjectReview`; all predecessor files retain their source identity.
