# Batch 117 — Universal Arithmetic and Finite Evidence Register

**Domain:** even E>=6; z=ceil cube root E, H=floor sqrt(E-3), Q=(z,H]∩Primes. Parent: Batch 116. **Lean:** mathematical staging, not automatically compiled.

**Finding count:** 50; **universal identities:** 36; **universal conditional:** 2; **finite certificates:** 10; **custody/formal handoffs:** 2.

### B117-001 — Finite domain
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** E even>=6, z=ceil(E^(1/3)), H=floor(sqrt(E-3)), Q=(z,H]∩Primes are finite.

**Proof / verification.** Integer clipping and the finite prime interval define finite populations.

### B117-002 — Cube/square boundary
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** z^3 >= E and H < z^2.

**Proof / verification.** Cube ceiling and H^2<=E-3<E.

### B117-003 — Rough candidate
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** gcd(q,P_v)=1 iff q has no prime divisor <=v.

**Proof / verification.** Fundamental theorem of arithmetic and P_v as the prime product.

### B117-004 — Next surviving prime
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** ell(v) is the least prime >v; every prime factor of a v-rough q is >=ell(v).

**Proof / verification.** Prime-factor support avoids every factor <=v.

### B117-005 — Factor-depth bound
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** If ell(v)^k>H, every v-rough integer q<=H has Ω(q)<=k-1.

**Proof / verification.** k prime factors including repeats would multiply to >=ell(v)^k>H.

### B117-006 — Fourth-power three-depth
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** ell(v)^4>H implies Ω(q)<=3 for all surviving q<=H.

**Proof / verification.** Apply the factor-depth bound with k=4.

### B117-007 — Third-power two-depth
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** ell(v)^3>H implies Ω(q)<=2 for all surviving q<=H.

**Proof / verification.** Apply the factor-depth bound with k=3.

### B117-008 — Distinct factor decomposition
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Each q>=2 has a unique nondecreasing multiset of prime factors p1<=...<=pΩ.

**Proof / verification.** Unique prime factorization, counting exponents.

### B117-009 — Two-factor species
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Ω(q)=2 iff q=p^2 or q=pt with p<t prime.

**Proof / verification.** Sort its two prime factors and split equality.

### B117-010 — Three-factor species
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Ω(q)=3 iff q=p1p2p3 for unique sorted primes p1<=p2<=p3, repetitions allowed.

**Proof / verification.** Unique prime factorization.

### B117-011 — Third-factor lower bound
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Any surviving Ω(q)=3 has q>=ell(v)^3.

**Proof / verification.** Each prime factor >=ell(v).

### B117-012 — Fourth-factor lower bound
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Any surviving Ω(q)>=4 has q>=ell(v)^4.

**Proof / verification.** Product of four least factors.

### B117-013 — Ordered mixed frontiers
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Mixed-semiprime credit uses p1<=b, triple credit uses p1<=b and p2<=c.

**Proof / verification.** Unique ordered factor signatures assign each composite to at most one credit.

### B117-014 — Credits disjoint
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Square, distinct-prime semiprime, and three-factor credits are pairwise disjoint.

**Proof / verification.** They have respectively signatures (p,p), (p,t) with p<t, and Ω=3.

### B117-015 — Weighted owner measure
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** W_E(q) counts generic external CRT triples at fixed candidate q, retaining the exact odd multiplier and physical guards.

**Proof / verification.** Original B115/B116 q-first CRT bijection; cardinal of a finite fiber.

### B117-016 — Raw weighted sieve
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** U115(E;v)=Σ_{z<q<=H, gcd(q,P_v)=1} W_E(q).

**Proof / verification.** Definition, with weight zero for unsupported physical placements.

### B117-017 — Square credit
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** S(E;v) equals ΣW_E(q) over surviving q=p^2.

**Proof / verification.** Unique square factorization selects a disjoint q class.

### B117-018 — Mixed credit
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** M(E;v,b) equals ΣW_E(q) over surviving q=p1p2,p1<p2,p1<=b.

**Proof / verification.** Sorted two-factor decomposition.

### B117-019 — Three-factor credit
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** T(E;v,b,c) equals ΣW_E(q) over surviving Ω(q)=3,p1<=b,p2<=c.

**Proof / verification.** Sorted three-factor decomposition including repeated primes.

### B117-020 — New envelope
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** U117(E;v,b,c):=U115(E;v)-S(E;v)-M(E;v,b)-T(E;v,b,c).

**Proof / verification.** Subtracted credits are disjoint subsets of v-rough composite owners.

### B117-021 — Exact residual identity
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** U117(E;v,b,c)=Ngen_raw(E)+R117(E;v,b,c) for a nonnegative uncredited-composite weight R117.

**Proof / verification.** Partition surviving q into prime and five disjoint credited/uncredited composite classes.

### B117-022 — Nested upper envelopes
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Ngen_raw<=U117<=U116<=U115.

**Proof / verification.** All weights are nonnegative and credits are disjoint.

### B117-023 — Monotone sieve cutoff
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** With b,c fixed, U117 is nonincreasing in v.

**Proof / verification.** Equivalent expression as prime weight plus uncredited v-rough composites; increasing v removes candidates.

### B117-024 — Monotone first-factor frontier
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** With v,c fixed, U117 is nonincreasing in b.

**Proof / verification.** Increasing b includes additional disjoint two-/three-factor credits.

### B117-025 — Monotone middle-factor frontier
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** With v,b fixed, U117 is nonincreasing in c.

**Proof / verification.** Increasing c includes additional disjoint three-factor credits.

### B117-026 — Complete factor frontier
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** For b>=floor(sqrt H) and c>=floor(sqrt(H/ell(v))), every surviving Ω=2 or 3 composite is credited.

**Proof / verification.** For Ω=2, p1<=sqrt H; for Ω=3, p1<=H^(1/3), p2^2<=H/p1<=H/ell(v).

### B117-027 — Exact depth-three recovery
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** If ell(v)^4>H and the complete factor frontier holds, U117=Ngen_raw.

**Proof / verification.** No four-factor candidates; all Ω=2,3 candidates credited.

### B117-028 — Uncredited mixed lower support
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Any uncredited distinct-prime semiprime has q>(b)^2.

**Proof / verification.** Its least factor p1>b and p2>p1.

### B117-029 — Uncredited triple first bound
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Any uncredited triple with p1>b has q>(b)^3.

**Proof / verification.** All three factors >=p1>b.

### B117-030 — Uncredited triple middle bound
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** Any uncredited triple with p2>c has q>=ell(v)*(c+1)^2.

**Proof / verification.** p1>=ell(v), p2,p3>=c+1.

### B117-031 — Universal residual support threshold
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** All uncredited composite q satisfy q>=min((b+1)^2,(b+1)^3,ell(v)*(c+1)^2,ell(v)^4).

**Proof / verification.** Split Ω=2, Ω=3 and Ω>=4, using integer frontiers and least-prime bounds.

### B117-032 — Physical long-owner ceiling
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** An admissible generic (q,r,s) satisfies s<=floor((E-q(q+1))/(H+1)).

**Proof / verification.** Use q<r, r>=q+1, and s(H+1)<=E-qr.

### B117-033 — Odd root spacing
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** A fixed external q,s has at most ceil((H-q)/(2s)) odd CRT roots in q<r<=H.

**Proof / verification.** One odd residue class modulo 2s and the interval length H-q.

### B117-034 — Owner weight geometric cap
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** W_E(q)<=Σ_{s in Q,s∤E,s<=smax(q)} ceil((H-q)/(2s)).

**Proof / verification.** Physical s ceiling plus one odd congruence residue per s.

### B117-035 — Prime-count geometric cap
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** W_E(q)<=max(π(min(H,smax(q)))-π(z),0)*ceil((H-q)/(2(z+1))).

**Proof / verification.** Each s>z, and there are at most that many eligible prime owners.

### B117-036 — Residual envelope by support
**UNIVERSAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** R117 is bounded above by the sum of the pointwise weight caps over v-rough integers q in [Λ,H].

**Proof / verification.** The uncredited population is contained in the support interval and weights are nonnegative.

### B117-037 — Goldbach external-only capacity certificate
**UNIVERSAL CONDITIONAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** For every even E>=6 at an admissible inherited collision-collapse multiplier cutoff u>=u_dagger, L2-K-U117+F-R+C_ext>0 implies G(E)>0.

**Proof / verification.** U117 bounds the generic owner count and the B113/B114 compensated physical certificate bounds G below by this margin.

### B117-038 — Global threshold transfer
**UNIVERSAL CONDITIONAL—TO INFINITY** · Tracks A/C/BC/F

**Statement.** If E0 and target-dependent admissible u(E),v(E),b(E),c(E) and independent bounds prove the certified margin >=1 for every even E>=E0, then G(E)>=1 for those E; a separately certified finite complement plus E=4 yields strong Goldbach.

**Proof / verification.** Universal conditional certificate and finite-complement union; does not assert that the antecedent has been proved.

### B117-039 — Small even audit
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** 998 consecutive even targets 6..2000 and 14970 cutoff cases passed direct factor/CRT checks.

**Proof / verification.** 37460 literal odd CRT phase counts were crosschecked against signed-floor counts.

### B117-040 — Large-target frontier census
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** 7 selected even targets across 8232 factor-frontier records passed exact partition audits.

**Proof / verification.** New independent sorted-factor source and predecessor weighted-owner census.

### B117-041 — Independent trial-factor checks
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** 98 selected cutoff records independently reconstruct credits by trial division.

**Proof / verification.** 98 monotone comparisons also passed.

### B117-042 — Literal CRT phase audit
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** 1559 selected q,s physical CRT cases matched direct literal progression enumeration.

**Proof / verification.** Independent loops over odd r, compared with a separate signed-floor formula.

### B117-043 — Large target first positive
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** E=56,000,002 at u=29,v=7,b=73,c=29 has U117=573671 and certified margin +272.

**Proof / verification.** B117 census: exact prime owner weight 573564, uncredited 107, inherited exact external-only margin +379.

### B117-044 — Bounded residual candidate classification
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** For E=56,000,002, v=7,b=73,c=29, the only possible uncredited composite candidates are q=6557,7031,7387.

**Proof / verification.** Sorted factor inequalities and q<=7483, squares/all eligible triple species separately credited.

### B117-045 — Independent root-spacing residual cap
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** For those three q, geometric odd-root ceilings are 206,73,0, totaling at most 279.

**Proof / verification.** Independently enumerate eligible s and use ceil((R-q)/(2s)) without exact phase; leaves margin >=100.

### B117-046 — Exact residual phase comparison
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** The same three q have exact CRT weights 93,14,0, totaling 107.

**Proof / verification.** Independent q/s modular inverse counts and literal progression checks.

### B117-047 — Prime-depth horizon stress
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** For H=7483 and v=7, ell(v)=11 and ell(v)^4=14641>H; no candidate of depth four survives.

**Proof / verification.** Exact integer comparison and factor census.

### B117-048 — Earlier-certificate frontier comparison
**FINITE CERTIFICATE** · Tracks A/C/BC/F

**Statement.** The 56-million target is positive at v=7,b=73,c=29, whereas its inherited B116 earliest positive partial semiprime frontier was v=17,b=73.

**Proof / verification.** Read-only B116 Best Frontier versus new B117 Best Frontier.

### B117-049 — LedgerLog source status
**SOURCE CUSTODY / FORMAL HANDOFF** · Tracks A/C/BC/F

**Statement.** C10 ProofFix1 host accepted: 168 core and four consumer axiom reports, staged only; C11 carrier/credit floors planned, not marked accepted.

**Proof / verification.** Verified October 16 LedgerLog daily receipt and handoff; earlier failed C10 v1 retained as historical evidence.

### B117-050 — Parallel native research integration
**SOURCE CUSTODY / FORMAL HANDOFF** · Tracks A/C/BC/F

**Statement.** Track F ESR6 registered; KernelReview 08C1/08C2/08C3 source-hash verified but not newly compiled; V67 FIX5 remains an earlier repair proposal.

**Proof / verification.** Read-only KernelReview and dated LedgerLog handoffs, with independent evidence classifications.

## Exact formal bridge boundary
The 36 universal identities are arithmetic assertions with mathematical arguments; the staged B117 Lean interfaces require host compilation and `#print axioms` receipts. C10 accepted results, registered ESR6 results and source-inspection-only Track A declarations remain separate evidence classes.
