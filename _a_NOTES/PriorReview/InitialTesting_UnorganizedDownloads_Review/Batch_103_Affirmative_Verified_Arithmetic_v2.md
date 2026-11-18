# Batch 103 — Affirmative Arithmetic Findings (Version 2)

**Project:** 5UP-MUR-Space · V69 Tracks BC/F · **Date:** 2026-10-16  
**Record scope:** Established universal identities, universal conditional theorems, exact finite arithmetic outcomes, and traceable source custody.  
**Relationship:** Batch 101 compensated certificate → Batch 102 multiplier-placement and weighted excess → Batch 103 paired-anchor CRT and physical-prefix capacity.  
**Preservation:** This is a new versioned record. Batch 101, 102, 103 original artifacts retain their original filenames, checksums, and archival identities.

## Quantification and evidence classes

- **T — Universal arithmetic theorem / identity:** valid for every integer configuration satisfying the displayed hypotheses, hence *proven to infinity within its quantified domain*. Proof method is specified at each finding.
- **C — Universal conditional theorem:** the implication holds for every configuration satisfying the hypothesis, hence *proven to infinity as an implication*.
- **F — Bounded certified arithmetic:** exact result for the enumerated inputs, cutoffs, samples, or integer bounds.
- **D — Definitions:** domain and counting conventions for the universal theorems.
- **P — Provenance / source custody:** recorded artifact lineage and independently auditable source relationships.

## Mathematical domain and main identities

For even E≥6, define z=⌈E^(1/3)⌉, H=⌊√(E−3)⌋, Q={q prime : z<q≤H}, A_E={odd a:z<a≤E/2}, b=E−a. For cutoff 0≤c≤z, S_c is the set of pairs whose two endpoints survive divisibility by every prime p≤c. Let h(a) count distinct proper tail-prime hits on both endpoints, each hit satisfying q|d and q<d. For j≥0 set F_{j,c}=Σ_{a∈S_c} binom(h(a),j). On S_z write T=|S_z|, I_j=F_{j,z}, L₂=T−I₁+I₂, and G=the prime/prime pair count within A_E.

The following equations hold **for every even E≥6 and every 0≤c≤z(E)**:

\[\boxed{0\le h\le 4,\qquad C_c=F_{3,c}-F_{4,c}=N_3(S_c)+3N_4(S_c).}\]
\[\boxed{G=L_2-C_z,\qquad C_z\le C_c,\qquad G\ge L_2-C_c.}\]
\[\boxed{L_2>U_3(E,c)\implies G>0.}\]

The final implication uses the universal CRT-prefix ceiling F_{3,c}≤U₃(E,c). The smaller-endpoint restriction of A_E gives a *specified sufficient Goldbach carrier*; the full Goldbach objective includes the finite base E=4 and the complete original target domain.

The project uses **5UP geometric processions** to express factor ownership, **MUR** to sum mirrored candidate incidences, **CRT** to specify physical residue placement, **V69 BC/F** for capacity and transfer, and **Lean** to formalize arithmetic statements and their hypotheses.

## Fifty numbered research findings

### PR-103-001 · P · Batch 102 source snapshot

**Statement:** Batch 102 report, Lean handoff, weighted-excess census and archived sources form the preserved predecessor checkpoint.  
**Scope:** Archived Batch 102 artifacts.  
**Derivation / evidence:** Byte-level preserved copies in Batch 103 ZIP.  
**5UP-MUR relationship:** Continuation of the 5UP-MUR-Space research chain.  
**Source:** Batch 103 source registry.

### PR-103-002 · P · Unified mathematical lineage

**Statement:** Batch 101 compensated occupancy, Batch 102 multiplier-prefix placement, and Batch 103 two-anchor CRT uniqueness form a successive arithmetic chain.  
**Scope:** Batches 101–103.  
**Derivation / evidence:** Cross-reference of exact formulas in original reports.  
**5UP-MUR relationship:** V69 BC/F capacity spine.  
**Source:** Batch 101–103 reports.

### PR-103-003 · P · Independent audit channels

**Statement:** Batch 103 combines the carried-forward C++ physical scanner with separately implemented CRT-root and scalar-primality checks.  
**Scope:** 25 CRT rows, 20 paired-anchor rows, 30 held-out targets.  
**Derivation / evidence:** Source-code and audit-log provenance identifies the implementation used for each comparison.  
**5UP-MUR relationship:** HPC and Lean handoff audit trace.  
**Source:** Batch 103 ZIP: source registry, C++/Python implementations.

### PR-103-004 · D · Physical Goldbach half-carrier

**Statement:** Set z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and A_E={odd a:z<a≤E/2}; define b=E−a.  
**Scope:** Every even E≥6.  
**Derivation / evidence:** Explicit definitions, including the diagonal a=b.  
**5UP-MUR relationship:** MUR mirrored half-window carrier.  
**Source:** Batch 103 report, carrier section.

### PR-103-005 · D · Tail-prime obstruction alphabet

**Statement:** Q(E)={prime q:z<q≤H}; an endpoint d has a proper q-hit precisely when q|d and q<d.  
**Scope:** Every even E≥6.  
**Derivation / evidence:** Distinct-prime incidence predicate.  
**5UP-MUR relationship:** LPF/tail owner geometry and CRT.  
**Source:** Batch 103 report, proper tail hits.

### PR-103-006 · T · Tail depth two

**Statement:** Each endpoint d<E has at most two distinct prime divisors exceeding z.  
**Scope:** Every even E≥6.  
**Derivation / evidence:** Three such divisors multiply to a value >z³≥E>d.  
**5UP-MUR relationship:** 5UP physical depth collapse.  
**Source:** Batch 103 PR-103-006.

### PR-103-007 · T · Unique double-tail anchor

**Statement:** For a two-hit endpoint d, its ordered tail pair z<q<r and multiplier m=d/(qr) are uniquely determined.  
**Scope:** Every double-tail endpoint on A_E.  
**Derivation / evidence:** Unique prime factorization and exactly two tail primes.  
**5UP-MUR relationship:** Owner/exponent fiber decomposition.  
**Source:** Batch 103 PR-103-007.

### PR-103-008 · T · Multiplier-prefix restriction

**Statement:** For every double-tail endpoint d=mqr, 1≤m<z.  
**Scope:** Every even E≥6 and valid double-tail endpoint.  
**Derivation / evidence:** qr>z² and d<E≤z³ imply m<z.  
**5UP-MUR relationship:** Physical short-prefix rather than full CRT period.  
**Source:** Batch 103 PR-103-008.

### PR-103-009 · T · Odd multiplier parity

**Statement:** For odd d=mqr with q,r>z≥2, m is odd.  
**Scope:** Every odd endpoint on physical carrier.  
**Derivation / evidence:** Both tail primes are odd, so parity of m equals parity of d.  
**5UP-MUR relationship:** Odd/odd MUR reflection parity.  
**Source:** Batch 103 PR-103-009.

### PR-103-010 · T · Fourth-order compensated coefficient

**Statement:** For h∈{0,1,2,3,4}, choose(h,3)−choose(h,4)=0,0,0,1,3. Thus C_c=N₃(S_c)+3N₄(S_c).  
**Scope:** Every even E≥6; 0≤c≤z.  
**Derivation / evidence:** Direct evaluation of five binomial coefficients.  
**5UP-MUR relationship:** Weighted higher-order overlap capacity.  
**Source:** Batch 101 coefficient theorem; Batch 103 PR-103-010.

### PR-103-011 · T · Exact Goldbach carrier identity

**Statement:** G(E)=L₂(E)−C_z(E) and G(E)≥L₂(E)−C_c(E).  
**Scope:** Every even E≥6; 0≤c≤z.  
**Derivation / evidence:** Inclusion–exclusion stops at h=4; S_z⊆S_c gives C_z≤C_c.  
**5UP-MUR relationship:** V69 Goldbach BC/F surplus.  
**Source:** Batch 101 exact identity; Batch 103 PR-103-011.

### PR-103-012 · T · Third- and fourth-order endpoint patterns

**Statement:** h=3 means endpoint depths (2,1) or (1,2), while h=4 means (2,2).  
**Scope:** All physical carrier candidates.  
**Derivation / evidence:** u,v≤2 and h=u+v.  
**5UP-MUR relationship:** Oriented MUR occupancy classification.  
**Source:** Batch 103 PR-103-012.

### PR-103-013 · T · Four-hit paired-anchor equation

**Statement:** Every four-hit candidate has a=mqr, b=nst, and E=m(qr)+n(st), with odd m,n in [1,z).  
**Scope:** Every h=4 physical candidate.  
**Derivation / evidence:** Apply unique double-tail factorization to both endpoints.  
**5UP-MUR relationship:** Two-sided CRT collision geometry.  
**Source:** Batch 103 PR-103-013.

### PR-103-014 · T · Unique oriented anchor assignment

**Statement:** Each four-hit candidate uniquely determines ordered tail-pair products A=qr and B=st; the diagonal a=b is represented as one physical pair.  
**Scope:** Every h=4 physical candidate.  
**Derivation / evidence:** Uniqueness of the prime-factor multisets for a and b.  
**5UP-MUR relationship:** Mirror accounting and diagonal consistency.  
**Source:** Batch 103 PR-103-014.

### PR-103-015 · T · GCD solvability condition

**Statement:** If E=mA+nB with positive integers m,n, then gcd(A,B)|E.  
**Scope:** All paired-anchor integer configurations.  
**Derivation / evidence:** Common-divisor arithmetic.  
**5UP-MUR relationship:** CRT necessary-phase filter.  
**Source:** Batch 103 PR-103-015.

### PR-103-016 · T · Reduced coprime paired coefficients

**Statement:** With g=gcd(A,B), A₁=A/g, B₁=B/g, and E₁=E/g, we have gcd(A₁,B₁)=1 and mA₁+nB₁=E₁.  
**Scope:** All paired-anchor solutions.  
**Derivation / evidence:** Divide by the common divisor.  
**5UP-MUR relationship:** CRT exact reduction.  
**Source:** Batch 103 PR-103-016.

### PR-103-017 · T · Off-diagonal CRT multiplier phase

**Statement:** For distinct anchor products A≠B, m≡E₁ A₁⁻¹ (mod B₁).  
**Scope:** Every off-diagonal paired-anchor configuration satisfying g|E.  
**Derivation / evidence:** Invert A₁ modulo B₁ using gcd(A₁,B₁)=1.  
**5UP-MUR relationship:** Fourth-order CRT placement.  
**Source:** Batch 103 PR-103-017.

### PR-103-018 · T · Off-diagonal modulus exceeds prefix

**Statement:** For distinct products of two distinct tail primes, B/g>z.  
**Scope:** Every even E≥6, A≠B.  
**Derivation / evidence:** Two two-prime products share at most one tail prime; remaining factor >z.  
**5UP-MUR relationship:** Narrow physical-prefix uniqueness.  
**Source:** Batch 103 PR-103-018.

### PR-103-019 · T · One off-diagonal multiplier per anchor pair

**Statement:** Each ordered distinct (A,B) permits at most one m∈[1,z) satisfying the paired-anchor equation.  
**Scope:** Every even E≥6 and ordered A≠B.  
**Derivation / evidence:** A residue class modulo B/g>z intersects [1,z) in at most one integer.  
**5UP-MUR relationship:** Placement-sensitive fourth-order capacity.  
**Source:** Batch 103 PR-103-019.

### PR-103-020 · T · Unique counterpart multiplier

**Statement:** Given admissible m, the counterpart n=(E−mA)/B is uniquely determined.  
**Scope:** Every fixed E,A,B,m.  
**Derivation / evidence:** Solve the linear equation explicitly and apply physical parity/placement guards.  
**5UP-MUR relationship:** Exact fourth-order candidate enumeration.  
**Source:** Batch 103 PR-103-020.

### PR-103-021 · T · Disjoint-anchor modulus

**Statement:** For gcd(A,B)=1, m is determined modulo B, with B>z².  
**Scope:** Every disjoint two-anchor configuration.  
**Derivation / evidence:** g=1 and B=st>z².  
**5UP-MUR relationship:** CRT long-period root uniqueness.  
**Source:** Batch 103 PR-103-021.

### PR-103-022 · T · One-shared-tail resonance

**Statement:** For distinct anchor products sharing s, g=s>z and s|E; the reduced modulus B/g is the other tail prime.  
**Scope:** Every distinct paired-anchor configuration sharing a tail prime.  
**Derivation / evidence:** GCD of distinct squarefree two-prime products.  
**5UP-MUR relationship:** Resonant MUR residue collision.  
**Source:** Batch 103 PR-103-022.

### PR-103-023 · T · Equal-anchor reduction

**Statement:** For A=B, E=A(m+n) and A|E; set K=E/A and obtain m+n=K.  
**Scope:** All equal-anchor fourth-order configurations.  
**Derivation / evidence:** Factor A from the sum.  
**5UP-MUR relationship:** Rank-one exceptional family.  
**Source:** Batch 103 PR-103-023.

### PR-103-024 · T · Target tail-divisor depth

**Statement:** E has at most two distinct prime factors exceeding z.  
**Scope:** Every even E≥6.  
**Derivation / evidence:** Three factors >z yield a product >z³≥E.  
**5UP-MUR relationship:** Resonance sparsity on Goldbach target.  
**Source:** Batch 103 PR-103-024.

### PR-103-025 · T · At most one exceptional equal-anchor family

**Statement:** At most one product A=qr of distinct tail primes divides E.  
**Scope:** Every even E≥6.  
**Derivation / evidence:** At most two distinct tail-prime divisors of E.  
**5UP-MUR relationship:** Exceptional fourth-order resonance classification.  
**Source:** Batch 103 PR-103-025.

### PR-103-026 · T · Equal-anchor multiplier horizon

**Statement:** If A=qr|E, then K=E/A is positive, even, and K<z.  
**Scope:** Every eligible equal-anchor pair.  
**Derivation / evidence:** A>z², E≤z³, and A is odd.  
**5UP-MUR relationship:** Physical multiplier-prefix saturation.  
**Source:** Batch 103 PR-103-026.

### PR-103-027 · T · Exact equal-anchor odd-pair count

**Statement:** For even K≥2, the number of odd integers 1≤m≤n with m+n=K equals ceil(K/4).  
**Scope:** Every even K≥2.  
**Derivation / evidence:** List m=1,3,…,K/2; n=K−m.  
**5UP-MUR relationship:** Resonant fourth-order capacity envelope.  
**Source:** Batch 103 PR-103-027.

### PR-103-028 · T · Diagonal orientation identity

**Statement:** A diagonal four-hit pair counts once in F₄ and contributes two oriented double-tail incidences in F₃.  
**Scope:** Every diagonal a=b=E/2 with h=4.  
**Derivation / evidence:** Physical unordered half-carrier versus oriented incidence count.  
**5UP-MUR relationship:** MUR diagonal conservation.  
**Source:** Batch 103 PR-103-028.

### PR-103-029 · T · Witness-independent F₄ enumeration

**Statement:** F₄ can be computed from ordered anchor products and the paired Diophantine equation with physical guards.  
**Scope:** Every even E≥6; 0≤c≤z.  
**Derivation / evidence:** Sum the admissible off-diagonal CRT roots plus eligible equal-anchor pairs.  
**5UP-MUR relationship:** Exact modular arithmetic census and Lean handoff.  
**Source:** Batch 103 paired-anchor theorem; CRT solver.

### PR-103-030 · T · Small-prime survival phase

**Statement:** For prime p≤c, endpoints mqr and E−mqr both survive p precisely when m≠0 and m≠E(qr)⁻¹ (mod p).  
**Scope:** Every p≤c≤z and valid tail pair.  
**Derivation / evidence:** p is coprime to qr; invert qr modulo p.  
**5UP-MUR relationship:** Primorial wheel/CRT filtration.  
**Source:** Batch 102 phase theorem; Batch 103 PR-103-030.

### PR-103-031 · T · Unique external-tail multiplier root

**Statement:** For s∈Q\{q,r}, s|(E−mqr) fixes m≡E(qr)⁻¹ (mod s) and gives at most one m∈[1,z).  
**Scope:** Every even E≥6, valid q<r, external s.  
**Derivation / evidence:** Invert qr modulo s and use z<s.  
**5UP-MUR relationship:** One-crossing MUR root occupancy.  
**Source:** Batch 102 root lemma; Batch 103 PR-103-031.

### PR-103-032 · T · Shared-tail resonance phase

**Statement:** For s∈{q,r}, s|(E−mqr) exactly when s|E; a proper hit also satisfies s<E−mqr.  
**Scope:** Every physical multiplier anchor.  
**Derivation / evidence:** Since s|mqr, complementary divisibility reduces to s|E.  
**5UP-MUR relationship:** Cross-endpoint shared-owner fiber.  
**Source:** Batch 102 shared-tail identity; Batch 103 PR-103-032.

### PR-103-033 · T · Oriented third-order identity

**Statement:** F₃,c equals the sum of opposite-endpoint tail depths over oriented double-tail anchor families, retaining two orientations for a four-hit candidate.  
**Scope:** Every even E≥6; 0≤c≤z.  
**Derivation / evidence:** Vandermonde choose(u+v,3)=choose(u,2)v+u choose(v,2).  
**5UP-MUR relationship:** MUR oriented mass summation.  
**Source:** Batch 102 Vandermonde proof; Batch 103 PR-103-033.

### PR-103-034 · T · External-root ceiling per family

**Statement:** If M is the physical allowed multiplier prefix and R its proper resonant hits, the number of external hits is bounded by min(|Q|−2,2|M|−R), for families with q,r∈Q.  
**Scope:** Every anchor family on A_E.  
**Derivation / evidence:** One root for each external s; total opposite tail depth ≤2 per multiplier.  
**5UP-MUR relationship:** Physical-prefix CRT capacity.  
**Source:** Batch 103 PR-103-034.

### PR-103-035 · T · Uniform U₃ capacity ceiling

**Statement:** Define U₃(E,c)=Σ over oriented anchor families min(2|M|,R+|Q|−2). Then F₃,c(E)≤U₃(E,c).  
**Scope:** Every even E≥6; 0≤c≤z.  
**Derivation / evidence:** Sum per-family resonant and external bounds.  
**5UP-MUR relationship:** Universal capacity envelope for Track BC/F.  
**Source:** Batch 103 PR-103-035.

### PR-103-036 · C · Independent all-target conditional certificate

**Statement:** For every even E≥6 and cutoff 0≤c≤z, L₂(E)>U₃(E,c) implies G(E)>0 and gives a Goldbach partition in the physical carrier.  
**Scope:** All even E≥6 under the stated strict inequality.  
**Derivation / evidence:** C_c≤F₃,c≤U₃ and G≥L₂−C_c.  
**5UP-MUR relationship:** Constructive V69 sufficiency theorem.  
**Source:** Batch 103 PR-103-036.

### PR-103-037 · F · Root/direct audit concurrence

**Statement:** The CRT root counts and direct opposite-endpoint tail-hit counts agree in 25 registered audit rows.  
**Scope:** 25 Batch 103 CRT rows.  
**Derivation / evidence:** Python CRT-root and distinct direct-count implementations.  
**5UP-MUR relationship:** Independent physical-tail semantics verification.  
**Source:** Batch 103 CRT census and audit JSON.

### PR-103-038 · F · Fourth-order congruence audit concurrence

**Statement:** A reduced paired-anchor gcd/congruence solver matches direct F₄ counts in 20 audit rows, including E=154 and E=182.  
**Scope:** 20 Batch 103 paired-anchor rows, E≤100000.  
**Derivation / evidence:** Separate scalar paired-equation solver.  
**5UP-MUR relationship:** Mirror/diagonal CRT verification.  
**Source:** Batch 103 CRT census and independent audit.

### PR-103-039 · F · Scalar primality regression concurrence

**Statement:** The scalar trial-sieve oracle verifies 64 registered arithmetic fields on selected smaller targets.  
**Scope:** 64 finite field assertions.  
**Derivation / evidence:** Independent trial divisibility.  
**5UP-MUR relationship:** Primality ground truth for geometric carrier.  
**Source:** Batch 103 independent audit JSON.

### PR-103-040 · F · Finite U₃ certificate at E=100000

**Statement:** L₂=913; U₃(100000,13)=902; strict margin is +11. At c=11, U₃=1038 and the signed margin equals −125.  
**Scope:** Exactly E=100000 at cutoffs c=11,13.  
**Derivation / evidence:** Instrumented physical-prefix CRT bound.  
**5UP-MUR relationship:** Explicit certified physical Goldbach existence.  
**Source:** Batch 103 extended-prefix CSV.

### PR-103-041 · F · Finite U₃ certificate at E=1000000

**Statement:** L₂=6328; U₃(1000000,31)=5966; strict margin is +362. At c=23, U₃=6778 and the signed margin equals −450.  
**Scope:** Exactly E=1000000 at cutoffs c=23,31.  
**Derivation / evidence:** Instrumented prefix-envelope arithmetic.  
**5UP-MUR relationship:** Explicit certified physical Goldbach existence.  
**Source:** Batch 103 extended-prefix CSV.

### PR-103-042 · P · Held-out target construction

**Statement:** Thirty pairwise distinct even targets were generated with fixed Random(10320261016) and excluded the inherited Batch 102 targets.  
**Scope:** Batch 103 30-target sample.  
**Derivation / evidence:** Deterministic preregistered seed and target roster.  
**5UP-MUR relationship:** Reproducible evaluation of constructive cutoff rules.  
**Source:** Batch 103 heldout targets/seed log.

### PR-103-043 · F · Held-out physical census

**Statement:** The direct scanner processed 287,053,623 physical candidate visits across 30 targets and 300 cutoff rows; its ledger checks agree with the archived identities.  
**Scope:** 30 finite targets / 300 cutoff rows.  
**Derivation / evidence:** C++ physical half-carrier enumeration and ledger audit.  
**5UP-MUR relationship:** Empirical 5UP-MUR capacity certificate study.  
**Source:** Batch 103 held-out physical census and audit.

### PR-103-044 · F · Finite fixed-five margin distribution

**Statement:** Ten of the 30 held-out targets have compensated margin L₂−C₅≤0, as recorded in the signed-margin dataset.  
**Scope:** 30 held-out even targets at cutoff c=5.  
**Derivation / evidence:** Exact finite C₅ arithmetic.  
**5UP-MUR relationship:** Characterization of fixed-cutoff certificate domain.  
**Source:** Batch 103 held-out adaptive-cutoff CSV.

### PR-103-045 · F · Target-only logarithmic cutoff sample

**Statement:** The deterministic cutoff c(E)=min(z,nextPrime(ceil(log z))) gives L₂(E)>C_c(E) on all 30 held-out targets; chosen cutoffs were 5 once and 7 twenty-nine times.  
**Scope:** 30 new held-out even targets.  
**Derivation / evidence:** Select cutoff from E, then evaluate signed capacity.  
**5UP-MUR relationship:** Candidate constructive cutoff for Track BC/F.  
**Source:** Batch 103 held-out adaptive-cutoff CSV.

### PR-103-046 · F · Signed coarse-envelope comparisons

**Statement:** At E=100000, c=11, the signed margin L₂−U₃ equals −125; at E=1000000, c=23, it equals −450.  
**Scope:** Two stated target/cutoff pairs.  
**Derivation / evidence:** Exact subtraction of audited counts.  
**5UP-MUR relationship:** Calibration points for refined occupancy ceiling.  
**Source:** Batch 103 extended-prefix CSV.

### PR-103-047 · F · Equal-anchor diagonal audit at E=154

**Statement:** For E=154 the fully filtered four-hit diagonal contributes F₄=1 and retains the two-orientation F₃ incidence convention.  
**Scope:** Exactly E=154.  
**Derivation / evidence:** Reduced Diophantine solver and physical half-carrier comparison.  
**5UP-MUR relationship:** Diagonal consistency check for Lean.  
**Source:** Batch 103 CRT census and report.

### PR-103-048 · F · Equal-anchor diagonal audit at E=182

**Statement:** For E=182 the fully filtered four-hit diagonal contributes F₄=1 under the identical oriented/physical accounting convention.  
**Scope:** Exactly E=182.  
**Derivation / evidence:** Independent paired-anchor solver.  
**5UP-MUR relationship:** Diagonal regression case for Lean.  
**Source:** Batch 103 CRT census and report.

### PR-103-049 · T · Fourth-order compensation sign

**Statement:** For every cutoff, F₄,c≥0 and C_c=F₃,c−F₄,c≤F₃,c, yielding C_c≤U₃.  
**Scope:** Every even E≥6; 0≤c≤z.  
**Derivation / evidence:** Nonnegative cardinality plus U₃ upper envelope.  
**5UP-MUR relationship:** Positive Goldbach capacity implication.  
**Source:** Batch 101 coefficient identity and Batch 103 U3 theorem.

### PR-103-050 · C · Universal threshold form for final closure

**Statement:** For any explicit function c(E) with 0≤c(E)≤z(E), the inequality L₂(E)>U₃(E,c(E)) for every even E≥E₀ implies a Goldbach partition for every such E.  
**Scope:** Any even threshold E₀≥6 and explicit admissible cutoff function.  
**Derivation / evidence:** Instantiate the universal U₃ conditional certificate pointwise.  
**5UP-MUR relationship:** Lean final-closure theorem specification.  
**Source:** Batch 103 PR-103-036, PR-103-050 arithmetic reduction.

## Proven arithmetic chain to infinity

1. **Endpoint factor restriction (T):** three tail primes exceed the endpoint bound; each side therefore has depth at most two, and the pair has total depth at most four.
2. **Compensated inclusion–exclusion (T):** the finite h≤4 expansion yields the exact identity G=L₂−C_z and monotone envelope C_z≤C_c.
3. **Multiplier-anchor prefix (T):** double-tail endpoints are uniquely d=mqr with odd 1≤m<z. External prime hits correspond to explicit modular-inverse roots, with at most one root in the physical prefix.
4. **Paired-anchor CRT (T):** every four-hit candidate corresponds to mA+nB=E. Distinct A,B yield at most one multiplier solution for each ordered product pair; equal A=B yield at most one exceptional family determined by E.
5. **Orientation-sensitive envelope (T):** exact oriented third-moment accounting and short-prefix root bounds give F₃,c≤U₃(E,c), hence C_c≤U₃(E,c).
6. **Capacity-to-Goldbach implication (C):** for each even E≥6, any explicit admissible cutoff satisfying L₂(E)>U₃(E,c) provides a Goldbach pair within A_E. This implication holds to infinity as a quantified conditional theorem.

## Finite arithmetic certification summary

- **25 CRT-root rows:** direct and modular-root hit counts coincide.
- **20 paired-anchor rows:** the Diophantine CRT solver reproduces fourth-order counts, including diagonal fixtures.
- **30 held-out targets, 300 cutoffs, 287,053,623 visits:** directly audited physical ledger.
- **30/30 target-only logarithmic-cutoff certificates:** L₂>C_c on all sampled targets, with cutoffs 5 and 7.
- **Exact U₃ certificates:** E=100,000 at c=13 (margin +11) and E=1,000,000 at c=31 (margin +362).
- **Signed-envelope calibration:** E=100,000,c=11 yields −125 and E=1,000,000,c=23 yields −450; these calibrated values specify tested cutoff domains.

## V69 Lean translation and next theorem target

The formalization plan translates the arithmetic statements into a staged dependency chain: `tailDoubleProduct_factorization`; `fourHit_iff_twoAnchors`; `pairedAnchor_gcd_dvd`; `pairedAnchor_crt_phase`; `pairedAnchor_modulus_gt_cubeRoot`; `pairedAnchor_unique_prefix_m`; `equalAnchor_resonance`; `atMostOneTailPairDivisor`; `equalAnchor_odd_pair_bound`; `fourthOrderExactPairedAnchorCount`; `externalRoot_unique_shortPrefix`; `orientedTripleCount_eq_F3`; `orientedRootEnvelope_upper`; `combinedCertificate_of_U3`.

**Constructive closure target:** formulate an explicit target-only c(E), establish a uniform placement-sensitive upper envelope U(E,c(E)), and prove L₂(E)>U(E,c(E)) for all even E≥E₀, with separately verified arithmetic for 4≤E<E₀. The existing universal conditional results supply the deduction from this inequality to Goldbach existence.

## Primary supporting archives

- Batch 101: `Batch_101_Verified_Arithmetic.md`, `Batch_101_Audits_and_Source_Registry.zip`.
- Batch 102: `Batch_102_Verified_Arithmetic.md`, `Batch_102_Audits_and_Source_Registry.zip`.
- Batch 103: `Batch_103_Verified_Arithmetic.md`, `Batch_103_Lean_Handoff.md`, `Batch_103_Audits_and_Source_Registry.zip`.
- Batch 103 ZIP registry: all 27 members carry size and SHA-256 provenance, with the 25 listed source entries matching their archived bytes.
