# Batch 013 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / ProjectReview  
**Batch:** 013 of 057  
**Source date:** 2026-09-22  
**Source population:** 12 assigned LedgerLog files: 5 Markdown and 7 JSON, 103,211 bytes in the manifest.  
**Evidence class:** Exact arithmetic proof, exact definition, and stated-domain finite integer enumeration.  
**Method:** Source-anchored mathematical extraction with elementary divisibility proofs and independent exact-integer cross-checks for listed bounded examples.

## 1. Source register

| ID | Original source | Format |
|---|---|---|
| S01 | [5UP_Factorial_Reset_Vertical_Shield_Idea_2026-09-22.json](https://drive.google.com/file/d/1--jXhJkMJeIr82QRCYfUguGXZMgZvLiS/view) | JSON |
| S02 | [5UP_TrackB_Factorial_Bracket_AntiShield_Idea_v2_2026-09-22.json](https://drive.google.com/file/d/1Eu7u--pLWjlavQM-pBRjMHXChpI95eKr/view) | JSON |
| S03 | [5UP_Factorial_FirstOwner_Step1_V4_2026-09-22.md](https://drive.google.com/file/d/15izunDE8VrxXnukNwu56sDxbq8yiRifz/view) | MD |
| S04 | [5UP_Factorial_FirstOwner_Step1_V4_2026-09-22.json](https://drive.google.com/file/d/1eiNILp9I313e1vGQjQo76BraGMgXbM_7/view) | JSON |
| S05 | [5UP_Factorial_Coordinate_Step1_V3_2026-09-22.json](https://drive.google.com/file/d/1OA0doAmdzbunuSgcq_MWo0EJVdSoGapP/view) | JSON |
| S06 | [5UP_Factorial_Coordinate_Step1_V3_2026-09-22.md](https://drive.google.com/file/d/1_5ZD3v5d4INsLbR0fZzgAxjhTVT-3D46/view) | MD |
| S07 | [5UP_Factorial_Reset_Step1_Definitions_2026-09-22.json](https://drive.google.com/file/d/1zuZ_yQJ5uLFNVHmSZUrRtFh50Klhxpro/view) | JSON |
| S08 | [5UP_Factorial_Reset_Step1_Updated_Definitions_2026-09-22.md](https://drive.google.com/file/d/1Zn3twUn7UNe90NOZz05Cby8UpcsjVYJ7/view) | MD |
| S09 | [5UP_Factorial_Anchor_Step1_Definition_Audit_2026-09-22.md](https://drive.google.com/file/d/1WvpHIo0GoDI3Z5-jmr-xKbqfGJLb1PVz/view) | MD |
| S10 | [5UP_TrackB_Primorial_Multiplier_Exponent_Factorial_Bridge_Idea_2026-09-22.json](https://drive.google.com/file/d/1z_293FZlWnsygY-Wffeg0vYnOc8ewYB0/view) | JSON |
| S11 | [5UP_TrackB_Primorial_Multiplier_Exponent_Factorial_Bridge_2026-09-22.md](https://drive.google.com/file/d/1aqhMZ5B8fqRysAtzQ5ZpnJqsxZdRQ2tD/view) | MD |
| S12 | [5UP_Factorial_Anchor_Idea_2026-09-22.json](https://drive.google.com/file/d/13wGS0Dz44C2Df9Gj5DDfqrZcVwIonD1h/view) | JSON |

## 2. Variable domains and notation

| Symbol | Definition and domain |
|---|---|
| \(N,n,m,d,k,b,e\) | Nonnegative or positive integers with explicit constraints in each result. \(d\) indexes a modular coordinate or a first-owner stage according to the statement. |
| \(C(N,d)\), \(S_N(d)\) | Quotient/remainder coordinate \((\lfloor N/d\rfloor,N\bmod d)\) for \(d\ge1\); full signature is indexed by \(2\le d\le N\). |
| \(K_{\mathrm{mag}},K_{\mathrm{div}},M_F\) | Factorial magnitude index, factorial divisor index, and resulting integer multiplier. |
| \(A,c,n\) | Positive factorial-reset anchor \(A=c n!\) with multiplier \(c\ge1\) and reset cutoff \(n\). |
| \(U_n,E_d(n),\operatorname{owner}\) | Full finite integer domain \(\{2,\ldots,n\}\), its least-divisor owner stage, and the owner function. |
| \(S_{\mathrm{surv}}(n)\) | Domain elements surviving integer owner stages through \(\lfloor\sqrt n\rfloor\). |
| \(V_N(b),L_e(N),v_b(N)\) | Power-divisibility exponent stack, exponent layer, and maximal whole-base exponent for \(b\ge2,N\ge1\). |
| \(v_p(N)\) | Standard prime \(p\)-adic valuation of positive integer \(N\). |
| \(P,L,U,x,y\) | Target, lower and upper factorial bracket endpoints, and forward/reverse positive gaps in bracket sections. |
| \(A_n=P_n^\#,p_n\) | Indexed primorial product of the first \(n\) primes and the \(n\)th prime. The value-indexed primorial \(n\#\) separately denotes the product of primes at most \(n\). |
| \(m,\Delta,p,q\) | Multiplier, integer shift, candidate prime, and base prime in primorial-multiple formulas. |

## 3. Verified mathematical records

### Euclidean modular state and outer-shell identities

#### PR-013-001 — Euclidean quotient–remainder decomposition

**Classification:** Universal arithmetic identity.

**Statement:** \(N=d\lfloor N/d\rfloor+(N\bmod d)\), with \(0\le N\bmod d<d\).

**Hypotheses / domain:** \(N\in\mathbb N,\ d\in\mathbb N_{>0}\).

**Proof or exact verification:** Euclidean division gives a unique quotient and least nonnegative remainder.

**Sources:** S03 §1; S06 §1; S08 §2.

#### PR-013-002 — Zero residual and divisor incidence

**Classification:** Universal arithmetic identity.

**Statement:** \(N\bmod d=0\iff d\mid N\).

**Hypotheses / domain:** \(N\ge0,\ d\ge1\).

**Proof or exact verification:** The Euclidean remainder vanishes exactly at integer multiples of the modulus.

**Sources:** S03 §1; S09 §B.5; S12 definitions.

#### PR-013-003 — Full indexed modular signature

**Classification:** Exact definition.

**Statement:** \(S_N(d)=(\lfloor N/d\rfloor,N\bmod d)\), indexed by \(D(N)=\{d\in\mathbb N:2\le d\le N\}\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** This is the source-defined indexed coordinate map; its modulus index identifies each coordinate.

**Sources:** S03 §1; S06 §1; S08 §2; S09 §B.2–B.4.

#### PR-013-004 — Terminal Euclidean coordinate

**Classification:** Universal arithmetic identity.

**Statement:** \(S_N(N)=(1,0)\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** Division of \(N\) by itself has quotient one and remainder zero.

**Sources:** S03 §2; S06 §2; S09 §B.6.

#### PR-013-005 — Outer quotient-one shell

**Classification:** Universal arithmetic identity.

**Statement:** \(N/2<d<N\implies S_N(d)=(1,N-d)\).

**Hypotheses / domain:** \(N\ge2\), integer modulus \(d\).

**Proof or exact verification:** The bounds give \(1<N/d<2\), hence quotient one and remainder \(N-d\).

**Sources:** S03 §2; S04 outer_shell; S06 §2.

#### PR-013-006 — Outer shell positive residual

**Classification:** Universal arithmetic identity.

**Statement:** \(N/2<d<N\implies N\bmod d=N-d>0\).

**Hypotheses / domain:** \(N\ge2\), integer \(d\).

**Proof or exact verification:** The outer-shell formula gives a strictly positive remainder.

**Sources:** S03 §2; S06 §2.

#### PR-013-007 — Half-target zero boundary

**Classification:** Universal arithmetic identity.

**Statement:** \(S_N(N/2)=(2,0)\).

**Hypotheses / domain:** \(N\ge2\) even.

**Proof or exact verification:** The identity \(N=2(N/2)\) provides quotient two and zero remainder.

**Sources:** S03 §2; S06 §2.

#### PR-013-008 — Divisibility candidates bounded by half

**Classification:** Universal arithmetic identity.

**Statement:** \(1<d<N\land d\mid N\implies d\le N/2\).

**Hypotheses / domain:** \(N\ge2\), \(d\in\mathbb N\).

**Proof or exact verification:** Write \(N=kd\); the proper nonunit divisor conditions give \(k\ge2\).

**Sources:** S03 §2; S06 §2.

#### PR-013-009 — Modular addition remainder transport

**Classification:** Universal arithmetic identity.

**Statement:** \((A+B)\bmod d=((A\bmod d)+(B\bmod d))\bmod d\).

**Hypotheses / domain:** \(A,B\ge0,\ d\ge1\).

**Proof or exact verification:** Expand both operands by Euclidean division and reduce the sum modulo \(d\).

**Sources:** S03 §20; S05 modular_addition_transport; S06 §9.

#### PR-013-010 — Modular addition quotient carry

**Classification:** Universal arithmetic identity.

**Statement:** \(\lfloor(A+B)/d\rfloor=q_A+q_B+\lfloor(r_A+r_B)/d\rfloor\), where \(A=q_Ad+r_A\), \(B=q_Bd+r_B\).

**Hypotheses / domain:** \(A,B\ge0,\ d\ge1,\ 0\le r_A,r_B<d\).

**Proof or exact verification:** The coefficient of \(d\) in the sum is corrected by the integer carry of the two residuals.

**Sources:** S03 §20; S06 §9.

#### PR-013-011 — Modular multiplication remainder transport

**Classification:** Universal arithmetic identity.

**Statement:** \((AB)\bmod d=((A\bmod d)(B\bmod d))\bmod d\).

**Hypotheses / domain:** \(A,B\ge0,\ d\ge1\).

**Proof or exact verification:** Multiply the Euclidean decompositions and reduce their product modulo \(d\).

**Sources:** S03 §21; S05 modular_multiplication_transport; S06 §10.

#### PR-013-012 — Modular multiplication quotient transport

**Classification:** Universal arithmetic identity.

**Statement:** \(\lfloor AB/d\rfloor=q_Aq_Bd+q_Ar_B+q_Br_A+\lfloor r_Ar_B/d\rfloor\).

**Hypotheses / domain:** \(A=q_Ad+r_A,\ B=q_Bd+r_B,\ 0\le r_A,r_B<d,\ d\ge1\).

**Proof or exact verification:** Expand \((q_Ad+r_A)(q_Bd+r_B)\), and collect integer multiples of \(d\).

**Sources:** S03 §21; S06 §10.

#### PR-013-013 — Additive and multiplicative coordinate agreement

**Classification:** Universal arithmetic identity.

**Statement:** Applying the stated modular transport identities to any exact additive or multiplicative expression for \(N\) produces \(S_N(d)\) at every positive modulus \(d\).

**Hypotheses / domain:** Finite expressions evaluated in \(\mathbb N\); \(d\ge1\).

**Proof or exact verification:** Both constructions satisfy the same unique Euclidean quotient/remainder decomposition for the same integer \(N\).

**Sources:** S05 dual_signature_identity; S06 §11.

### Factorial scale, reset classes, and reverse coordinates

#### PR-013-014 — Factorial magnitude bracket

**Classification:** Universal arithmetic identity.

**Statement:** \(K_{\mathrm{mag}}(N)=\max\{k\ge1:k!\le N\}\) satisfies \(K_{\mathrm{mag}}(N)!\le N<(K_{\mathrm{mag}}(N)+1)!\).

**Hypotheses / domain:** \(N\ge1\).

**Proof or exact verification:** Factorials increase strictly for indices at least two and exceed each fixed positive \(N\) at a finite index.

**Sources:** S03 §4.1; S05 factorial_magnitude; S06 §3.

#### PR-013-015 — Factorial divisor pillar

**Classification:** Universal arithmetic identity.

**Statement:** \(K_{\mathrm{div}}(N)=\max\{k\ge1:k!\mid N\}\), with \(N=K_{\mathrm{div}}(N)!\,M_F(N)\).

**Hypotheses / domain:** \(N\ge1\).

**Proof or exact verification:** The divisor set contains index one; factorial growth bounds admissible indices; exact divisibility defines integer multiplier \(M_F\).

**Sources:** S03 §5; S05 factorial_divisor_depth; S06 §5.

#### PR-013-016 — Maximal divisor-pillar multiplier condition

**Classification:** Universal arithmetic identity.

**Statement:** \((K_{\mathrm{div}}(N)+1)\nmid M_F(N)\).

**Hypotheses / domain:** \(N\ge1\), \(N=K_{\mathrm{div}}(N)!M_F(N)\).

**Proof or exact verification:** Divisibility by the next integer would make the next factorial divide \(N\), contradicting maximality.

**Sources:** S03 §5; S06 §5.

#### PR-013-017 — Factorial expansion

**Classification:** Universal arithmetic identity.

**Statement:** Every \(N\in\mathbb N\) has a finite expansion \(N=\sum_{k=1}^{K} a_k k!\) with \(0\le a_k\le k\).

**Hypotheses / domain:** \(N\ge0\), integer factoradic digits \(a_k\).

**Proof or exact verification:** Successively divide the remaining integer by the largest available factorial; each remainder is bounded by the next smaller factorial.

**Sources:** S03 §4.2; S05 factoradic_wave; S06 §4.

#### PR-013-018 — Factoradic cell refinement

**Classification:** Universal arithmetic identity.

**Statement:** \(k!=k(k-1)!\); therefore a segment of length \(k!\) comprises \(k\) successive segments of length \((k-1)!\).

**Hypotheses / domain:** \(k\ge2\).

**Proof or exact verification:** The factorial recursion gives the exact cell count.

**Sources:** S03 §4.2; S06 §4.

#### PR-013-019 — Canonical factorial reset

**Classification:** Universal arithmetic identity.

**Statement:** \(d\mid n!\) for every \(1\le d\le n\).

**Hypotheses / domain:** \(n\ge1\), \(1\le d\le n\).

**Proof or exact verification:** The integer \(d\) occurs as a factor in the factorial product.

**Sources:** S01 established_arithmetic; S03 §3; S07 factorial_reset_family; S12 established_facts.

#### PR-013-020 — Positive factorial reset class

**Classification:** Exact equivalence of definitions.

**Statement:** \(\operatorname{FactorialReset}(A,n)\iff A>0\land n!\mid A\), equivalently \(A=c\,n!\) for some integer \(c\ge1\).

**Hypotheses / domain:** \(n\ge1\), \(A\in\mathbb N_{>0}\).

**Proof or exact verification:** The definition of integer divisibility gives a positive integral multiplier.

**Sources:** S01 definitions; S03 §3; S07 definitions; S08 §4.

#### PR-013-021 — Generalized reset range

**Classification:** Universal arithmetic identity.

**Statement:** \(\operatorname{FactorialReset}(A,n)\land1\le d\le n\implies d\mid A\).

**Hypotheses / domain:** \(A>0,\ n\ge1,\ 1\le d\le n\).

**Proof or exact verification:** Combine \(d\mid n!\) with \(n!\mid A\) using transitivity.

**Sources:** S01 established_arithmetic; S03 §3; S08 §5.

#### PR-013-022 — Minimal positive factorial reset

**Classification:** Universal arithmetic identity.

**Statement:** \(A\in\mathcal A_n=\{c n!:c\ge1\}\implies A\ge n!\), with equality at \(c=1\).

**Hypotheses / domain:** \(n\ge1\), positive integral \(c\).

**Proof or exact verification:** The product of the positive factorial and \(c\ge1\) is at least the factorial.

**Sources:** S03 §3; S06 §7; S08 §4.

#### PR-013-023 — Common-reset residue invariance

**Classification:** Universal arithmetic identity.

**Statement:** \(A\bmod d=0\), and \((A+k)\bmod d=k\bmod d\) whenever \(d\mid A\).

**Hypotheses / domain:** \(A,k\ge0,\ d\ge1,\ d\mid A\).

**Proof or exact verification:** Replace \(A\) with an integer multiple of \(d\) in the modular expression.

**Sources:** S01 established_arithmetic; S08 §5; S12 established_facts.

#### PR-013-024 — Reverse reset congruence

**Classification:** Universal arithmetic identity.

**Statement:** \(A-k\equiv-k\pmod d\) whenever \(d\mid A\).

**Hypotheses / domain:** \(A,k\in\mathbb Z,\ d\ge1,\ d\mid A\).

**Proof or exact verification:** Subtract \(k\) from \(A\equiv0\pmod d\).

**Sources:** S01 established_arithmetic; S07 step2_targets; S08 §8; S12 established_facts.

#### PR-013-025 — Reverse zero-support equivalence

**Classification:** Universal arithmetic identity.

**Statement:** \(d\mid(A-k)\iff d\mid k\).

**Hypotheses / domain:** \(A,k\in\mathbb Z,\ d\ge1,\ d\mid A\); natural-number reverse points use \(0\le k\le A\).

**Proof or exact verification:** The congruence classes of \(A-k\) and \(-k\) modulo \(d\) coincide.

**Sources:** S08 §8; S09 §B.8; S12 established_facts.

#### PR-013-026 — Reverse anchor pullback reconstruction

**Classification:** Universal arithmetic identity.

**Statement:** If \(x=A-k\), then \(C(A-x,d)=C(k,d)\).

**Hypotheses / domain:** \(A,k\in\mathbb N,\ 0\le k\le A,\ d\ge1\).

**Proof or exact verification:** The identity \(A-(A-k)=k\) restores the original integer before quotient/remainder evaluation.

**Sources:** S09 §B.9–C.

#### PR-013-027 — Factorial reverse-point zero support

**Classification:** Universal arithmetic identity.

**Statement:** \(d\mid(n!-k)\iff d\mid k\) for every \(1\le d\le n\).

**Hypotheses / domain:** \(n\ge1,\ 0\le k\le n!\); reverse point in \(\mathbb N\).

**Proof or exact verification:** Apply factorial divisibility and the reverse zero-support equivalence.

**Sources:** S09 §B.7–C; S12 established_facts.

### Divisor-support detection, first-owner layers, and prime reconstruction

#### PR-013-028 — Full zero-residual support

**Classification:** Exact set identity.

**Statement:** \(Z_0(N)=\{d:2\le d\le N,\ d\mid N\}=\{d\in D(N):N\bmod d=0\}\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** Zero remainder is equivalent to divisibility at each indexed modulus.

**Sources:** S08 §9; S09 §B.5; S12 definitions.

#### PR-013-029 — Singular terminal-zero criterion

**Classification:** Exact definition.

**Statement:** \(\operatorname{STZ}(N)\iff Z_0(N)=\{N\}\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** This is the source-defined finite divisor-support predicate.

**Sources:** S08 §10; S09 §B.6; S12 definitions.

#### PR-013-030 — Singular terminal zero characterizes primes

**Classification:** Universal arithmetic identity.

**Statement:** \(\operatorname{STZ}(N)\iff N\text{ is prime}\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** Each prime has only the positive divisors 1 and itself; each composite has a proper divisor between 2 and itself.

**Sources:** S08 §10; S09 §B.6; S12 established_facts.

#### PR-013-031 — Composite detection in the square-root prefix

**Classification:** Universal arithmetic identity.

**Statement:** \(\exists d,\ 2\le d\le\lfloor\sqrt N\rfloor\land d\mid N\iff N\text{ is composite}\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** In a composite factorization, the smaller nonunit factor lies at or below the square root; a detected proper factor gives compositeness.

**Sources:** S03 §10; S04 sqrt_cutoff; S09 §B.5.

#### PR-013-032 — Unique least integer divisor

**Classification:** Universal arithmetic identity.

**Statement:** \(\operatorname{owner}(m)=\min\{d:2\le d\le m,\ d\mid m\}\) is a uniquely defined integer. 

**Hypotheses / domain:** \(m\ge2\).

**Proof or exact verification:** The finite divisor set contains \(m\) and therefore has a unique minimum.

**Sources:** S03 §6; S04 first_owner.

#### PR-013-033 — Least integer owner is prime

**Classification:** Universal arithmetic identity.

**Statement:** \(\operatorname{owner}(m)\) is prime. 

**Hypotheses / domain:** \(m\ge2\).

**Proof or exact verification:** If the least divisor were composite, one of its smaller factors would divide \(m\), contrary to its minimality.

**Sources:** S03 §8; S04 first_owner.

#### PR-013-034 — Integer owner equals least prime factor

**Classification:** Universal arithmetic identity.

**Statement:** \(\operatorname{owner}(m)=\operatorname{lpf}(m)\).

**Hypotheses / domain:** \(m\ge2\), with \(\operatorname{lpf}(p)=p\) for primes.

**Proof or exact verification:** The owner is a prime divisor and is at most every other nonunit divisor.

**Sources:** S03 §6; S04 first_owner.

#### PR-013-035 — All-integer first-owner layer

**Classification:** Exact set definition.

**Statement:** \(E_d(n)=\{m\in\{2,\ldots,n\}:\operatorname{owner}(m)=d\}\).

**Hypotheses / domain:** \(n\ge2,\ 2\le d\le n\).

**Proof or exact verification:** Selecting the least dividing stage is equivalent to the source stage rule \(d\mid m\) with first ownership.

**Sources:** S03 §6; S04 first_owner.

#### PR-013-036 — Owner-layer horizontal disjointness

**Classification:** Universal arithmetic identity.

**Statement:** \(d\ne j\implies E_d(n)\cap E_j(n)=\varnothing\).

**Hypotheses / domain:** \(n\ge2,\ 2\le d,j\le n\).

**Proof or exact verification:** An integer has a unique minimum divisor-stage index.

**Sources:** S03 §7; S04 first_owner.

#### PR-013-037 — Full first-owner partition

**Classification:** Universal arithmetic identity.

**Statement:** \(\{2,\ldots,n\}=\bigsqcup_{d=2}^{n}E_d(n)\).

**Hypotheses / domain:** \(n\ge2\).

**Proof or exact verification:** Every domain element has one owner, and distinct ownership layers are disjoint.

**Sources:** S03 §6–7; S04 first_owner.

#### PR-013-038 — First-owner layer prime-stage criterion

**Classification:** Universal arithmetic identity.

**Statement:** \(E_d(n)\ne\varnothing\iff d\text{ is prime}\).

**Hypotheses / domain:** \(n\ge2,\ 2\le d\le n\).

**Proof or exact verification:** A prime stage owns itself. A composite stage has a smaller positive divisor that divides each of its multiples.

**Sources:** S03 §8; S04 first_owner.

#### PR-013-039 — Composite stage emptiness

**Classification:** Universal arithmetic identity.

**Statement:** \(d\text{ composite}\implies E_d(n)=\varnothing\).

**Hypotheses / domain:** \(2\le d\le n\).

**Proof or exact verification:** Choose a proper nonunit divisor \(j<d\); every multiple of \(d\) belongs to a smaller divisibility stage.

**Sources:** S03 §8; S04 first_owner.

#### PR-013-040 — Prime-stage self-ownership

**Classification:** Universal arithmetic identity.

**Statement:** \(d\text{ prime}\implies d\in E_d(n)\).

**Hypotheses / domain:** \(n\ge2,\ 2\le d\le n\).

**Proof or exact verification:** A prime divides itself and is its own least nonunit divisor.

**Sources:** S03 §8; S04 first_owner.

#### PR-013-041 — Horizontal owner cardinality addition

**Classification:** Universal arithmetic identity.

**Statement:** \(\left|\bigcup_{d\in J}E_d(n)\right|=\sum_{d\in J}|E_d(n)|\) for any finite \(J\subseteq\{2,\ldots,n\}\).

**Hypotheses / domain:** \(n\ge2\).

**Proof or exact verification:** The layers indexed by distinct owners form a pairwise disjoint finite family.

**Sources:** S03 §7, §17; S04 pie_relation.

#### PR-013-042 — Square-root owner bound for composites

**Classification:** Universal arithmetic identity.

**Statement:** \(m\text{ composite}\land2\le m\le n\implies\operatorname{owner}(m)\le\lfloor\sqrt n\rfloor\).

**Hypotheses / domain:** \(n\ge2\).

**Proof or exact verification:** The least prime divisor is bounded by the smaller factor of a composite factorization, and \(\sqrt m\le\sqrt n\).

**Sources:** S03 §10; S04 sqrt_cutoff.

#### PR-013-043 — High survivor characterization

**Classification:** Universal arithmetic identity.

**Statement:** \(\{2,\ldots,n\}\setminus\bigcup_{2\le d\le\lfloor\sqrt n\rfloor}E_d(n)=\{p:\lfloor\sqrt n\rfloor<p\le n,\ p\text{ prime}\}\).

**Hypotheses / domain:** \(n\ge2\).

**Proof or exact verification:** Square-root coverage removes every composite; primes up to the cutoff are owned at their self-stage; higher primes remain.

**Sources:** S03 §10; S04 sqrt_cutoff.

#### PR-013-044 — Derived prime inventory

**Classification:** Universal arithmetic identity.

**Statement:** \(\{p\le n:p\text{ prime}\}=\{d:2\le d\le\lfloor\sqrt n\rfloor,\ E_d(n)\ne\varnothing\}\;\sqcup\; S_{\mathrm{surv}}(n)\).

**Hypotheses / domain:** \(n\ge2\).

**Proof or exact verification:** The first set contains the primes through the cutoff; survivor characterization supplies the remaining primes.

**Sources:** S03 §11; S04 primorial_reconstruction.

#### PR-013-045 — Factorial extracted-product partition

**Classification:** Universal arithmetic identity.

**Statement:** \(\left(\prod_{d=2}^{\lfloor\sqrt n\rfloor}\prod_{m\in E_d(n)}m\right)\left(\prod_{m\in S_{\mathrm{surv}}(n)}m\right)=n!\).

**Hypotheses / domain:** \(n\ge2\), empty products equal 1.

**Proof or exact verification:** The extracted owner layers and the survivor set partition the factors \(2,\ldots,n\) with multiplicity one per domain element.

**Sources:** S03 §12; S04 primorial_reconstruction.

#### PR-013-046 — Primorial reconstruction from owner stages

**Classification:** Universal arithmetic identity.

**Statement:** \(n\#=\left(\prod_{\substack{2\le d\le\lfloor\sqrt n\rfloor\\E_d(n)\ne\varnothing}}d\right)\left(\prod_{m\in S_{\mathrm{surv}}(n)}m\right)\), where \(n\#=\prod_{p\le n,\ p\text{ prime}}p\).

**Hypotheses / domain:** \(n\ge2\).

**Proof or exact verification:** The two factors partition prime labels through \(n\), by the prime-stage and survivor theorems.

**Sources:** S03 §11; S04 primorial_reconstruction.

#### PR-013-047 — Factorial detection-pillar divisor support

**Classification:** Universal arithmetic identity.

**Statement:** Every composite \(m\le N\) possesses an owner-stage divisor in \(\{2,\ldots,\lfloor\sqrt N\rfloor\}\), each dividing \(\lfloor\sqrt N\rfloor!\).

**Hypotheses / domain:** \(N\ge2\).

**Proof or exact verification:** Combine composite square-root coverage with factorial divisibility.

**Sources:** S03 §19; S04 detection_vs_direct_pillars.

#### PR-013-048 — Direct-factor factorial-pillar support

**Classification:** Universal arithmetic identity.

**Statement:** Every proper nonunit divisor \(d\) of \(N\) divides \(\lfloor N/2\rfloor!\).

**Hypotheses / domain:** \(N\ge4\), \(1<d<N\), \(d\mid N\).

**Proof or exact verification:** The divisor bound \(d\le N/2\) places \(d\) among the factors in \(\lfloor N/2\rfloor!\).

**Sources:** S03 §19; S04 detection_vs_direct_pillars.

### Vertical exponent stacks and valuation arithmetic

#### PR-013-049 — Stacked exponent fiber

**Classification:** Exact set definition.

**Statement:** \(V_N(b)=\{e\ge1:b^e\mid N\}\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2\).

**Proof or exact verification:** This is the source-defined base-power incidence set.

**Sources:** S03 §14; S04 exponent_fiber.

#### PR-013-050 — Exponent fiber nesting

**Classification:** Universal arithmetic identity.

**Statement:** \(b^e\mid N\land1\le j\le e\implies b^j\mid N\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2,\ e\ge1\).

**Proof or exact verification:** Write \(b^e=b^jb^{e-j}\) and apply divisibility transitivity.

**Sources:** S03 §14; S04 exponent_fiber.

#### PR-013-051 — Exponent stack is an initial interval

**Classification:** Universal arithmetic identity.

**Statement:** \(V_N(b)=\{1,2,\ldots,v_b(N)\}\) when \(v_b(N)\ge1\), and \(V_N(b)=\varnothing\) when \(v_b(N)=0\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2\), \(v_b(N)=\max\{e\ge0:b^e\mid N\}\).

**Proof or exact verification:** The exponent incidence is downward closed and finite because \(b^e>N\) at sufficiently large \(e\).

**Sources:** S03 §14; S04 exponent_fiber.

#### PR-013-052 — Exponent layer duality

**Classification:** Universal arithmetic identity.

**Statement:** \(L_e(N)=\{b\ge2:b^e\mid N\}\) satisfies \(e\in V_N(b)\iff b\in L_e(N)\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2,\ e\ge1\).

**Proof or exact verification:** Both membership statements express the same divisibility proposition.

**Sources:** S03 §15; S04 exponent_fiber.

#### PR-013-053 — Exponent layer nesting

**Classification:** Universal arithmetic identity.

**Statement:** \(L_{e+1}(N)\subseteq L_e(N)\).

**Hypotheses / domain:** \(N\ge1,\ e\ge1\).

**Proof or exact verification:** Every base satisfying \(b^{e+1}\mid N\) also satisfies \(b^e\mid N\).

**Sources:** S03 §15.

#### PR-013-054 — Exact base-power depth predicate

**Classification:** Exact equivalence of definitions.

**Statement:** \(\operatorname{VerticalShieldDepth}(N,b,e)\iff b^e\mid N\land b^{e+1}\nmid N\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2,\ e\ge0\).

**Proof or exact verification:** The statement is the source-defined maximal exponent condition.

**Sources:** S03 §24; S07 vertical_shield; S08 §12.

#### PR-013-055 — Quotient-tower closed form

**Classification:** Universal arithmetic identity.

**Statement:** \(Q_b^{(j)}(N)=\left\lfloor N/b^j\right\rfloor\) for \(Q_b^{(0)}(N)=N\), \(Q_b^{(j+1)}(N)=\lfloor Q_b^{(j)}(N)/b\rfloor\).

**Hypotheses / domain:** \(N\ge0,\ b\ge2,\ j\ge0\).

**Proof or exact verification:** Induction uses the associativity of nested integer-floor division by positive integers.

**Sources:** S03 §22; S05 vertical_shield; S06 §12.

#### PR-013-056 — Zero-residual quotient prefix

**Classification:** Universal arithmetic identity.

**Statement:** \(b^e\mid N\iff Q_b^{(j)}(N)\bmod b=0\text{ for every }0\le j<e\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2,\ e\ge0\).

**Proof or exact verification:** The base-\(b\) digit expansion has the lowest \(e\) digits zero precisely when the integer is divisible by \(b^e\).

**Sources:** S03 §22; S06 §12–13; S08 §12.

#### PR-013-057 — Exact depth from terminal prefix

**Classification:** Universal arithmetic identity.

**Statement:** \(v_b(N)=e\iff\bigl(\forall 0\le j<e,\ Q_b^{(j)}(N)\bmod b=0\bigr)\land Q_b^{(e)}(N)\bmod b\ne0\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2,\ e\ge0\).

**Proof or exact verification:** The initial-zero criterion gives \(b^e\mid N\), and the next digit certifies \(b^{e+1}\nmid N\).

**Sources:** S03 §22; S06 §13; S08 §12.

#### PR-013-058 — Generic base-power stripped core

**Classification:** Universal arithmetic identity.

**Statement:** If \(N=b^e S\) and \(v_b(N)=e\), then \(b\nmid S\).

**Hypotheses / domain:** \(N\ge1,\ b\ge2,\ e\ge0\).

**Proof or exact verification:** Divisibility \(b\mid S\) would yield \(b^{e+1}\mid N\), contradicting maximality of \(e\).

**Sources:** S07 vertical_shield; S08 §14.

#### PR-013-059 — Prime-base stripped core coprimality

**Classification:** Universal arithmetic identity.

**Statement:** \(\gcd\bigl(N/p^{v_p(N)},p\bigr)=1\).

**Hypotheses / domain:** \(N\ge1\), \(p\) prime.

**Proof or exact verification:** After removal of the maximal prime power, the quotient has zero \(p\)-valuation and hence gcd one with \(p\).

**Sources:** S01 established_arithmetic; S08 §14.

#### PR-013-060 — Prime valuation of a factorial

**Classification:** Universal arithmetic identity.

**Statement:** \(v_p(n!)=\sum_{j\ge1}\lfloor n/p^j\rfloor\), with finitely many positive summands.

**Hypotheses / domain:** \(n\ge0\), \(p\) prime.

**Proof or exact verification:** Each multiple of \(p^j\) in the factorial contributes one unit to the exponent at level \(j\).

**Sources:** S01 vertical_shield; S02 exact_identities; S10 factorial_review; S11 §4.

#### PR-013-061 — Prime-valuation additivity on factorial multiples

**Classification:** Universal arithmetic identity.

**Statement:** \(v_p(cn!)=v_p(c)+v_p(n!)\).

**Hypotheses / domain:** \(c\ge1,\ n\ge0\), \(p\) prime.

**Proof or exact verification:** Prime valuations add under products of positive integers.

**Sources:** S01 established_arithmetic; S07 vertical_shield; S08 §15.

#### PR-013-062 — Square-multiple valuation increment

**Classification:** Universal arithmetic identity.

**Statement:** \(v_p(c^2n!)=v_p(n!)+2v_p(c)\).

**Hypotheses / domain:** \(c\ge1,\ n\ge0\), \(p\) prime.

**Proof or exact verification:** Apply valuation additivity and \(v_p(c^2)=2v_p(c)\).

**Sources:** S01 square_multiple_track; S08 §16.

#### PR-013-063 — Square-multiple valuation parity

**Classification:** Universal arithmetic identity.

**Statement:** \(v_p(c^2n!)\equiv v_p(n!)\pmod2\).

**Hypotheses / domain:** \(c\ge1,\ n\ge0\), \(p\) prime.

**Proof or exact verification:** The additional valuation term \(2v_p(c)\) is even.

**Sources:** S01 square_multiple_track; S08 §16.

#### PR-013-064 — Horizontal owner with vertical incidence

**Classification:** Exact representation.

**Statement:** For \(m\ge2\), the pair \(\bigl(\operatorname{owner}(m),\{(b,e):b\ge2,e\ge1,b^e\mid m\}\bigr)\) consists of a unique owner and its exact power-divisibility incidences.

**Hypotheses / domain:** \(m\ge2\).

**Proof or exact verification:** Owner uniqueness and exponent-incidence definitions make both coordinates well-defined.

**Sources:** S03 §16; S04 owner_exponent_fiber.

#### PR-013-065 — Vertical prime stack for twelve

**Classification:** Exact finite arithmetic.

**Statement:** \(\operatorname{owner}(12)=2\) and the prime-base exponent incidences are \(\{(2,1),(2,2),(3,1)\}\).

**Hypotheses / domain:** Integer \(m=12\), prime bases.

**Proof or exact verification:** Use \(12=2^2\cdot3\) and exact power divisibility.

**Sources:** S03 §16.

#### PR-013-066 — Vertical prime stack for thirty-six

**Classification:** Exact finite arithmetic.

**Statement:** \(\operatorname{owner}(36)=2\) and the prime-base exponent incidences are \(\{(2,1),(2,2),(3,1),(3,2)\}\).

**Hypotheses / domain:** Integer \(m=36\), prime bases.

**Proof or exact verification:** Use \(36=2^2\cdot3^2\) and exact power divisibility.

**Sources:** S03 §16.

### Factorial brackets and two-sided signatures

#### PR-013-067 — Consecutive factorial bracket gaps

**Classification:** Universal arithmetic identity.

**Statement:** For \(L=k!<P<(k+1)!=U\), with \(x=P-L\), \(y=U-P\), \(P=L+x=U-y\).

**Hypotheses / domain:** \(k\ge1\), integer \(P\) strictly within the bracket.

**Proof or exact verification:** The forward and reverse equalities are the definitions of the two positive gaps.

**Sources:** S02 exact_identities; S06 §8; S08 §6–7.

#### PR-013-068 — Factorial bracket gap conservation

**Classification:** Universal arithmetic identity.

**Statement:** \(x+y=U-L=k\,k!\).

**Hypotheses / domain:** \(L=k!,U=(k+1)!,\ L<P<U\).

**Proof or exact verification:** Add \(P-L\) and \(U-P\) and use \((k+1)!=(k+1)k!\).

**Sources:** S02 exact_identities; S08 §7.

#### PR-013-069 — Factorial bracket lower quotient/remainder

**Classification:** Universal arithmetic identity.

**Statement:** Writing \(P=tL+r\) with \(0\le r<L\) gives \(x=(t-1)L+r\).

**Hypotheses / domain:** \(L=k!>0,\ L<P<U\), \(t=\lfloor P/L\rfloor\).

**Proof or exact verification:** Subtract \(L\) from the Euclidean decomposition of \(P\).

**Sources:** S02 exact_identities.

#### PR-013-070 — Factorial bracket complementary endpoint identity

**Classification:** Universal arithmetic identity.

**Statement:** \(P-p=L+(x-p)=U-(y+p)\).

**Hypotheses / domain:** \(L<P<U\), integers \(p,x,y\), computed in \(\mathbb Z\).

**Proof or exact verification:** Substitute the two gap expressions for \(P\) and subtract \(p\).

**Sources:** S02 exact_identities.

#### PR-013-071 — Forward bracket residue reconstruction

**Classification:** Universal arithmetic identity.

**Statement:** If \(d\mid L\), then \((P-p)\bmod d=(x-p)\bmod d\).

**Hypotheses / domain:** \(d\ge1\), integers \(P,p,x\), \(P=L+x\).

**Proof or exact verification:** The multiple \(L\) vanishes modulo \(d\).

**Sources:** S02 exact_identities.

#### PR-013-072 — Reverse bracket residue reconstruction

**Classification:** Universal arithmetic identity.

**Statement:** If \(d\mid U\), then \(P-p\equiv-(y+p)\pmod d\).

**Hypotheses / domain:** \(d\ge1\), integers \(P,p,y\), \(P=U-y\).

**Proof or exact verification:** The multiple \(U\) vanishes modulo \(d\).

**Sources:** S02 exact_identities.

#### PR-013-073 — Forward/reverse gap phase agreement

**Classification:** Universal arithmetic identity.

**Statement:** \(d\mid L\implies x\equiv-y\pmod d\).

**Hypotheses / domain:** \(L=k!,U=(k+1)!,\ d\ge1,\ d\mid L\).

**Proof or exact verification:** As \(L\mid U\), both endpoints vanish modulo \(d\) and \(L+x=U-y\).

**Sources:** S02 exact_identities.

#### PR-013-074 — Lower-factorial full coordinate reconstruction

**Classification:** Universal arithmetic identity.

**Statement:** \(C(P,d)=(L/d+\lfloor x/d\rfloor,\ x\bmod d)\).

**Hypotheses / domain:** \(P=L+x,\ x\ge0,\ d\ge1,\ d\mid L\).

**Proof or exact verification:** Write \(L=(L/d)d\) and apply Euclidean division to \(x\).

**Sources:** S01 factorial_bracket; S08 §7; S02 exact_identities.

#### PR-013-075 — Upper-factorial reverse coordinate with zero gap remainder

**Classification:** Universal arithmetic identity.

**Statement:** If \(y=q_yd\), then \(C(P,d)=(U/d-q_y,0)\).

**Hypotheses / domain:** \(P=U-y\ge0,\ d\mid U,\ d\ge1,\ y\ge0\).

**Proof or exact verification:** Subtract the exact multiple \(y\) from \(U\), retaining integral quotient and zero remainder.

**Sources:** S01 factorial_bracket; S08 §7.

#### PR-013-076 — Upper-factorial reverse coordinate with positive gap remainder

**Classification:** Universal arithmetic identity.

**Statement:** If \(y=q_yd+r_y\), \(0<r_y<d\), then \(C(P,d)=(U/d-q_y-1,d-r_y)\).

**Hypotheses / domain:** \(P=U-y\ge0,\ d\mid U,\ d\ge1\).

**Proof or exact verification:** Borrow one modulus from the quotient and convert the negative residual \(-r_y\) to \(d-r_y\).

**Sources:** S01 factorial_bracket; S08 §7.

#### PR-013-077 — Factorial bracket common-reset window

**Classification:** Universal arithmetic identity.

**Statement:** For \(d\le k\), \(P\equiv x\equiv-y\pmod d\).

**Hypotheses / domain:** \(L=k!<P<U=(k+1)!,\ 1\le d\le k\).

**Proof or exact verification:** The factorial divisor condition makes both \(L\) and \(U\) zero modulo \(d\).

**Sources:** S02 exact_identities; S08 §7.

#### PR-013-078 — Factorial bracket one-sided upper-reset extension

**Classification:** Universal arithmetic identity.

**Statement:** \(d=k+1\implies U\equiv0\pmod d\) and \(P\equiv-y\pmod d\).

**Hypotheses / domain:** \(k\ge1\), \(P=U-y\), \(d=k+1\).

**Proof or exact verification:** The factor \(k+1\) divides \((k+1)!\).

**Sources:** S02 exact_identities; S08 §7.

### Primorial multiple phases and base-prime valuations

#### PR-013-079 — Indexed primorial definition and squarefreeness

**Classification:** Exact definition and factorization.

**Statement:** \(A_n=P_n^\#=\prod_{i=1}^{n}p_i\), the product of the first \(n\) primes; each \(p_i\) occurs with exponent one.

**Hypotheses / domain:** \(n\ge1\), \(p_i\) the increasing prime sequence.

**Proof or exact verification:** Distinct primes occur once each in the indexed product.

**Sources:** S02 notation; S10 notation; S11 §1.

#### PR-013-080 — Primorial divisor support

**Classification:** Universal arithmetic identity.

**Statement:** \(q\mid A_n\iff q\in\{p_1,\ldots,p_n\}\) for prime \(q\).

**Hypotheses / domain:** \(n\ge1\), \(q\) prime.

**Proof or exact verification:** Unique prime factorization of the indexed primorial gives the exact set.

**Sources:** S10 exact_identities; S11 §2.

#### PR-013-081 — Primorial-multiple base residue reset

**Classification:** Universal arithmetic identity.

**Statement:** \(mA_n+\Delta\equiv\Delta\pmod q\) when \(q\mid A_n\).

**Hypotheses / domain:** \(n,m\ge1\), prime \(q\mid A_n\), integer shift \(\Delta\).

**Proof or exact verification:** The product \(mA_n\) is divisible by \(q\).

**Sources:** S02 exact_identities; S10 exact_identities; S11 §2.

#### PR-013-082 — Shifted complement base-prime criterion

**Classification:** Universal arithmetic identity.

**Statement:** \(q\mid(mA_n+\Delta-p)\iff p\equiv\Delta\pmod q\).

**Hypotheses / domain:** \(q\mid A_n\), integers \(m\ge1,\Delta,p\).

**Proof or exact verification:** Subtract \(p\) from the repeated base-residue relation.

**Sources:** S02 exact_identities; S10 exact_identities; S11 §2.

#### PR-013-083 — Unshifted base-prime self-candidate condition

**Classification:** Universal arithmetic identity.

**Statement:** \(q\mid(mA_n-p)\iff p=q\) for prime candidate \(p\) and base prime \(q\mid A_n\).

**Hypotheses / domain:** \(n,m\ge1\), primes \(p,q\), \(q\mid A_n\).

**Proof or exact verification:** The divisibility condition becomes \(q\mid p\), and the divisors of a prime are 1 and itself.

**Sources:** S10 exact_identities; S11 §2.

#### PR-013-084 — Base-prime valuation at a primorial multiple

**Classification:** Universal arithmetic identity.

**Statement:** \(v_q(mA_n)=1+v_q(m)\).

**Hypotheses / domain:** \(m\ge1\), \(q\) prime dividing the squarefree indexed primorial \(A_n\).

**Proof or exact verification:** Add \(v_q(A_n)=1\) and \(v_q(m)\) under multiplication.

**Sources:** S02 exact_identities; S10 exact_identities; S11 §3.

#### PR-013-085 — Primorial multiplier prime support union

**Classification:** Universal arithmetic identity.

**Statement:** \(\{q:q\text{ prime},\ q\mid mA_n\}=\{p_1,\ldots,p_n\}\cup\{q:q\text{ prime},\ q\mid m\}\).

**Hypotheses / domain:** \(n,m\ge1\).

**Proof or exact verification:** Prime divisibility of a product is equivalent to divisibility of at least one factor.

**Sources:** S10 exact_identities; S11 §2.

#### PR-013-086 — Higher prime-power reset condition

**Classification:** Universal arithmetic identity.

**Statement:** \(q^j\mid mA_n\iff q^{j-1}\mid m\).

**Hypotheses / domain:** \(j\ge1,\ m\ge1\), prime \(q\mid A_n\).

**Proof or exact verification:** The indexed primorial has exactly one factor \(q\); cancel it from both sides of the divisibility condition.

**Sources:** S10 exact_identities; S11 §3.

#### PR-013-087 — Higher-power multiplier phase period

**Classification:** Universal arithmetic identity.

**Statement:** \(m_1A_n\equiv m_2A_n\pmod{q^j}\iff m_1\equiv m_2\pmod{q^{j-1}}\).

**Hypotheses / domain:** \(j\ge1\), prime \(q\mid A_n\), integer multipliers \(m_1,m_2\).

**Proof or exact verification:** Factor \(A_n=qB\) with \(\gcd(B,q)=1\) and cancel the unit \(B\) modulo \(q^{j-1}\).

**Sources:** S11 §3.

#### PR-013-088 — Complement valuation at other prime candidates

**Classification:** Universal arithmetic identity.

**Statement:** \(q\mid E\land p\text{ prime}\land p\ne q\implies v_q(E-p)=0\).

**Hypotheses / domain:** \(E>p\ge2\), prime \(q\mid E\).

**Proof or exact verification:** The complement is congruent to \(-p\), which is a nonzero residue modulo \(q\).

**Sources:** S10 exact_identities; S11 §3.

#### PR-013-089 — Self-candidate complement valuation at depth at least two

**Classification:** Universal arithmetic identity.

**Statement:** \(v_q(E)\ge2\implies v_q(E-q)=1\).

**Hypotheses / domain:** \(q\) prime, \(E>q\), \(q^2\mid E\).

**Proof or exact verification:** Write \(E-q=q(E/q-1)\); the parenthesized factor is congruent to \(-1\pmod q\).

**Sources:** S10 exact_identities; S11 §3.

#### PR-013-090 — Primorial and nth-prime factorial radical

**Classification:** Universal arithmetic identity.

**Statement:** \(\operatorname{rad}(p_n!)=A_n\), where \(\operatorname{rad}(N)=\prod_{q\mid N,\ q\text{ prime}}q\).

**Hypotheses / domain:** \(n\ge1\), \(p_n\) the nth prime.

**Proof or exact verification:** The distinct prime divisors of \(p_n!\) are precisely the primes at most \(p_n\), namely \(p_1,\ldots,p_n\).

**Sources:** S10 factorial_review; S11 §4.

#### PR-013-091 — Factorial versus primorial prime-power support

**Classification:** Universal arithmetic identity.

**Statement:** \(v_q(p_n!)=\sum_{j\ge1}\lfloor p_n/q^j\rfloor\) for prime \(q\le p_n\), while \(v_q(A_n)=1\).

**Hypotheses / domain:** \(n\ge1\), prime \(q\le p_n\).

**Proof or exact verification:** Apply the factorial valuation sum and the distinct-factor indexed primorial construction.

**Sources:** S10 factorial_review; S11 §4.

#### PR-013-092 — Primorial-only bracket-prime residues

**Classification:** Universal arithmetic identity.

**Statement:** If \(q\mid A_n\), \(q\nmid L\), \(q\nmid U\), and \(A_n=L+x=U-y\), then \(x\equiv-L\pmod q\) and \(y\equiv U\pmod q\).

**Hypotheses / domain:** \(q\) prime, \(L=k!,\ U=(k+1)!\), strict bracket.

**Proof or exact verification:** Reduce \(x=A_n-L\) and \(y=U-A_n\) modulo \(q\).

**Sources:** S02 exact_identities.

#### PR-013-093 — Base-prime shielding at an unshifted target

**Classification:** Universal arithmetic identity.

**Statement:** For \(q\mid A_n\) and a prime candidate \(p\ne q\), \(q\nmid(mA_n-p)\).

**Hypotheses / domain:** \(n,m\ge1\), primes \(p,q\), \(q\mid A_n\).

**Proof or exact verification:** The unshifted criterion assigns the \(q\)-divisibility class to the single prime source \(p=q\).

**Sources:** S02 three_prime_layers; S11 §2.

### Exact finite instances documented in Batch 013 sources

#### PR-013-094 — V3 worked integer—factorial magnitude bracket

**Classification:** Exact finite arithmetic.

**Statement:** \(13!=6{,}227{,}020{,}800<36{,}288{,}000{,}000<14!=87{,}178{,}291{,}200\); hence \(K_{\mathrm{mag}}=13\).

**Hypotheses / domain:** \(N=36{,}288{,}000{,}000\).

**Proof or exact verification:** Exact integer factorial comparison.

**Sources:** S05 worked_example; S06 §6.1.

#### PR-013-095 — V3 worked integer—factoradic digits

**Classification:** Exact finite arithmetic.

**Statement:** \(36{,}288{,}000{,}000=5(13!)+10(12!)+9(11!)+1(10!)\).

**Hypotheses / domain:** \(N=36{,}288{,}000{,}000\).

**Proof or exact verification:** Direct multiplication and addition reproduce the integer exactly.

**Sources:** S05 worked_example; S06 §6.2.

#### PR-013-096 — V3 worked integer—factorial divisor pillar

**Classification:** Exact finite arithmetic.

**Statement:** \(36{,}288{,}000{,}000=10!\cdot10{,}000\), and \(K_{\mathrm{div}}=10\).

**Hypotheses / domain:** \(N=36{,}288{,}000{,}000\).

**Proof or exact verification:** Exact division gives multiplier 10,000; the integer 11 divides neither the multiplier nor \(N/10!\).

**Sources:** S05 worked_example; S06 §6.3.

#### PR-013-097 — V3 worked integer—vertical multiplier depth

**Classification:** Exact finite arithmetic.

**Statement:** \(10{,}000=10^4\) and \(v_{10}(10{,}000)=4\).

**Hypotheses / domain:** Factorial multiplier \(M_F=10{,}000\) of the worked integer.

**Proof or exact verification:** Four consecutive base-10 divisions have zero residual; the next quotient is one.

**Sources:** S05 worked_example; S06 §14.

#### PR-013-098 — V4 first-owner stages through fifty

**Classification:** Exact finite enumeration.

**Statement:** For \(n=50\), the nonempty owner-stage labels at \(2\le d\le\lfloor\sqrt{50}\rfloor=7\) are \(\{2,3,5,7\}\).

**Hypotheses / domain:** \(U_{50}=\{2,\ldots,50\}\).

**Proof or exact verification:** Direct finite enumeration of least divisors at stages 2 through 7.

**Sources:** S03 §9; S04 worked_example_50.

#### PR-013-099 — V4 stage-three owner layer at fifty

**Classification:** Exact finite enumeration.

**Statement:** \(E_3(50)=\{3,9,15,21,27,33,39,45\}\).

**Hypotheses / domain:** \(n=50,d=3\).

**Proof or exact verification:** Enumerate multiples of three in \([2,50]\) having least divisor three.

**Sources:** S03 §9; S04 worked_example_50.

#### PR-013-100 — V4 stage-five owner layer at fifty

**Classification:** Exact finite enumeration.

**Statement:** \(E_5(50)=\{5,25,35\}\).

**Hypotheses / domain:** \(n=50,d=5\).

**Proof or exact verification:** Enumerate multiples of five through fifty and select values with minimum nonunit divisor five.

**Sources:** S03 §9; S04 worked_example_50.

#### PR-013-101 — V4 stage-seven owner layer at fifty

**Classification:** Exact finite enumeration.

**Statement:** \(E_7(50)=\{7,49\}\).

**Hypotheses / domain:** \(n=50,d=7\).

**Proof or exact verification:** Enumerate least-divisor-seven values in the bounded domain.

**Sources:** S03 §9; S04 worked_example_50.

#### PR-013-102 — V4 composite owner stages at fifty

**Classification:** Exact finite enumeration.

**Statement:** \(E_4(50)=E_6(50)=\varnothing\).

**Hypotheses / domain:** \(n=50\).

**Proof or exact verification:** Each multiple of four or six has least divisor at a smaller integer stage.

**Sources:** S03 §9; S04 worked_example_50.

#### PR-013-103 — Tenth indexed primorial exact value

**Classification:** Exact finite arithmetic.

**Statement:** \(A_{10}=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29=6{,}469{,}693{,}230\).

**Hypotheses / domain:** Indexed primorial \(A_{10}\).

**Proof or exact verification:** Multiply the first ten primes.

**Sources:** S10 examples; S11 §1.

#### PR-013-104 — Hundredth indexed primorial factorial bracket

**Classification:** Exact finite arithmetic.

**Statement:** \(129!<A_{100}<130!\), with last base prime \(p_{100}=541\).

**Hypotheses / domain:** \(A_{100}=\prod_{i=1}^{100}p_i\).

**Proof or exact verification:** Exact arbitrary-precision integer product and factorial comparison; source records the bracket.

**Sources:** S02 exact_integer_brackets.

#### PR-013-105 — Thousandth indexed primorial factorial bracket

**Classification:** Exact finite arithmetic.

**Statement:** \(1270!<A_{1000}<1271!\), with last base prime \(p_{1000}=7919\).

**Hypotheses / domain:** \(A_{1000}=\prod_{i=1}^{1000}p_i\).

**Proof or exact verification:** Exact arbitrary-precision integer product and factorial comparison; source records the bracket.

**Sources:** S02 exact_integer_brackets.

#### PR-013-106 — Two-power scale at a squarefree indexed primorial

**Classification:** Exact identity for every indexed primorial.

**Statement:** \(2A_n=(A_n/2)2^2\) and \(4A_n=(A_n/2)2^3\) for \(n\ge1\).

**Hypotheses / domain:** \(n\ge1\), \(2\mid A_n\) and \(v_2(A_n)=1\).

**Proof or exact verification:** Factor the unique factor two from \(A_n\) and collect powers.

**Sources:** S10 examples; S11 §3.

#### PR-013-107 — Self-prime scale at indexed primorial

**Classification:** Universal arithmetic identity.

**Statement:** \(qA_n=(A_n/q)q^2\) for every base prime \(q\mid A_n\).

**Hypotheses / domain:** \(n\ge1\), prime \(q\mid A_n\).

**Proof or exact verification:** The indexed primorial contains the base prime exactly once.

**Sources:** S10 examples; S11 §3.

#### PR-013-108 — New-prime multiplier exponent

**Classification:** Universal arithmetic identity.

**Statement:** If prime \(r\nmid A_n\), then \(v_r(rA_n)=1\).

**Hypotheses / domain:** \(n\ge1\), prime \(r\) outside the indexed primorial.

**Proof or exact verification:** Valuation additivity gives \(v_r(r)+v_r(A_n)=1+0\).

**Sources:** S10 examples; S11 §3.

#### PR-013-109 — Canonical and inverse Unit coordinate prime case

**Classification:** Exact finite-dimensional coordinate identity.

**Statement:** For prime \(N\), the least-prime-factor Unit point is \((N,N,1)\) and the corresponding inverse point is \((N,1,N)\).

**Hypotheses / domain:** Prime integer \(N\ge2\).

**Proof or exact verification:** The least positive divisor greater than one of a prime is the prime itself.

**Sources:** S03 first_owner; S09 existing objects; S12 established_facts.

## 4. Extraction totals

- Assigned source files reviewed: **12**. 
- Individually numbered records: **109**. 
- Result kinds: exact definitions, unconditional statements with explicit integer domains, conditional arithmetic equivalences with their hypotheses, and exact bounded examples.

**Scope convention:** Every result is read with its own displayed hypotheses. Indexed primorial products, value-indexed primorials, factorial bracket magnitudes, factorial reset divisibility, horizontal owner partitions, and vertical exponent stacks retain their distinct source-defined meanings.
