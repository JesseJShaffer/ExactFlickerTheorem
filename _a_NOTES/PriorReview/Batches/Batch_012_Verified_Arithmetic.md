# Batch 012 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / ProjectReview  
**Batch:** 012 of 057  
**Source date:** 2026-09-22  
**Source population:** 12 assigned LedgerLog sources: 10 Markdown and 2 JSON; 126,665 bytes in the manifest  
**Method:** Exact arithmetic derivations, declared domains, and source-reported bounded computational or formal-build evidence.  

## 1. Source register

| ID | Source | Format |
|---|---|---|
| S01 | [RUN_MUR_OMC_HOLDOUT_2026-09-22__lib-aba53d67.md](https://drive.google.com/file/d/1-E9Pik1O4LeXE5iuFlbstSVMENt5TcSO/view) | MD |
| S02 | [5UP_MUR_OMC_Rigor_and_Bias_Audit_2026-09-22__lib-54226071.md](https://drive.google.com/file/d/1rDCXopfBYTRUa_aUdhNV-PWcSYaHMQYr/view) | MD |
| S03 | [5UP_5iBER_OMC_Integrated_Next_Research_Plan_2026-09-22__lib-6b8e41f0.md](https://drive.google.com/file/d/1pi-Th408JLi0V1k6tqmY-FJwGPnbn2LU/view) | MD |
| S04 | [RUN_MUR_OMC_DUAL_UNIVERSE_BRIDGE_2026-09-22__lib-6246cb11.md](https://drive.google.com/file/d/1dMp3qUrsViZ4Y9ub7RDLF7NimnmaTzJL/view) | MD |
| S05 | [5UP_Unit_Procession_Compatibility_Theorem_Package_V1_2026-09-22__lib-5224715c.md](https://drive.google.com/file/d/18Ydqt5AWDHxJvDdqS_H-vD2r8bg1msuu/view) | MD |
| S06 | [2026-09-22__BUILD_AND_STATUS__lib-84bba2c5.md](https://drive.google.com/file/d/1oT_p6GoHryYJnKYWSQiRamxOTWq77-Yl/view) | MD |
| S07 | [IDEA_5UP_Factorial_FirstOwner_Backend_2026-09-22.json](https://drive.google.com/file/d/1G_Pz8Ogx3_FuLKWetFvTIJ7wlS0CbCbq/view) | JSON |
| S08 | [5UP_Research_Checkpoint_2026-09-22_Night_Session.md](https://drive.google.com/file/d/1xhicN43qm5-I2Pt09EdsFD8_oqnAMI60/view) | MD |
| S09 | [5UP_V4_Unit_Procession_PrimeFree_Construction_Idea_2026-09-22.json](https://drive.google.com/file/d/1zbRWFiebeTkOPqMlSOoMSXk2IQhw0-el/view) | JSON |
| S10 | [5UP_V4_Unit_Procession_PrimeFree_Construction_Proposal_2026-09-22.md](https://drive.google.com/file/d/14G9Jlwmg4IlmFjv_PGlDdKoOgbXHidzl/view) | MD |
| S11 | [5UP_TrackB_Factorial_Bracket_AntiShield_v2_2026-09-22.md](https://drive.google.com/file/d/1AAOchEM2B7uN9l3ULiDp2ht8zU7yzTGZ/view) | MD |
| S12 | [5UP_Factorial_Reset_Vertical_Shield_Research_Update_2026-09-22.md](https://drive.google.com/file/d/1bm6Kh8a6CsFPS3Qh9-Tol4xj3oNLB3Ws/view) | MD |

## 2. Variable dictionaries and populations

| Symbol | Exact meaning and declared domain |
|---|---|
| \(N,n,m,d,b,e\) | Natural-number, divisor-stage, base, and exponent variables; each record states its lower bounds. |
| \(D_{\mathrm{det}}(N)\) | \(\{d\in\mathbb N:2\le d\le\lfloor\sqrt N\rfloor\}\), for \(N\ge2\). |
| \(Z_{\mathrm{det}}(N)\) | Dividing stages \(\{d\in D_{\mathrm{det}}(N):d\mid N\}\). |
| \(E_d(n)\) | Finite least-positive-divisor owner layer on \(U_n=\{2,\ldots,n\}\). |
| \(Y_U,Z_U\) | V4 Unit lower factor and cofactor, reconstructed from the detection support. |
| \(Y_\square,Z_\square\) | Largest divisor at most the integer square root and its cofactor. |
| \(E=2M\) | Even Goldbach target and midpoint; distinct from an affine coefficient. |
| \(R,L,U\) | Physical midpoint offset and endpoints \(L=M-R\), \(U=M+R\), in physical sections. |
| \(s,c\) | Strict OMC prime source \(3\le s<M\) and complement \(c=E-s\). |
| \(K,G,D,W\) | Number of strict sources; number with prime complements; prime-midpoint diagonal indicator; unordered pair count \(W=G+D\). |
| \(H_r,R_t,T_{>t}\) | OMC complement first-owner histogram; survivors after owner cutoff \(t\); composite owner tail above \(t\). |
| \(C_{p^-},N_p,U_{<p},U_{\le p}\) | Physical pre-stage survivor count, first-owner new-hit count, and prior/through-stage blocked-union counts. |
| \(\nu_p,\Delta_{p,\mathrm{num}}\) | Number of local paired forbidden residues and signed integer stage discrepancy \(pN_p-\nu_p C_{p^-}\). |
| \(A_n=P_n^\#\) | Product of the first \(n\) primes; \(p_n\) denotes the \(n\)-th prime. |
| \(F_-,F_+,x,y\) | Consecutive factorial bracket endpoints \(F_-=k!\), \(F_+=(k+1)!\) and forward/reverse gaps of one target. |
| \(v_p(a)\) | Exponent of prime \(p\) in positive integer \(a\). |

## 3. Universal detection, ownership, and procession mathematics

### PR-012-001 — Euclidean modular reconstruction

**Classification:** Universal exact identity.

**Statement:** For integers \(N\ge0\) and \(d\ge1\), \(N=d\lfloor N/d\rfloor+(N\bmod d)\), with \(0\le N\bmod d<d\).

**Hypotheses:** Natural-number Euclidean quotient and remainder.

**Proof / verification:** Apply the quotient–remainder theorem.

**Scope:** Every admissible integer and positive modulus.

**Sources:** S05 §1; S09 primitive_state; S10 §3

### PR-012-002 — Zero-residue divisibility

**Classification:** Universal exact equivalence.

**Statement:** For \(d\ge1\), \(N\bmod d=0\iff d\mid N\).

**Hypotheses:** \(N\in\mathbb N\), \(d\ge1\).

**Proof / verification:** Use the unique Euclidean remainder representation.

**Scope:** Every natural number and positive modulus.

**Sources:** S05 §1; S10 §3

### PR-012-003 — Composite detection by square-root divisors

**Classification:** Universal exact equivalence.

**Statement:** For \(N\ge2\), \(Z_{\mathrm{det}}(N)\ne\varnothing\iff N\) is composite.

**Hypotheses:** Detection support restricted to \(2\le d\le\lfloor\sqrt N\rfloor\).

**Proof / verification:** A composite factorization has a factor at most its square root; a detected stage is a proper nonunit divisor.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C01; S10 §3.1; S09

### PR-012-004 — Least integer owner equals least prime factor

**Classification:** Universal exact identity.

**Statement:** For \(N\ge2\), \(\operatorname{owner}(N)=\min\{d:2\le d\le N,\ d\mid N\}=\operatorname{lpf}(N)\).

**Hypotheses:** \(N\ge2\); prime inputs use \(\operatorname{lpf}(N)=N\).

**Proof / verification:** The least nonunit divisor is prime: each composite candidate divisor contains a smaller nonunit divisor.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C02; S07 exact_claims_to_prove; S08 §21

### PR-012-005 — V4 Unit first-zero selector

**Classification:** Universal exact identity.

**Statement:** Let \(Y_U(N)=\min Z_{\mathrm{det}}(N)\) for populated support and \(Y_U(N)=N\) for empty support. Then \(Y_U(N)=\operatorname{lpf}(N)\) and \(Z_U(N)=N/Y_U(N)=N/\operatorname{lpf}(N)\).

**Hypotheses:** \(N\ge2\).

**Proof / verification:** Apply square-root composite detection and least-divisor characterization to the two exhaustive support cases.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C03; S09; S10 §3.1

### PR-012-006 — Unit prime-coordinate equivalence

**Classification:** Universal exact equivalence.

**Statement:** For \(N\ge2\), \(N\text{ prime}\iff Z_{\mathrm{det}}(N)=\varnothing\iff Y_U(N)=N\iff Z_U(N)=1\).

**Hypotheses:** V4 first-zero selector.

**Proof / verification:** Apply PR-012-003 and PR-012-005; quotient one corresponds to equal positive dividend and divisor.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C04; S10 §3

### PR-012-007 — Inverse Procession coordinate equality

**Classification:** Universal exact identity.

**Statement:** For \(N\ge2\), the V4 inverse point is \((N,N/\operatorname{lpf}(N),\operatorname{lpf}(N))\).

**Hypotheses:** Inverse convention exchanges the Unit Y and Z coordinates.

**Proof / verification:** Transpose the final two coordinates of PR-012-005.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C05; S10 §2

### PR-012-008 — Squares last-zero selector

**Classification:** Universal exact identity.

**Statement:** For \(N\ge2\), \(Y_\square(N)=\max(\{1\}\cup Z_{\mathrm{det}}(N))=\max\{d:d\mid N,1\le d\le\lfloor\sqrt N\rfloor\}\), and \(Z_\square(N)=N/Y_\square(N)\).

**Hypotheses:** Integer square-root cutoff and a divisor 1 fallback.

**Proof / verification:** Both finite sets are identical by zero-residue divisibility.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C06; S09; S10 §3.2

### PR-012-009 — Squares diagonal equivalence

**Classification:** Universal exact equivalence.

**Statement:** For \(N\ge2\), \(Y_\square(N)=Z_\square(N)\iff N=t^2\) for an integer \(t\ge2\).

**Hypotheses:** Positive integer lower/upper factor pair.

**Proof / verification:** Equality of factors gives \(N=Y_\square^2\); at an integer square, its square root is the maximum divisor within the prescribed range.

**Scope:** Every integer \(N\ge2\).

**Sources:** S05 C07; S09; S10 §3.2

### PR-012-010 — Owner-layer membership

**Classification:** Universal exact equivalence.

**Statement:** For \(2\le d,m\le n\), \(m\in E_d(n)\iff\operatorname{owner}(m)=d\iff Y_U(m)=d\).

**Hypotheses:** \(E_d(n)=\{m\in[2,n]:d\mid m,\ orall j,\ 2\le j<d\Rightarrow j\nmid m\}\).

**Proof / verification:** The membership condition is the unique least-divisor criterion, followed by PR-012-005.

**Scope:** Every finite owner universe \(U_n\).

**Sources:** S05 C08; S07; S08 §17

### PR-012-011 — Pairwise disjoint owner layers

**Classification:** Universal exact finite-set theorem.

**Statement:** For \(2\le d,j\le n\) with \(d\ne j\), \(E_d(n)\cap E_j(n)=\varnothing\).

**Hypotheses:** Full first-owner layers on \(U_n\).

**Proof / verification:** A common element would have two different values of its uniquely defined least divisor.

**Scope:** Every finite owner universe \(U_n\).

**Sources:** S05 C09; S08 §17

### PR-012-012 — Nonempty stage labels characterize primes

**Classification:** Universal exact equivalence.

**Statement:** For \(2\le d\le n\), \(E_d(n)\ne\varnothing\iff d\text{ is prime}\).

**Hypotheses:** Full potential stage-label range through \(n\).

**Proof / verification:** When \(d\) is prime, \(d\in E_d(n)\); any composite \(d\) has a smaller divisor shared by every multiple of \(d\).

**Scope:** Every finite owner universe \(U_n\).

**Sources:** S05 C10; S07; S08 §18; S09

### PR-012-013 — Composite square-root ownership

**Classification:** Universal exact bound.

**Statement:** If \(2\le m\le n\) is composite, then \(\operatorname{owner}(m)\le\lfloor\sqrt m\rfloor\le\lfloor\sqrt n\rfloor\).

**Hypotheses:** Positive composite integer inside \(U_n\).

**Proof / verification:** Its least prime divisor belongs to a factor pair having a factor at most the integer square root.

**Scope:** All composite \(m\) in every \(U_n\).

**Sources:** S05 C11; S07; S08 §19

### PR-012-014 — High-prime survivor characterization

**Classification:** Universal exact finite-set identity.

**Statement:** After extraction by owner labels \(2\le d\le\lfloor\sqrt n\rfloor\), the survivor set is \(S_{\mathrm{surv}}(n)=\{p:\lfloor\sqrt n\rfloor<p\le n,\ p\text{ prime}\}\).

**Hypotheses:** Complete lower-stage ownership through \(\lfloor\sqrt n\rfloor\).

**Proof / verification:** PR-012-013 assigns every composite to the extracted region; a prime is first-owned by itself.

**Scope:** Every integer \(n\ge2\).

**Sources:** S05 C12; S07; S08 §19

### PR-012-015 — Factorial product from disjoint owner layers

**Classification:** Universal exact finite product.

**Statement:** Writing \(P_{\mathrm{extract}}(n)=\prod_{2\le d\le\lfloor\sqrt n\rfloor}\prod_{m\in E_d(n)}m\), one has \(P_{\mathrm{extract}}(n)\cdot\prod_{m\in S_{\mathrm{surv}}(n)}m=n!\).

**Hypotheses:** \(n\ge2\) and each owner-layer element counted once.

**Proof / verification:** Disjoint owner layers and the survivor set partition \(\{2,\ldots,n\}\).

**Scope:** Every integer \(n\ge2\).

**Sources:** S05 C13

### PR-012-016 — Primorial reconstructed from owner labels and survivors

**Classification:** Universal exact finite product.

**Statement:** Let \(G_{\mathrm{low}}(n)=\{d:2\le d\le\lfloor\sqrt n\rfloor,\ E_d(n)\ne\varnothing\}\). Then \(\prod_{p\le n,\ p\text{ prime}}p=(\prod_{d\in G_{\mathrm{low}}(n)}d)(\prod_{m\in S_{\mathrm{surv}}(n)}m)\).

**Hypotheses:** \(n\ge2\).

**Proof / verification:** PR-012-012 identifies low prime labels and PR-012-014 identifies the higher prime population.

**Scope:** Every finite prime cutoff \(n\ge2\).

**Sources:** S05 C13; S08 §19

### PR-012-017 — Vertical exponent stack/layer duality

**Classification:** Universal exact equivalence.

**Statement:** For \(N>0\), \(b\ge2\), \(e\ge1\), define \(V_N(b)=\{j\ge1:b^j\mid N\}\) and \(L_e(N)=\{b\ge2:b^e\mid N\}\). Then \(e\in V_N(b)\iff b\in L_e(N)\).

**Hypotheses:** Positive integer and integer base/exponent.

**Proof / verification:** Both predicates express the same divisibility relation \(b^e\mid N\).

**Scope:** Every eligible triple \((N,b,e)\).

**Sources:** S05 C14; S07; S08 §22

### PR-012-018 — Downward exponent divisibility

**Classification:** Universal exact implication.

**Statement:** For \(N>0\), \(b\ge2\), and \(1\le j\le e\), \(b^e\mid N\Rightarrow b^j\mid N\).

**Hypotheses:** Integer powers and transitive divisibility.

**Proof / verification:** Factor \(b^e=b^jb^{e-j}\).

**Scope:** Every eligible base and exponent range.

**Sources:** S05 C14; S07; S12 §6

### PR-012-019 — Finite Unit/Inverse/Squares regression rows

**Classification:** Exact finite arithmetic examples.

**Statement:** For \(N=12\): Unit \((12,2,6)\), Inverse \((12,6,2)\), Squares \((12,3,4)\). For \(N=36\): Unit \((36,2,18)\), Inverse \((36,18,2)\), Squares \((36,6,6)\). For \(N=49\): each lower factor is 7.

**Hypotheses:** The selectors in PR-012-005, PR-012-007, and PR-012-008.

**Proof / verification:** Direct divisor enumeration through the integer square root.

**Scope:** Exactly the displayed inputs.

**Sources:** S05 §4; S10 §3.3

### PR-012-020 — Finite owner-stage register through 50

**Classification:** Exact finite arithmetic enumeration.

**Statement:** For \(U_{50}\), the populated first-owner stages at the detection cutoff 7 have labels \(2,3,5,7\), and the high survivor set is \(\{11,13,17,19,23,29,31,37,41,43,47\}\).

**Hypotheses:** \(n=50\), \(\lfloor\sqrt{50}\rfloor=7\).

**Proof / verification:** Direct prime/divisor enumeration with the disjoint first-owner definition.

**Scope:** Finite interval \(2\le m\le50\).

**Sources:** S05 §4


## 4. Factorial anchors, primorial brackets, and valuation identities

### PR-012-021 — Factorial anchor divisibility

**Classification:** Universal exact divisibility.

**Statement:** For integers \(n\ge1\) and \(1\le d\le n\), \(d\mid n!\) and \(n!\bmod d=0\).

**Hypotheses:** Positive factorial and divisor stage through n.

**Proof / verification:** The factorial product contains d as one of its factors.

**Scope:** Every n and stage in the stated range.

**Sources:** S07 core_definitions; S08 §20; S12 §1

### PR-012-022 — Generalized factorial reset class

**Classification:** Universal exact implication.

**Statement:** For \(A=c\,n!\), \(c\ge1\), every integer modulus \(1\le d\le n\) satisfies \(d\mid A\).

**Hypotheses:** Positive integral c, n and d.

**Proof / verification:** Apply PR-012-021 and transitivity of divisibility.

**Scope:** Every member of \(\mathcal A_n=\{A>0:n!\mid A\}\).

**Sources:** S12 §1, §5

### PR-012-023 — Generalized reset residue translation

**Classification:** Universal exact congruence.

**Statement:** If \(n!\mid A\) and \(1\le d\le n\), then \(A-k\equiv-k\pmod d\), and \(d\mid(A-k)\iff d\mid k\).

**Hypotheses:** Integers A, k; positive d and n, with factorial reset.

**Proof / verification:** Reduce A modulo d using PR-012-022; apply congruence invariance under subtraction.

**Scope:** All signed integer displacements k.

**Sources:** S12 §5, §13

### PR-012-024 — Consecutive factorial bracket decomposition

**Classification:** Universal exact identity.

**Statement:** If \(k!<P<(k+1)!\) with integer \(k\ge1\), set \(x=P-k!\) and \(y=(k+1)!-P\). Then \(P=k!+x=(k+1)!-y\) and \(x+y=k\,k!\).

**Hypotheses:** Strict consecutive-factorial bracket and integral P.

**Proof / verification:** Subtract factorial bounds and use \((k+1)!-k!=k\,k!\).

**Scope:** Every positive integer with a strict bracket.

**Sources:** S11 §2; S12 §3

### PR-012-025 — Bracket displacement versus Euclidean remainder

**Classification:** Universal exact decomposition.

**Statement:** For \(F_-=k!\), \(k!<P<(k+1)!\), write \(P=tF_-+r\), \(0\le r<F_-\), \(1\le t\le k\). Then \(x=P-F_-=(t-1)F_-+r\).

**Hypotheses:** Consecutive factorial bounds and Euclidean division.

**Proof / verification:** Substitute the quotient/remainder expression in the lower-gap definition.

**Scope:** All strict factorial brackets.

**Sources:** S11 §2

### PR-012-026 — Two-sided complement reconstruction

**Classification:** Universal exact identity.

**Statement:** For \(P=F_-+x=F_+-y\) and any integer source s, \(P-s=F_-+(x-s)=F_+-(y+s)\).

**Hypotheses:** Two-sided factorial bracket and signed integer arithmetic.

**Proof / verification:** Subtract s from both exact target representations.

**Scope:** All integer sources and bracketed targets.

**Sources:** S11 §2–3

### PR-012-027 — Forward/reverse bracket modular agreement

**Classification:** Universal exact congruence.

**Statement:** For every positive modulus d, \(P-s\equiv F_-+x-s\equiv F_+-y-s\pmod d\). When \(d\mid F_-\), the common residue is \(x-s\pmod d\); when \(d\mid F_+\), it is \(-(y+s)\pmod d\).

**Hypotheses:** Complement decomposition from PR-012-025.

**Proof / verification:** Reduce the two equal integers modulo d, then reduce factorial multiples to zero.

**Scope:** Every bracketed target, source s and positive modulus d.

**Sources:** S11 §3; S12 §3

### PR-012-028 — Forward quotient/residual factorial reconstruction

**Classification:** Universal exact quotient identity.

**Statement:** If \(P=n!+\Delta\), \(\Delta\ge0\), and \(1\le d\le n\), then \(C(P,d)=(n!/d+\lfloor\Delta/d\rfloor,\Delta\bmod d)\).

**Hypotheses:** d divides n! and C denotes the full Euclidean signature.

**Proof / verification:** Add the divisible term n! to the quotient–remainder expansion of Delta.

**Scope:** Every nonnegative lower-factorial displacement.

**Sources:** S12 §4.1

### PR-012-029 — Reverse quotient/residual factorial reconstruction

**Classification:** Universal exact piecewise identity.

**Statement:** If \(P=(n+1)!-R\ge0\), \(R\ge0\), \(1\le d\le n+1\), \(q_U=(n+1)!/d\), and \(R=q_Rd+r_R\), then \(C(P,d)=(q_U-q_R,0)\) for \(r_R=0\), and \(C(P,d)=(q_U-q_R-1,d-r_R)\) for \(0<r_R<d\).

**Hypotheses:** P nonnegative and upper factorial divisible by d.

**Proof / verification:** Subtract the quotient/remainder expansion and normalize the resulting remainder.

**Scope:** Every nonnegative upper-factorial displacement.

**Sources:** S12 §4.2

### PR-012-030 — Forward/reverse signature equality

**Classification:** Universal exact identity.

**Statement:** For a common bracket \(P=n!+\Delta=(n+1)!-R\), the forward and reverse quotient/remainder reconstructions both equal \(C(P,d)\) for \(1\le d\le n\).

**Hypotheses:** Integral bracket displacements and Euclidean normalizations in PR-012-028–029.

**Proof / verification:** Each reconstruction satisfies the unique Euclidean quotient/remainder specification of P.

**Scope:** Every legal bracket and common divisor stage.

**Sources:** S12 §4

### PR-012-031 — Factorial bracket residues at common reset stages

**Classification:** Universal exact congruence.

**Statement:** For \(P=n!+\Delta=(n+1)!-R\) and \(1\le d\le n\), \(P\equiv\Delta\equiv-R\pmod d\).

**Hypotheses:** Both factorial bracket endpoints are divisible by d.

**Proof / verification:** Reduce both exact expressions for P modulo d.

**Scope:** Every common factorial-reset modulus.

**Sources:** S12 §3

### PR-012-032 — Indexed primorial bracket at 100 primes

**Classification:** Exact finite integer inequality.

**Statement:** With \(A_{100}=\prod_{i=1}^{100}p_i\), whose last factor is \(p_{100}=541\), \(129!<A_{100}<130!\).

**Hypotheses:** First 100 primes in ascending order.

**Proof / verification:** Source-reported exact integer comparison of the two factorial bounds and the primorial.

**Scope:** The indexed primorial at n=100.

**Sources:** S11 §1

### PR-012-033 — Indexed primorial bracket at 1000 primes

**Classification:** Exact finite integer inequality.

**Statement:** With \(A_{1000}=\prod_{i=1}^{1000}p_i\), whose last factor is \(p_{1000}=7919\), \(1270!<A_{1000}<1271!\).

**Hypotheses:** First 1000 primes in ascending order.

**Proof / verification:** Source-reported exact integer comparison of the two factorial bounds and the primorial.

**Scope:** The indexed primorial at n=1000.

**Sources:** S11 §1

### PR-012-034 — Primorial base phase under multiplication and shift

**Classification:** Universal exact congruence.

**Statement:** If \(A=\prod_{i=1}^n p_i\), \(E=mA+\Delta\), and prime \(q\mid A\), then \(E-s\equiv\Delta-s\pmod q\), hence \(q\mid(E-s)\iff s\equiv\Delta\pmod q\).

**Hypotheses:** Integral m, Delta, s; a prime factor q of A.

**Proof / verification:** Reduce \(mA+\Delta-s\) modulo q.

**Scope:** Every primorial multiple and integer shift.

**Sources:** S11 §4; S03 §6

### PR-012-035 — Target-dividing prime shielding on distinct prime sources

**Classification:** Universal exact conditional equivalence.

**Statement:** For primes q and s with \(q\mid E\), \(q\mid(E-s)\iff s=q\).

**Hypotheses:** Integer target E and prime source s.

**Proof / verification:** Subtract E modulo q: \(q\mid(E-s)\iff q\mid s\); primality of s gives equality.

**Scope:** All prime sources and target-dividing prime moduli.

**Sources:** S02 §2; S11 §3

### PR-012-036 — Prime support of factorial bracket and primorial

**Classification:** Universal exact divisor classification.

**Statement:** For a strict indexed primorial bracket \(k!<A_n<(k+1)!\), primes \(q\le k\) divide both factorial bounds; primes \(k+1<q\le p_n\) divide A_n and exceed the prime factors of both bracket endpoints.

**Hypotheses:** A_n is the product of the first n primes.

**Proof / verification:** All prime factors of (k+1)! are at most k+1; the primorial contains every prime through p_n.

**Scope:** Every indexed primorial with the displayed prime ranges.

**Sources:** S11 §3

### PR-012-037 — Primorial prime-power depth

**Classification:** Universal exact valuation.

**Statement:** For prime \(q\mid A_n\) and positive integer m, \(v_q(mA_n)=1+v_q(m)\).

**Hypotheses:** Indexed primorial A_n is square-free.

**Proof / verification:** Use valuation additivity and \(v_q(A_n)=1\).

**Scope:** Every indexed primorial and positive multiplier.

**Sources:** S11 §5

### PR-012-038 — Complement valuation at unshifted primorial multiples

**Classification:** Universal exact valuation cases.

**Statement:** For \(E=mA_n\), prime \(q\mid A_n\), and prime source s: if \(s\ne q\), \(v_q(E-s)=0\); if \(s=q\) and \(v_q(E)\ge2\), then \(v_q(E-q)=1\), provided \(E>s\).

**Hypotheses:** Unshifted target and positive reflected complement.

**Proof / verification:** In the distinct case \(E-s\equiv-s\not\equiv0\pmod q\); in the equal case write \(E=q^a u\) with a≥2 and q∤u, then \(E-q=q(q^{a-1}u-1)\).

**Scope:** All stated primorial-complement cases.

**Sources:** S11 §5

### PR-012-039 — Legendre factorial valuation

**Classification:** Universal exact valuation identity.

**Statement:** For prime p and \(n\ge1\), \(v_p(n!)=\sum_{j\ge1}\lfloor n/p^j\rfloor\), with finitely many populated summands.

**Hypotheses:** p prime.

**Proof / verification:** Count factors divisible by each successive power \(p^j\) in the product defining n!.

**Scope:** Every prime p and positive integer n.

**Sources:** S11 §5; S12 §7

### PR-012-040 — Valuation of a generalized reset multiplier

**Classification:** Universal exact valuation.

**Statement:** For positive integers c and n, prime p, and \(A=c\,n!\), \(v_p(A)=v_p(c)+v_p(n!)\).

**Hypotheses:** Positive integer arguments.

**Proof / verification:** Apply valuation additivity to a product.

**Scope:** Every generalized factorial reset anchor.

**Sources:** S12 §7

### PR-012-041 — Square multiplier preserves valuation parity

**Classification:** Universal exact congruence.

**Statement:** For positive c and n and prime p, \(v_p(c^2n!)=v_p(n!)+2v_p(c)\), hence \(v_p(c^2n!)\equiv v_p(n!)\pmod2\).

**Hypotheses:** c,n positive and p prime.

**Proof / verification:** Valuation of c² is twice valuation of c; reduce modulo 2.

**Scope:** Every factorial with square multiplier.

**Sources:** S12 §9

### PR-012-042 — Prime-power stripping produces a coprime cofactor

**Classification:** Universal exact arithmetic.

**Statement:** For \(N\ge1\) and prime p, \(\operatorname{strip}_p(N)=N/p^{v_p(N)}\) is an integer with \(\gcd(\operatorname{strip}_p(N),p)=1\).

**Hypotheses:** Positive integer N and prime p.

**Proof / verification:** The maximal p-power dividing N is removed, leaving a factor with p-adic valuation zero.

**Scope:** Every positive integer and prime.

**Sources:** S12 §8

### PR-012-043 — Factorial valuation example at 20

**Classification:** Exact finite arithmetic.

**Statement:** \(v_2(20!)=10+5+2+1=18\); \(v_2(2\cdot20!)=19\); \(v_2(4\cdot20!)=20\).

**Hypotheses:** Exact factorial and power of two.

**Proof / verification:** Use PR-012-039 and valuation additivity.

**Scope:** The stated factorial and multiples.

**Sources:** S12 §7

### PR-012-044 — Literal modulus-one remainder

**Classification:** Universal exact identity.

**Statement:** For every integer N, \(N\bmod1=0\).

**Hypotheses:** Modulus 1 in ordinary integer arithmetic.

**Proof / verification:** Every integer is a multiple of 1.

**Scope:** All integers.

**Sources:** S12 §10


## 5. Physical paired obstructions, CRT, Bonferroni, and OMC ownership

### PR-012-045 — Symmetric Goldbach midpoint identity

**Classification:** Universal exact identity.

**Statement:** For even \(E=2M\) and offset R, the endpoints \(L=M-R\), \(U=M+R\) satisfy \(L+U=E\).

**Hypotheses:** Integers M and R with endpoint range supplied by the selected candidate carrier.

**Proof / verification:** Add the two expressions and cancel R.

**Scope:** Every symmetric pair in its stated range.

**Sources:** S04 Definitions; S08 §4

### PR-012-046 — Strict physical-to-source coordinate bijection

**Classification:** Universal exact finite-set bijection.

**Statement:** For even \(E=2M\), positive physical offsets \(1\le R\le M-3\) with \(M-R\) odd correspond bijectively to odd lower integers \(3\le s<M\) by \(s=M-R\), \(R=M-s\). Restricting to prime s identifies the strict OMC source subpopulation.

**Hypotheses:** M≥3 and parity-valid strict odd-odd endpoints.

**Proof / verification:** Both maps are inverse substitutions and preserve endpoint parity and bounds.

**Scope:** Each even target and the specified strict candidate carrier.

**Sources:** S04 Definitions; S08 §4, §9

### PR-012-047 — Paired raw obstruction congruences

**Classification:** Universal exact equivalences.

**Statement:** For integer midpoint M, offset R and positive modulus p, \(p\mid(M-R)\iff R\equiv M\pmod p\), and \(p\mid(M+R)\iff R\equiv-M\pmod p\).

**Hypotheses:** Integer operands and positive modulus.

**Proof / verification:** Rearrange divisibility of the two differences.

**Scope:** Every physical midpoint and stage modulus.

**Sources:** S08 §7; S03 §5

### PR-012-048 — Local paired-ray collision criterion

**Classification:** Universal exact congruence.

**Statement:** For odd prime p, the two forbidden residues \(\{M,-M\}\bmod p\) coincide exactly when \(p\mid2M\), equivalently \(p\mid M\). Their cardinality is \(\nu_p=1\) in that case and \(\nu_p=2\) otherwise.

**Hypotheses:** Odd prime p; integer midpoint M.

**Proof / verification:** Equality of residues means p divides their difference 2M; 2 is a unit modulo odd p.

**Scope:** Every odd prime stage.

**Sources:** S08 §5, §7; S03 §5

### PR-012-049 — Generalized Chinese remainder compatibility

**Classification:** Universal exact solvability equivalence.

**Statement:** The simultaneous system \(x\equiv a\pmod m\), \(x\equiv b\pmod n\) has an integer solution exactly when \(a\equiv b\pmod{\gcd(m,n)}\).

**Hypotheses:** Positive integer moduli m,n and integer residues a,b.

**Proof / verification:** The difference of two congruences lies in the common divisor ideal; Bézout coefficients construct a joint solution.

**Scope:** All positive moduli and integer residues.

**Sources:** S08 §7

### PR-012-050 — First-owner stage union conservation

**Classification:** Universal exact finite-set identity.

**Statement:** If \(U_{<p}\) is the blocked union before physical stage p and \(N_p\) counts its genuinely new proper hits, then \(U_{\le p}=U_{<p}+N_p\) and \(C_{p^+}=C_{p^-}-N_p\), interpreting U and C as cardinalities.

**Hypotheses:** Finite common parity-valid physical carrier, proper paired hits, stage ordering.

**Proof / verification:** New first hits and earlier blocked elements are disjoint and together form the through-stage blocked union.

**Scope:** Every active stage on the declared carrier.

**Sources:** S08 §5; S03 §3

### PR-012-051 — Pointwise Bonferroni truncation identity

**Classification:** Universal exact binomial identity.

**Statement:** For integers \(m\ge1\), \(k\ge1\), let \(t_k(m)=\sum_{j=1}^k(-1)^{j+1}\binom mj\), interpreting binomial coefficients as zero above m. Then \(t_k(m)=1+(-1)^{k+1}\binom{m-1}k\).

**Hypotheses:** Nonnegative binomial convention.

**Proof / verification:** Use Pascal’s identity to telescope the alternating binomial prefix.

**Scope:** All m≥1, k≥1.

**Sources:** S08 §6

### PR-012-052 — Fourth/fifth Bonferroni pointwise bounds

**Classification:** Universal exact inequalities.

**Statement:** For every integer multiplicity \(m\ge1\), \(t_4(m)\le1\le t_5(m)\).

**Hypotheses:** Pointwise multiplicity and PR-012-051.

**Proof / verification:** The correction terms are \(-\binom{m-1}4\) and \(+\binom{m-1}5\), respectively.

**Scope:** Every positive incidence multiplicity.

**Sources:** S08 §6

### PR-012-053 — Fourth/fifth physical union bounds

**Classification:** Universal exact finite-set inequalities.

**Statement:** For the physical finite obstruction family on one candidate carrier, \(T_{4,<p}\le U_{<p}\) and \(U_{\le p}\le T_{5,\le p}\).

**Hypotheses:** T4/T5 are same-carrier fourth/fifth inclusion–exclusion truncations of the stated prior/through-stage obstruction families.

**Proof / verification:** Sum PR-012-052 pointwise over candidate multiplicities; each zero-hit candidate contributes zero throughout.

**Scope:** Every finite physical stage prefix.

**Sources:** S08 §6

### PR-012-054 — First-owner loss bounded by Bonferroni gap

**Classification:** Universal exact inequality.

**Statement:** For each active stage p, \(N_p+T_{4,<p}\le T_{5,\le p}\), hence \(N_p\le T_{5,\le p}-T_{4,<p}\).

**Hypotheses:** Physical stage-conservation identity and the paired Bonferroni bounds.

**Proof / verification:** Insert \(U_{\le p}=U_{<p}+N_p\) between fourth and fifth truncation inequalities.

**Scope:** Every finite active physical stage.

**Sources:** S08 §6

### PR-012-055 — Signed stage numerator and Bonferroni envelope

**Classification:** Universal exact conditional inequality.

**Statement:** With \(\Delta_{p,\mathrm{num}}=pN_p-\nu_p C_{p^-}\), one has \(\Delta_{p,\mathrm{num}}\le p(T_{5,\le p}-T_{4,<p})-\nu_p C_{p^-}\).

**Hypotheses:** Odd prime p, nonnegative pre-stage survivors, and PR-012-054.

**Proof / verification:** Multiply the stage-loss inequality by p and subtract the same signed term.

**Scope:** Every stage on the finite physical carrier.

**Sources:** S08 §6

### PR-012-056 — First-owner decomposition of strict OMC prime sources

**Classification:** Universal exact finite partition.

**Statement:** For even \(E=2M\ge10\), define \(P_E=\{s\text{ prime}:3\le s<M\}\), \(K=|P_E|\), \(G=\#\{s\in P_E:E-s\text{ prime}\}\), and \(H_r=\#\{s\in P_E:E-s\text{ composite},\operatorname{lpf}(E-s)=r\}\). Then \(K=G+\sum_rH_r\).

**Hypotheses:** Complete least-prime-owner classification of all strict complements.

**Proof / verification:** Prime complements and disjoint least-prime-factor composite owner classes partition the strict source set.

**Scope:** All even E≥10.

**Sources:** S01 Exact scope; S02 §2; S03 §2; S08 §3

### PR-012-057 — OMC owner-cutoff remainder identity

**Classification:** Universal exact finite identity.

**Statement:** For \(t\ge2\), \(R_t=K-\sum_{r\le t}H_r=G+\sum_{r>t}H_r\).

**Hypotheses:** Definitions of K, G, H_r on the same strict source carrier.

**Proof / verification:** Split the complete owner sum at t in PR-012-056.

**Scope:** All even E≥10 and integer cutoffs t.

**Sources:** S01; S02 §2; S03 §2; S08 §3

### PR-012-058 — Unordered Goldbach pair count with diagonal

**Classification:** Universal exact finite identity.

**Statement:** For even \(E=2M\ge10\), let \(D(E)=1\) when M is prime and 0 otherwise. Then the number of unordered odd-prime decompositions of E equals \(W(E)=G(E)+D(E)\).

**Hypotheses:** Strict lower source s<M; prime diagonal counted as one pair.

**Proof / verification:** Every unordered unequal-prime pair has exactly one strict lower prime source; the equal pair occurs at s=M.

**Scope:** All even E≥10.

**Sources:** S02 §2; S03 §2; S08 §3

### PR-012-059 — Complete owner cutoff from complement square root

**Classification:** Universal exact conditional finite identity.

**Statement:** If every strict complement c satisfies \(c\le E-3\) and owner stages include every prime \(r\le\lfloor\sqrt{E-3}\rfloor\), then \(R_t(E)=G(E)\) for any cutoff t containing those stages.

**Hypotheses:** Complete strict source set and the stated cutoff.

**Proof / verification:** Each composite complement has a least prime factor no greater than its square root.

**Scope:** Every target meeting the cutoff condition.

**Sources:** S01 §2; S02 §1; S04 Definitions

### PR-012-060 — First-owner restriction of physical pairs to prime lower sources

**Classification:** Universal exact conditional matching.

**Statement:** For the strict physical subpopulation having prime lower endpoint \(s=M-R\), a composite upper complement \(c=M+R=E-s\) has paired first-owner label \(\operatorname{lpf}(c)\); its source-restricted new-hit count at owner r equals \(H_r(E)\).

**Hypotheses:** Matching physical/source carriers, proper endpoint convention, complete active odd owner stages.

**Proof / verification:** The lower prime endpoint contributes a proper-divisor-free side; the upper composite side is first obstructed at its unique least prime factor.

**Scope:** Each even E and complete matched strict source restriction.

**Sources:** S03 §3–4; S04 Definitions; S08 §9

### PR-012-061 — Prime-source endpoint exception at E=220

**Classification:** Exact finite divisibility case.

**Statement:** At \(E=220\), source \(s=11\) has complement \(c=209=11\cdot19\). Its complement first owner is 11, while the lower endpoint 11 is itself prime.

**Hypotheses:** Explicit source and even target.

**Proof / verification:** Factor 209 and apply least-prime-factor ownership; compare stage index with the lower endpoint value.

**Scope:** The stated E,s pair.

**Sources:** S04 Definitions

### PR-012-062 — Full physical terminal count and strict OMC count

**Classification:** Universal exact conditional counting identity.

**Statement:** For complete proper-ownership sieving of the full odd-odd physical carrier (including the prime diagonal), \(\mathrm{physicalFinal}(E)=G(E)+D(E)\); on the strict off-diagonal prime-source carrier, \(\mathrm{physicalStrictFinal}(E)=G(E)\).

**Hypotheses:** Same E, parity carrier, certified primality of both final endpoints, explicit diagonal convention.

**Proof / verification:** Use PR-012-046 to biject strict prime-source survivors with strict physical prime-prime rows; add the single prime diagonal if present.

**Scope:** Every even E≥10 with complete stage inventory.

**Sources:** S04 Outputs; S08 §9, §15


## 6. Bounded computations and source-reported acceptance evidence

### PR-012-063 — Frozen first-holdout square-root cutoff

**Classification:** Exact conditional interval bound.

**Statement:** For even targets \(410000\le E\le510000\), every strict complement satisfies \(c\le509997\) and \(\lfloor\sqrt c\rfloor\le714\). A complete prime-owner inventory through 719 therefore gives \(R_{719}(E)=G(E)\).

**Hypotheses:** Complete owner inventory and strict OMC source carrier.

**Proof / verification:** Since \(714^2\le510000<715^2\), every composite complement has an owner at most 714.

**Scope:** All even targets in the planned 410000–510000 interval when evaluated with complete ownership.

**Sources:** S01 §2

### PR-012-064 — First frozen OMC holdout observed mean

**Classification:** Source-reported finite calculation.

**Statement:** The 410000–510000 holdout checkpoint reports 454 retained candidates and candidate-minus-control mean total-survivor fraction \(-0.0019039088\).

**Hypotheses:** Source-reported first holdout using its specified comparison population.

**Proof / verification:** Use the summary population and calculated aggregate stated in the integrated September 22 review.

**Scope:** The source-reported first holdout sample.

**Sources:** S03 §2; S02 §4

### PR-012-065 — Masked second holdout retained sample count

**Classification:** Source-reported finite exact census.

**Statement:** In the 540000–640000 masked selection, 450 phase-selected targets entered control selection; 29 were excluded by the four-control eligibility rule; 421 were retained, with \(450=29+421\).

**Hypotheses:** Pre-outcome control eligibility and specified phase mask.

**Proof / verification:** Exact subtraction of reported selected and excluded counts.

**Scope:** The second masked holdout design population.

**Sources:** S02 §4

### PR-012-066 — Second holdout distinct-target and pair counts

**Classification:** Independently recalculated finite census.

**Statement:** The second holdout has 421 candidate units, 1684 candidate–control assignments, 1295 distinct controls, and 1716 distinct evaluated even targets. The assignment count equals \(421\cdot4=1684\); the distinct-target count equals \(421+1295=1716\).

**Hypotheses:** Each retained candidate has four assigned controls; candidate and control target sets are disjoint.

**Proof / verification:** Source reports frozen-table verification and recomputed row populations; arithmetic checks give the displayed products and sums.

**Scope:** The enumerated masked holdout inputs.

**Sources:** S02 §1, §3

### PR-012-067 — Second holdout exactly evaluated interval

**Classification:** Independently recalculated finite result.

**Statement:** The 1716 evaluated even targets range from \(E=540128\) through \(E=639998\). Their minimum strict prime-complement count is \(G=2346\), and the largest recorded least-prime owner is 797.

**Hypotheses:** Independent SPF reconstruction across the exact evaluated target set.

**Proof / verification:** The source audit reports recomputation for every target and agreement with the stored target-level values.

**Scope:** Exactly the 1716 evaluated even targets.

**Sources:** S02 §1

### PR-012-068 — Second holdout complete square-root owner inventory

**Classification:** Exact finite cutoff and census identity.

**Statement:** For \(E\le639998\), \(\lfloor\sqrt E\rfloor\le799\); the audited cutoff 809 covers every potential least-prime owner. For every one of the 1716 evaluated targets, \(R_{809}(E)=G(E)\) and \(K(E)=G(E)+\sum_rH_r(E)\).

**Hypotheses:** Complete strict source inventory at each evaluated E and the 809 stage cutoff.

**Proof / verification:** The integer square-root threshold gives a complete factor bound; the audit independently verified both finite equalities.

**Scope:** The same 1716 audited targets.

**Sources:** S02 §1–2

### PR-012-069 — Independent second-holdout arithmetic agreement

**Classification:** Source-reported independent finite cross-check.

**Statement:** The audit reports zero mismatches in K, G, D, W, owner histograms, R43, the composite tail above 43, final remainder, and normalized total survivor fractions across all 1716 distinct target records.

**Hypotheses:** Fresh independent linear SPF sieve applied to the frozen evaluation target list.

**Proof / verification:** Compare reconstructed exact records and candidate/control deltas with the uploaded results.

**Scope:** The enumerated 1716 targets and 1684 comparison rows.

**Sources:** S02 §1

### PR-012-070 — Second holdout candidate-level comparison

**Classification:** Independently recalculated finite statistic.

**Statement:** Among 421 candidate units, 251 have lower total-survivor fraction than their four-control mean and 170 have higher fraction. The mean candidate-minus-control difference is \(-0.00015501785555\), or \(-0.0155018\) percentage points.

**Hypotheses:** The predeclared total-survivor-fraction outcome and four-control averaging rule.

**Proof / verification:** Aggregate the independently recomputed candidate outcomes by candidate unit.

**Scope:** The 421 retained masked holdout candidates.

**Sources:** S02 §3; S03 §2

### PR-012-071 — Second holdout spread and median

**Classification:** Independently recalculated finite statistics.

**Statement:** Across the 421 candidate differences, the median is \(-0.00068717619\) and the source-reported standard deviation is \(0.00273515549\).

**Hypotheses:** Candidate-level total-survivor fraction differences.

**Proof / verification:** Compute the order statistic and standard deviation on the retained candidate population.

**Scope:** The 421 frozen retained candidate units.

**Sources:** S02 §3

### PR-012-072 — Strict remainder comparison at full cutoff

**Classification:** Independently recalculated finite count.

**Statement:** At stage 809, 252 of the 421 candidate strict remaining fractions are lower than their four-control strict mean. The diagonal-inclusive total-survivor comparison has 251 such candidates.

**Hypotheses:** Strict and diagonal-inclusive fractions use their separately defined denominators.

**Proof / verification:** Recompute the two outcomes from the exact full-cutoff owner counts and diagonal indicators.

**Scope:** The retained second holdout population.

**Sources:** S02 §3

### PR-012-073 — Source CRT score correlation in masked sample

**Classification:** Independently recalculated finite statistic.

**Statement:** The Pearson correlation between the original CRT source score and realized masked candidate advantage in the 421-unit sample is approximately \(-0.00324947\).

**Hypotheses:** Original source-derived score and recorded outcome differences.

**Proof / verification:** Compute the Pearson coefficient over the same retained candidate units.

**Scope:** The 421 candidate-level paired observations.

**Sources:** S02 §3–4

### PR-012-074 — Second holdout robustness subset computations

**Classification:** Independently recalculated finite statistics.

**Statement:** Excluding the 20 most negative candidate differences yields a remaining mean of \(+0.00005249\). Ten-percent symmetric trimming yields a mean of \(-0.00044108\).

**Hypotheses:** Fixed retained outcome array and the named exclusion/trimming procedures.

**Proof / verification:** Recalculate the mean on each specifically selected finite subpopulation.

**Scope:** The source-reported robustness transformations of the 421-unit sample.

**Sources:** S02 §4

### PR-012-075 — Second holdout interval-bin means

**Classification:** Independently recalculated finite statistics.

**Statement:** For four equal-width bins of the 540000–640000 design interval, the source reports mean candidate differences \(-0.00020946,-0.00025626,-0.00034702,+0.00017546\) in increasing bin order.

**Hypotheses:** Four equal-width E bins and their occupied retained candidate subsets.

**Proof / verification:** Aggregate the candidate-level differences within each bin.

**Scope:** The 421-unit masked sample partitioned by target interval.

**Sources:** S02 §4

### PR-012-076 — Second holdout residue-class comparison populations

**Classification:** Independently recalculated finite counts.

**Statement:** Among nine occupied \(E\bmod210\) classes, three have negative and six have positive mean candidate differences. The four-control assignments reuse 1295 distinct controls, with one control appearing up to three times.

**Hypotheses:** Same-wheel control matching and retained masked candidate sample.

**Proof / verification:** Group candidate outcomes by E residue class and count control-target reuse.

**Scope:** The nine occupied classes and 1684 assignments.

**Sources:** S02 §3–4

### PR-012-077 — V4.1.3 census target count and completion

**Classification:** Source-reported finite exhaustive census.

**Statement:** The V4.1.3 Step 13 checkpoint reports 4996 even targets \(10\le E\le10000\), organized into 50 batches; 50 of 50 batches completed with final status PASS. The count satisfies \((10000-10)/2+1=4996\).

**Hypotheses:** Even targets in the inclusive specified range and source-reported completed execution.

**Proof / verification:** Arithmetic enumeration of the even targets; reported overseer manifest supplies completion.

**Scope:** Exactly the 4996 even targets.

**Sources:** S08 §§13, 15, 36; S07 primary_regression_dataset

### PR-012-078 — Finite OMC/physical survivor equality in 10K census

**Classification:** Source-reported exhaustive finite outcome.

**Statement:** For every even \(10\le E\le10000\), the source-reported complete OMC and physical strict survivor counts agree and are positive: \(G_{\mathrm{OMC}}(E)=G_{\mathrm{physical}}(E)>0\).

**Hypotheses:** V4.1.3 both-lane complete reference census, status PASS.

**Proof / verification:** The integrated census reports exact per-target bridge equality and positive prime-prime strict counts.

**Scope:** The 4996 targets of the completed census.

**Sources:** S08 §15

### PR-012-079 — Largest strict survivor count in 10K census

**Classification:** Source-reported finite extremum.

**Statement:** In the complete even 10–10000 census, the largest strict off-diagonal prime-pair count recorded is \(G(9240)=329\).

**Hypotheses:** The same finite V4.1.3 target carrier.

**Proof / verification:** Maximum of the recorded strict G target counts in the source census.

**Scope:** Exactly the 4996 tested targets.

**Sources:** S08 §15

### PR-012-080 — Physical maximum-owner-depth histogram

**Classification:** Source-reported finite census.

**Statement:** In the completed 4996-target physical census, counts by maximum owner depth \(0,1,2,3,4,5,6,7\) are respectively \(1,14,31,101,300,917,2994,638\). These populations sum to 4996.

**Hypotheses:** Source-defined physical owner depth on each target.

**Proof / verification:** Aggregate the recorded maximum-depth field over the completed targets and sum the eight counts.

**Scope:** The 4996-target census.

**Sources:** S08 §16

### PR-012-081 — First observed owner-depth witnesses

**Classification:** Source-reported finite exact examples.

**Statement:** The first recorded even targets for maximum owner depths \(0,1,2,3,4,5,6,7\) are respectively \(10,12,34,88,214,426,1016,4406\).

**Hypotheses:** The increasing even-target scan through 10000.

**Proof / verification:** Read the first target position in each recorded depth class.

**Scope:** The stated first observations within the scan.

**Sources:** S08 §16

### PR-012-082 — V4 affine state-count stride computation

**Classification:** Source-reported finite arithmetic.

**Statement:** For the 21 targets \(E_k=100000+2310k\), \(0\le k\le20\), the source reports agreement of scalar and segmented V4 engines and 20 successive affine state-count increments equal to 154 under base 30, exponents 1–3, and offsets 11,17,23,29.

**Hypotheses:** The stated fixed wheel stride and source-specified affine coordinate selections.

**Proof / verification:** Finite differential check plus the checkpoint’s direct wheel-state enumeration.

**Scope:** Exactly the 21 named target positions and 20 successive increments.

**Sources:** S03 §2

### PR-012-083 — Recorded Lean checkpoint population

**Classification:** Source-reported bounded build evidence.

**Statement:** The September 22 integrated status cites a FiberSpace v5 build completing 9212 jobs and an earlier checkpoint completing 8979 jobs. These are separately dated project snapshots.

**Hypotheses:** The corresponding locally reported build checkpoints.

**Proof / verification:** Preserve the source-reported job totals and snapshot identifiers.

**Scope:** Those named Lean project snapshots.

**Sources:** S03 §1–2

---

## 7. Provenance and record scope

**Record IDs:** PR-012-001 through PR-012-083.

**Arithmetic proofs:** Euclidean divisibility, all-integer first ownership, Unit/Inverse/Square coordinate identities, factorial and primorial reset laws, valuation/stripping, modular cosets and CRT, Bonferroni accounting, strict OMC disjoint ownership, and physical/source population bridges.

**Finite result evidence:** The stated 410000–510000 holdout statistics, independently recalculated 540000–640000 masked-audit population, source-reported 10–10000 V4.1.3 census, 21-target affine differential run, and the named Lean build receipts.

**Namespace scope:** Physical midpoint M, physical offset R, OMC source s and owner r, integer owner-stage d, factorial bracket k, primorial index n, and prime p retain their source-defined roles.
