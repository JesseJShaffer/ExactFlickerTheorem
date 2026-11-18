# Batch 007 — Verified Arithmetic and Identities

**Project:** 5UP / MUR — ProjectReview  
**Batch:** 007 / 057  
**Dates represented:** 2026-09-16 through 2026-09-19  
**Sources:** 12 LedgerLog Markdown documents (104,489 inventory bytes)  
**Record format:** Explicit variables, quantified domains, exact statement, proof or derivation, and source attribution.

## 1. Source register

- **S01** [2026-09-16__README_COMPLEMENTARY_PRIME_LAYER_V1__lib-27f8fbe0.md](https://drive.google.com/file/d/1riXL6Wb6JpdABFaprB8cnvDvvSI-v7m9/view)
- **S02** [Omega_Modular_Complement_Conversation_Record_2026-09-16 (1)__lib-ad345fcd.md](https://drive.google.com/file/d/18TvocbU_PikYzwimkZLS3dDobADL53Xm/view)
- **S03** [2026-09-17__README__lib-7c6298f9.md](https://drive.google.com/file/d/12q-FQ1x0l82ZcGxhxpr8JIVYKSQso9j_/view)
- **S04** [2026-09-17__RUN_MUR_OMC_HARD_CASE_PIPELINE__lib-ef1723ac.md](https://drive.google.com/file/d/1cREzQHR1a4ETfk4zvzh94afPY91e6Jy7/view)
- **S05** [2026-09-17__RUN_MUR_OMC_OWNER_MARGIN_AUDIT__lib-b261b2c0.md](https://drive.google.com/file/d/1IA3Irdosu2RfkDVGfNe0DN1uB4KFN5oP/view)
- **S06** [2026-09-18__RUN_MUR_OMC_ACTIVE_OWNER_RESIDUAL_AUDIT__lib-aa45357c.md](https://drive.google.com/file/d/1JozTb6x6HS2q0oa9KWku49kPkvgf9872/view)
- **S07** [2026-09-18__RUN_MUR_OMC_GLOBAL_SIX_OWNER_RESIDUAL_AUDIT__lib-e641066d.md](https://drive.google.com/file/d/1rGop6OZcGqt-bdnnpQ2MyZKSPF1sfoaq/view)
- **S08** [2026-09-18__RUN_MUR_OMC_PRIMORIAL_LIFT_DISCREPANCY_AUDIT__lib-25180dc0.md](https://drive.google.com/file/d/1ufRkEZUfR6eIyWTnvbp9jspzrhzKTEE4/view)
- **S09** [2026-09-18__RUN_MUR_OMC_PRIMORIAL_PHASE_TRANSFER_AUDIT__lib-c59819bc.md](https://drive.google.com/file/d/1ruVVKohYddRD9DheZ_Hzk2wUB-Qr-LNE/view)
- **S10** [2026-09-18__RUN_MUR_OMC_DENSE_FINAL_DISCREPANCY_FFT_AUDIT__lib-554f6c73.md](https://drive.google.com/file/d/1ntpn8LMJ5mxNO64GNAZbF01LfncFJBnb/view)
- **S11** [5UP_Historical_Conversations_Research_Archive_2026-09-18__lib-e19abde7.md](https://drive.google.com/file/d/1YJXHwUeldJDld5qp-VwQHor0pC6M_GLy/view)
- **S12** [2026-09-19__Pasted markdown__lib-421ba094.md](https://drive.google.com/file/d/1tYtrYiH-uXvqcdyir0hAohREDssCY2uR/view)

## 2. Variable and domain dictionary

The sources use multiple arithmetic processions. Every result below selects one of the following namespaces.

### 2.1 Complementary/Omega-Modular-Complement namespace

| Symbol | Meaning |
|---|---|
| \(E=2M\) | Fixed even target \(E\ge 10\); \(M=E/2\) is its integer midpoint |
| \(p\) | Candidate **prime summand**, usually an odd prime \(3\le p<M\) |
| \(c=c_E(p)\), or \(Z\) | Complement \(E-p\), with \(M<c\le E-3\) for strict lower-prime layers |
| \(r\) | Prime **factor/obstruction owner** of \(c\); its name differs from prime summand \(p\) |
| \(\nu_r(c)\) | Exponent of prime \(r\) in the positive integer \(c\) |
| \(\omega(c)\) | Number of distinct prime factors of \(c\) |
| \(\Omega(c)\) | Number of prime factors of \(c\), counted with multiplicity |
| \(\phi(n)\) | Euler totient: count of \(1\le a\le n\) coprime to \(n\) |
| \(\mathcal P_E\) | Canonical prime-source set, either strict \(\{p:3\le p<M,\ p\text{ prime}\}\) or inclusive \(\{p:2\le p\le M,\ p\text{ prime}\}\), selected explicitly per statement |
| \(\mathcal O_E(p)\) | Eligible proper prime-factor owner set of complement \(c_E(p)\) |
| \(\mathcal A_r(E)\) | Fixed-\(E\) source slice whose complements are properly divisible by owner \(r\) |
| \(K,U,G,D\) | Strict lower-prime-layer count, blocked-layer count, prime-complement count, and diagonal prime-midpoint indicator, respectively |
| \(m_E(p)\) | Number of distinct active odd prime owners of the composite complement |
| \(H_m(E)\) | Count of strict layers with precisely \(m\) active owners |
| \(S_j(E)\) | \(j\)-th combinatorial incidence/intersection moment \(\sum_p\binom{m_E(p)}j\) |
| \(T_t(E)\) | Odd-order inclusion–exclusion truncation, with \(t\) an odd positive integer |
| \(\Delta_t(E)\) | Exact truncation excess \(T_t(E)-U(E)\) |

For strict layers, the active odd owner horizon is
\[
R_E=\lfloor\sqrt{E-3}\rfloor,\qquad
\mathcal R_E=\{r\text{ odd prime}:r\le R_E\}.
\]

### 2.2 Paired-radius and primorial-lift namespace

| Symbol | Meaning |
|---|---|
| \(E=2M\) | Fixed even target |
| \(R\) | Midpoint radius/offset, an integer \(0\le R\le M-2\); paired endpoints are \(M-R\) and \(M+R\) |
| \(L=M-1\) | Cardinality of the raw offset interval |
| \(q_j\) | \(j\)-th successive prime stage; this is a **modular generator**, rather than the quotient variable |
| \(Q_j=\prod_{i\le j}q_i\) | Primorial stage modulus |
| \(\nu_j\) | Number of raw forbidden residue classes: \(1\) when \(q_j\mid E\), and \(2\) otherwise for odd \(q_j\) |
| \(A_j=\prod_{i\le j}(q_i-\nu_i)\) | Full-period CRT survivor count through stage \(j\) |
| \(S_j^{\rm raw}\) | Count of raw surviving radius positions after stage \(j\), on the declared finite offset interval |
| \(h_j\) | Number of radius positions newly removed by stage \(j\) |
| \(\mathscr D_j=Q_j S_j^{\rm raw}-L A_j\) | **Signed integer discrepancy numerator** for raw stage \(j\) |
| \(g_j=\nu_j S_{j-1}^{\rm raw}-q_j h_j\) | Local signed stage-gain numerator |
| \(W_j\) | Optional short name for the wheel modulus \(Q_j\); distinguished from a quotient coordinate |

**Important disambiguation:** \(S_j^{\rm raw}\) in this section counts raw surviving radii. The symbol \(S_j(E)\) in §2.1 is a combinatorial incidence moment. The integer \(\mathscr D_j\) is a signed discrepancy; \(D(E)\) is the diagonal prime indicator.

### 2.3 Modular, binary, rational, and 5UP coordinates

| Symbol | Meaning |
|---|---|
| \(n,N\) | Positive integer being encoded |
| \(d,m\) | Positive modulus; \(n=dQ+R\) with quotient \(Q=\lfloor n/d\rfloor\) and residue \(R=n\bmod d\) |
| \(\lambda\) | Rational-anchor denominator/prime modulus when used in floor identities |
| \(k\) | Rational-anchor numerator, with \(1\le k<\lambda\) |
| \(B,\beta\) | Binary valuation coordinate \(\nu_2(n)\) and odd part \(u(n)\) |
| \(Y_{\rm sq}(n)\) | Largest positive divisor of \(n\) not exceeding \(\sqrt n\) |
| \(Z_{\rm sq}(n)=n/Y_{\rm sq}(n)\) | Complementary factor in the Procession of Squares |
| \(S_{\rm sq}(n)=Y_{\rm sq}(n)/Z_{\rm sq}(n)\) | Squareness ratio, distinct from all \(S_j\) above |
| \(P,Q\) | When written as **Procession names**, two coordinate encodings sharing input \(n\); when used as integer variables, their exact meaning is specified in the local result |

---
## 3. Omega-Modular-Complement arithmetic

### PR-007-001 — Canonical complement coordinate

**Classification:** Universal exact arithmetic.

**Hypotheses.** Let \(E\ge4\) be even and let \(p\) be a prime with \(2\le p\le E/2\).

**Statement.** Define \(c_E(p)=E-p\). Then
\[
\boxed{p+c_E(p)=E,\quad c_E(p)\ge E/2\ge2}.
\]
The ordered object \((E,p)\) uniquely determines the complement and its arithmetic fiber.

**Proof.** By substitution \(p+(E-p)=E\). The inequality \(p\le E/2\) implies \(E-p\ge E/2\).

**Scope:** Every even \(E\ge4\) and canonical prime summand \(p\).  
**Sources:** S02; S11 §5.

### PR-007-002 — Prime-factor valuation fiber

**Classification:** Universal exact arithmetic construction.

For any integer \(c\ge2\), define the prime-modular fiber
\[
F(c)=
\left\{\left(r,\left\lfloor\frac cr\right\rfloor,
c\bmod r,\nu_r(c)\right):
r\text{ prime},\ r\le c\right\}.
\]
Every entry satisfies
\[
\boxed{c=r\left\lfloor\frac cr\right\rfloor+(c\bmod r)},
\qquad 0\le c\bmod r<r.
\]

**Proof.** Euclidean division for each prime modulus \(r\).

**Scope:** All integers \(c\ge2\), including every complement \(c_E(p)\).  
**Source:** S02.

### PR-007-003 — Exact dependent family over complement layers

**Classification:** Exact indexed-set construction.

For even \(E\ge4\), put
\[
\mathcal P_E^{\le}=\{p\text{ prime}:2\le p\le E/2\}
\]
and define
\[
\boxed{\mathcal X_E=
\bigsqcup_{p\in\mathcal P_E^{\le}}\{p\}\times F(c_E(p)).}
\]

Each fiber is indexed by its actual prime summand \(p\); hence the projection to \(p\) partitions the total object into disjoint fibers. The construction is a dependent sum/indexed disjoint union.

**Scope:** Every even \(E\ge4\).  
**Source:** S02.

### PR-007-004 — Omega aggregation from valuations

**Classification:** Universal exact fundamental-theorem-of-arithmetic identity.

For every integer \(c\ge2\),
\[
\boxed{c=\prod_{r\text{ prime}}r^{\nu_r(c)}},
\quad
\boxed{\Omega(c)=\sum_{r\text{ prime}}\nu_r(c)},
\quad
\boxed{\omega(c)=\sum_{r\text{ prime}}\mathbf1_{\nu_r(c)\ge1}}.
\]
All displayed products and sums have finite effective support.

**Proof.** Uniqueness of prime factorization and the definitions of total and distinct prime-factor multiplicity.

**Scope:** Every \(c\ge2\).  
**Source:** S02.

### PR-007-005 — Omega primality and composite classification

**Classification:** Universal exact arithmetic equivalence.

For \(c\ge2\),
\[
\boxed{\Omega(c)=1\iff c\text{ is prime}},\qquad
\boxed{\Omega(c)\ge2\iff c\text{ is composite}}.
\]

**Proof.** The unique prime factorization of \(c\) has precisely one factor with multiplicity exactly when \(c\) is prime.

**Scope:** All \(c\ge2\).  
**Source:** S02.

### PR-007-006 — Proper owner-set primality criterion

**Classification:** Universal exact arithmetic equivalence.

For \(c\ge2\), define
\[
\mathcal O(c)=
\{r\text{ prime}:r\mid c,\ r\le\sqrt c\}.
\]
Then
\[
\boxed{
\mathcal O(c)=\varnothing\iff c\text{ prime}},\qquad
\boxed{\mathcal O(c)\ne\varnothing\iff c\text{ composite}}.
\]

**Proof.** Each composite \(c\) has a prime divisor at most \(\sqrt c\), while each prime \(c\) has only itself as a positive prime divisor, and \(c>\sqrt c\).

**Scope:** Every \(c\ge2\).  
**Sources:** S01, S02; S11 §5.

### PR-007-007 — Prime-power depth as a modular shadow hierarchy

**Classification:** Universal exact valuation/modular equivalence.

For prime \(r\), integer \(c=E-p>0\), and positive integer \(a\),
\[
\boxed{r^a\mid c\iff E\equiv p\pmod{r^a}}.
\]
Consequently,
\[
\boxed{
\nu_r(E-p)=
\max\bigl(\{0\}\cup\{a\ge1:E\equiv p\pmod{r^a}\}\bigr)}.
\]

**Proof.** \(r^a\mid(E-p)\) is the definition of congruence modulo \(r^a\). The valuation is the greatest such exponent.

**Scope:** Every \(E>p\ge0\) and prime \(r\).  
**Source:** S02.

### PR-007-008 — Reflected-owner modular phase

**Classification:** Universal exact divisibility identity.

For integers \(E,p\) and prime \(r\),
\[
\boxed{r\mid(E-p)\iff p\bmod r=E\bmod r}.
\]
For even \(E\) and odd \(p,r\), the proper forward-shadow condition can equivalently be expressed as
\[
\boxed{E\equiv p+r\pmod{2r}}
\]
when \(r\mid(E-p)\) and the complement is an odd multiple of \(r\).

**Proof.** Congruence of \(E-p\) to zero. An odd multiple of an odd \(r\) is congruent to \(r\) modulo \(2r\).

**Scope:** All integer phases, with the parity refinement on odd-prime complementary layers.  
**Sources:** S01, S02, S11.

### PR-007-009 — Saturated proper-owner cover equivalence

**Classification:** Universal exact logical equivalence.

For even \(E\ge4\), use the inclusive canonical source set \(\mathcal P_E^{\le}\) of PR-007-003 and define
\[
\mathcal A(E)=\{p\in\mathcal P_E^{\le}:\mathcal O(E-p)\ne\varnothing\}.
\]
Then
\[
\boxed{
\mathcal A(E)=\mathcal P_E^{\le}
\iff
\forall p\in\mathcal P_E^{\le},\ E-p\text{ composite}
}.
\]
Equivalently,
\[
\boxed{
\exists\,p\in\mathcal P_E^{\le}:
\operatorname{Prime}(E-p)
\iff
|\mathcal P_E^{\le}\setminus\mathcal A(E)|\ge1
}.
\]

**Proof.** Apply PR-007-006 to each complement and take the union of its indexed source fibers.

**Scope:** Every even \(E\ge4\), with the prime summand 2 and diagonal cases included in the stated canonical domain.  
**Sources:** S02; S11 §5.

### PR-007-010 — Strict prime-layer incidence conservation

**Classification:** Universal exact finite-set identity.

For even \(E=2M\ge10\), take
\[
\mathcal P_E^{<}=\{p\text{ odd prime}:3\le p<M\}.
\]
Let \(K(E)=|\mathcal P_E^{<}|\), \(U(E)\) count these layers with composite complement, \(G(E)\) count those with prime complement, and \(D(E)=\mathbf1_{\operatorname{Prime}(M)}\). Then
\[
\boxed{K(E)=U(E)+G(E)},\qquad
\boxed{D(E)+K(E)-U(E)=D(E)+G(E)}.
\]
If \(R_{\rm ori}(E)\) counts **ordered odd-prime Goldbach representations**,
\[
\boxed{R_{\rm ori}(E)=2G(E)+D(E)}.
\]

**Proof.** Strict layers have a prime/composite complement partition. Every off-diagonal prime pair contributes two ordered representations; the diagonal contributes one.

**Scope:** Even \(E\ge10\), strict lower-half odd-prime domain.  
**Sources:** S01, S05, S06.

### PR-007-011 — Complete active-owner horizon of strict complements

**Classification:** Universal exact arithmetic.

For even \(E=2M\ge10\) and strict odd prime \(3\le p<M\), put \(c=E-p\). Then
\[
M<c\le E-3.
\]
For composite \(c\), its least prime divisor satisfies
\[
\boxed{\operatorname{LPF}(c)\le\sqrt c\le\sqrt{E-3}},
\]
and is odd. Thus the active odd owner-prime set
\[
\mathcal R_E=\{r\text{ odd prime}:r\le\lfloor\sqrt{E-3}\rfloor\}
\]
contains a proper owner for every composite strict complement.

**Proof.** The composite least-prime-factor square-root inequality, together with \(c\) odd.

**Scope:** All strict complement layers for even \(E\ge10\).  
**Sources:** S01, S06.

### PR-007-012 — Active-owner and complete-prime-factor composite classification

**Classification:** Exact universal arithmetic.

For every composite strict complement \(c=E-p\), the set
\[
\{r\text{ prime}:r\mid c\}
\]
contains the least prime factor \(\operatorname{LPF}(c)\) in the active set \(\mathcal R_E\). Thus the full factor family and active-owner family both classify the complement as composite.

**Proof.** PR-007-011.

**Scope:** Even \(E\ge10\), strict odd prime-source complements that are composite.  
**Source:** S06.

### PR-007-013 — Coalesced strict-source owner has one-layer capacity

**Classification:** Universal exact arithmetic.

Let \(E=2M\ge10\) be even and let \(r\in\mathcal R_E\) be an odd prime with \(r\mid E\). Then
\[
\boxed{
\{p\in\mathcal P_E^{<}:r\mid(E-p)\}=\{r\}.
}
\]

**Proof.** Since \(r\mid E\), the divisibility \(r\mid(E-p)\) is equivalent to \(r\mid p\). A prime \(p\) divisible by prime \(r\) equals \(r\). The active horizon ensures \(r<M\).

**Scope:** Strict complementary prime layers for target-dividing active primes.  
**Sources:** S01, S06.

### PR-007-014 — Proper composite-divisor count

**Classification:** Universal exact divisor-count identity.

For each integer \(c\ge2\), with \(\tau(c)\) denoting the number of positive divisors,
\[
\boxed{
|\{d:d\mid c,\ 1<d<c\}|=\tau(c)-2.
}
\]
Examples:
\[
\tau(7)-2=0,\quad \tau(9)-2=1,\quad \tau(120)-2=14.
\]

**Proof.** The distinct divisors \(1,c\) are removed from the complete divisor set; \(\tau(120)=16\) follows from \(120=2^3\cdot3\cdot5\).

**Scope:** Every integer \(c\ge2\).  
**Source:** S06.

## 4. Exact inclusion–exclusion and owner-depth results

### PR-007-015 — Moment identity from active-owner multiplicity

**Classification:** Universal finite combinatorial identity.

Let each strict source layer \(p\) have \(m_E(p)\ge0\) distinct active odd prime owners and let \(H_m(E)\) count layers with exactly \(m\) owners. For integer \(j\ge1\), define
\[
S_j(E)=\sum_{p\in\mathcal P_E^{<}}\binom{m_E(p)}j.
\]
Then
\[
\boxed{S_j(E)=\sum_{m\ge0}H_m(E)\binom mj}.
\]

**Proof.** Partition the source set by multiplicity \(m\), then interchange the two finite sums.

**Scope:** Every finite strict prime-source population and every \(j\ge1\).  
**Sources:** S01, S06.

### PR-007-016 — Exact odd-order Bonferroni excess

**Classification:** Universal exact finite combinatorial identity.

For odd positive \(t\), set
\[
T_t(E)=\sum_{j=1}^t(-1)^{j+1}S_j(E).
\]
Then
\[
\boxed{
T_t(E)-U(E)
=\Delta_t(E)
=\sum_{m\ge1}H_m(E)\binom{m-1}t\ge0}.
\]

**Proof.** For an obstructed layer of multiplicity \(m\ge1\),
\[
\sum_{j=1}^t(-1)^{j+1}\binom mj
=1+\binom{m-1}t\quad(t\text{ odd}).
\]
Summing over all layers produces the identity.

**Scope:** Every finite exact owner incidence system and odd truncation order \(t\ge1\).  
**Sources:** S01, S06, S07.

### PR-007-017 — Fifth-order residual as a weighted depth census

**Classification:** Universal exact multiplicity identity.

At odd truncation order \(t=5\),
\[
\boxed{
\Delta_5(E)
=\sum_{p:\,m_E(p)\ge6}\binom{m_E(p)-1}{5}.
}
\]
Each depth \(m=6,7,8\) contributes respectively \(1,6,21\).

**Proof.** Substitute \(t=5\) into PR-007-016 and evaluate \(\binom{5}{5}=1,\binom65=6,\binom75=21\).

**Scope:** Every strict source set with finitely many active prime owners.  
**Sources:** S06, S07.

### PR-007-018 — Six-owner reduction for bounded even targets

**Classification:** Exact bounded arithmetic theorem.

For every even \(10\le E\le358746\), every **odd** strict complement \(c=E-p\) has at most six distinct odd prime factors. Consequently,
\[
\boxed{
\Delta_5(E)
=H_6(E)
}
\]
where \(H_6(E)\) counts strict source layers whose complements have precisely six active odd prime owners.

**Proof.** The seven smallest distinct odd primes have product
\[
3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19
=\boxed{4{,}849{,}845}>358746.
\]
An integer \(c<E\le358746\) containing seven distinct odd prime factors would be at least this product. Therefore \(m_E(p)\le6\). PR-007-017 shows that the only surviving fifth-order error contribution is 1 for each six-owner layer.

**Scope:** Entire stated bounded even-target range, using the active odd owner family.  
**Source:** S07.

### PR-007-019 — Exact fifth-order positivity certificate

**Classification:** General conditional arithmetic theorem.

For strict source target \(E\) define the diagonal \(D(E)\), strict count \(K(E)\), and active fifth-order truncation \(T_5(E)\). Then
\[
\boxed{
D(E)+K(E)-T_5(E)
=D(E)+G(E)-\Delta_5(E)}.
\]
In particular,
\[
\boxed{
D(E)+K(E)-T_5(E)\ge1
\Longrightarrow D(E)+G(E)\ge1.
}
\]

**Proof.** PR-007-010 gives \(K=U+G\), and PR-007-016 gives \(T_5=U+\Delta_5\).

**Scope:** Every even target with the stated strict-source and active-owner definitions.  
**Sources:** S05–S07.

### PR-007-020 — Exact six-owner modular anchor certificate

**Classification:** Universal exact arithmetic.

If a strict composite complement \(c=E-p\) has six distinct prime owners \(r_1,\ldots,r_6\), define
\[
A=\prod_{i=1}^{6}r_i.
\]
Then \(A\mid c\), so \(c=vA\) for an integer \(v\ge1\), and
\[
\boxed{E=p+vA},\qquad
\boxed{E\bmod A=p\bmod A},\qquad
\boxed{E\bmod r_i=p\bmod r_i\quad(1\le i\le6)}.
\]

**Proof.** Distinct prime divisibility yields divisibility by their product, and \(E-p=c=vA\).

**Scope:** All six-distinct-owner composite complement layers.  
**Source:** S07.

## 5. Primorial lift and signed discrepancy

### PR-007-021 — Paired-radius coordinate reconstruction

**Classification:** Universal exact arithmetic and finite carrier count.

For \(E=2M\ge4\), let
\[
\mathcal R_M=\{R\in\mathbb N:0\le R\le M-2\}.
\]
Then
\[
\boxed{|\mathcal R_M|=M-1=L},\qquad
\boxed{(M-R)+(M+R)=E}.
\]
The lower endpoint is at least \(2\) on the declared carrier.

**Proof.** Count the consecutive radii from 0 to \(M-2\); add the two endpoint expressions.

**Scope:** Every integer midpoint \(M\ge2\).  
**Source:** S08.

### PR-007-022 — Raw paired modular coalescence

**Classification:** Universal exact modular arithmetic for odd primes.

For odd prime \(q\) and radius \(R\),
\[
q\mid(M-R)\iff R\equiv M\pmod q,\qquad
q\mid(M+R)\iff R\equiv -M\pmod q.
\]
The two forbidden classes coincide precisely when \(q\mid E=2M\). Thus their number is
\[
\boxed{
\nu_q(E)=
\begin{cases}
1,&q\mid E,\\
2,&q\nmid E.
\end{cases}
}
\]

**Proof.** Solve each congruence for \(R\). Coincidence means \(2M\equiv0\pmod q\), equivalently \(q\mid E\).

**Scope:** Every odd prime modulus and even target.  
**Sources:** S08, S11, S12.

### PR-007-023 — Exact full-period paired-wheel capacity

**Classification:** Universal exact CRT product.

Let \(q_1,\ldots,q_j\) be distinct odd primes and let
\[
Q_j=\prod_{i=1}^j q_i,\qquad
A_j=\prod_{i=1}^j(q_i-\nu_{q_i}(E)).
\]
Then the number of radius residue classes modulo \(Q_j\) surviving every paired forbidden class is exactly
\[
\boxed{A_j},
\]
and the full-period survivor density is
\[
\boxed{\frac{A_j}{Q_j}
=\prod_{i=1}^j\left(1-\frac{\nu_{q_i}(E)}{q_i}\right)}.
\]

**Proof.** CRT identifies the complete residue system modulo \(Q_j\) with the product of the residue systems modulo each \(q_i\). Each factor has \(q_i-\nu_{q_i}(E)\) allowed choices.

**Scope:** Each finite set of distinct odd prime generators.  
**Sources:** S08, S12.

### PR-007-024 — Primorial lift recurrence for signed discrepancy

**Classification:** Universal exact integer arithmetic identity.

Take stage \(j\), with
\[
Q_j=q_jQ_{j-1},\qquad
A_j=(q_j-\nu_j)A_{j-1},\qquad
S_j^{\rm raw}=S_{j-1}^{\rm raw}-h_j,
\]
and define
\[
\mathscr D_j=Q_jS_j^{\rm raw}-L A_j,\qquad
g_j=\nu_jS_{j-1}^{\rm raw}-q_jh_j.
\]
Then
\[
\boxed{
\mathscr D_j=
(q_j-\nu_j)\mathscr D_{j-1}+Q_{j-1}g_j.
}
\]

**Proof.** Substitute:
\[
\begin{aligned}
\mathscr D_j
&=Q_{j-1}q_j(S_{j-1}^{\rm raw}-h_j)
-L(q_j-\nu_j)A_{j-1}\\
&=(q_j-\nu_j)
(Q_{j-1}S_{j-1}^{\rm raw}-LA_{j-1})\\
&\quad+Q_{j-1}(\nu_jS_{j-1}^{\rm raw}-q_jh_j).
\end{aligned}
\]

**Scope:** Every finite paired-radius stage system satisfying the three displayed stage relations; the local count \(h_j\) counts newly removed raw survivors.  
**Source:** S08.

### PR-007-025 — Exact rational discrepancy from integer numerator

**Classification:** Universal algebraic identity.

With the definitions of PR-007-024, the finite-prefix raw survivor count differs from its complete-wheel density main term by
\[
\boxed{
S_j^{\rm raw}-L\frac{A_j}{Q_j}
=\frac{\mathscr D_j}{Q_j}.
}
\]

**Proof.** Divide \(\mathscr D_j=Q_jS_j^{\rm raw}-LA_j\) by \(Q_j>0\).

**Scope:** All primorial stages and finite paired carriers.  
**Source:** S08.

### PR-007-026 — Endpoint correction and strict OMC count conservation

**Classification:** Universal exact arithmetic under fully activated proper-prime ownership.

For a completed proper-paired sieve on \(\mathcal R_M\), let \(P_{\rm proper}(E)\) count surviving radius positions with prime endpoints. Let \(G(E)\) be the strict off-diagonal lower-prime-source survivor count, and \(D(E)\) the prime diagonal indicator. Then
\[
\boxed{P_{\rm proper}(E)=D(E)+G(E)}.
\]
The strict OMC prime-source count equals \(G(E)\), and
\[
\boxed{K(E)=U(E)+G(E)}.
\]

**Proof.** Each unordered prime pair corresponds to one radius \(R\ge0\); the diagonal occurs only at \(R=0\). Strict pairs correspond bijectively to lower-prime-source layers.

**Scope:** Every even \(E\ge10\), with complete eligible owner processing and prime self-equality handled as prime.  
**Source:** S08.

## 6. Shared-base 5UP, binary, square and phase identities

### PR-007-027 — Lossless Unit Procession

**Classification:** Universal exact arithmetic representation.

For every \(n\ge2\), let \(\ell(n)\) be its least prime factor. Then
\[
\boxed{n=\ell(n)\cdot\frac n{\ell(n)}}.
\]
Moreover,
\[
\boxed{\frac n{\ell(n)}=1\iff n\text{ is prime}}.
\]

**Proof.** \(\ell(n)\mid n\). The quotient is 1 precisely when \(n=\ell(n)\), itself prime.

**Scope:** Every \(n\ge2\).  
**Sources:** S11, S12.

### PR-007-028 — Exact shared-base coordinate join

**Classification:** Universal exact construction.

Let \(\mathcal P(n)=(u_1(n),u_2(n))\) and \(\mathcal Q(n)=(v_1(n),v_2(n))\) be any two coordinate encodings defined on the same arithmetic domain \(X\), each with its stated reconstruction law. Define
\[
\boxed{
5UP_{\mathcal P,\mathcal Q}(n)=
(n,u_1(n),u_2(n),v_1(n),v_2(n)).
}
\]
The first coordinate recovers \(n\), while the paired projections recover both procession coordinates. For any finite subset \(F\subseteq X\) and weight function \(w\),
\[
\boxed{\operatorname{MUR}_F(w)=
\sum_{n\in F}w(5UP_{\mathcal P,\mathcal Q}(n))}
\]
is a finite exact arithmetic valuation.

**Scope:** All pairs of coordinate maps over a common base and finite valuation carriers.  
**Source:** S12 §1, §15.

### PR-007-029 — Least-obstruction-owner Boolean product

**Classification:** Universal exact finite Boolean identity.

Let \(\mathcal P\) be a finite ordered set of prime generators and let
\[
I_q(R)=\mathbf1_{\{q\mid M-R\ \lor\ q\mid M+R\}}.
\]
For \(p\in\mathcal P\), define
\[
\boxed{
L_p(R)=I_p(R)\prod_{\substack{q\in\mathcal P\\q<p}}(1-I_q(R)).
}
\]
Then \(L_p(R)=1\) exactly when \(p\) is the smallest generator in \(\mathcal P\) striking the radius \(R\); otherwise \(L_p(R)=0\).

**Proof.** The leading factor records the \(p\)-strike. Every prior factor equals 1 exactly when its generator has no strike.

**Scope:** Every finite ordered generator set and integer radius.  
**Source:** S12 §3.

### PR-007-030 — Exact signed powerset expansion of first ownership

**Classification:** Universal combinatorial identity.

With the setup of PR-007-029,
\[
\boxed{
L_p(R)=I_p(R)
\sum_{B\subseteq\{q\in\mathcal P:q<p\}}
(-1)^{|B|}\prod_{q\in B}I_q(R).
}
\]
For \(k\) earlier striking generators, the product's sum equals
\[
\boxed{(1-1)^k},
\]
interpreted as 1 for \(k=0\), and 0 for \(k\ge1\).

**Proof.** Expand the finite product distributively. Group subsets by cardinality and use the binomial theorem.

**Scope:** Every finite generator family and radius.  
**Source:** S12 §3.

### PR-007-031 — Binary valuation/odd-part reconstruction

**Classification:** Universal exact arithmetic.

For positive integer \(n\), let \(b=\nu_2(n)\) and \(u=n/2^b\). Then
\[
\boxed{n=2^bu},\quad\boxed{u\text{ odd}}.
\]
The distinguished odd-part fiber \(u=1\) consists exactly of the powers \(2^b\), \(b\ge0\).

**Proof.** Repeatedly factor the largest power of 2 from \(n\); the remaining quotient is odd.

**Scope:** All positive integers \(n\).  
**Source:** S12 §6.

### PR-007-032 — Exact parity-valid midpoint pairs

**Classification:** Universal exact parity equivalence.

For even \(E=2M\ge6\), the two endpoints \(M-R\) and \(M+R\) are odd exactly when
\[
\boxed{M\not\equiv R\pmod2}.
\]
Equivalently, when both endpoints are positive,
\[
\boxed{\nu_2(M-R)=\nu_2(M+R)=0}.
\]

**Proof.** \(M-R\) and \(M+R\) have the same parity; they are odd precisely when \(M,R\) have opposite parity.

**Scope:** Every integer midpoint \(M\ge3\) and radius \(R\) with positive endpoints.  
**Source:** S12 §6.

### PR-007-033 — Dyadic quotient/remainder representation

**Classification:** Universal exact Euclidean division.

For \(j\ge0\), \(n\ge0\), let
\[
Q_j^{(2)}(n)=\lfloor n/2^j\rfloor,\quad
V_j^{(2)}(n)=n\bmod2^j.
\]
Then
\[
\boxed{
n=2^jQ_j^{(2)}(n)+V_j^{(2)}(n)},
\qquad
\boxed{0\le V_j^{(2)}(n)<2^j}.
\]

**Scope:** Every nonnegative integer and integer scale \(j\ge0\).  
**Source:** S12 §6.

### PR-007-034 — Invertibility and periodicity of dyadic modular scaling

**Classification:** Universal exact finite-group arithmetic.

For any odd modulus \(m\ge3\), multiplication by 2 defines a permutation of the ring \(\mathbb Z/m\mathbb Z\). The sequence \(2^k\bmod m\) is periodic for \(k\ge0\), with least positive period \(\operatorname{ord}_m(2)\), the multiplicative order of 2 modulo \(m\).

**Proof.** \(\gcd(2,m)=1\), hence 2 has a multiplicative inverse modulo \(m\). A finite multiplicative group has finite orders.

**Scope:** Every odd modulus \(m\ge3\).  
**Source:** S12 §7.

### PR-007-035 — Procession-of-Squares squareness invariant

**Classification:** Universal exact arithmetic.

For integer \(n\ge1\), define
\[
Y_{\rm sq}(n)=\max\{d:d\mid n,\ d\le\sqrt n\},
\qquad
Z_{\rm sq}(n)=n/Y_{\rm sq}(n).
\]
Then
\[
\boxed{0<S_{\rm sq}(n)=\frac{Y_{\rm sq}(n)}{Z_{\rm sq}(n)}
=\frac{Y_{\rm sq}(n)^2}{n}\le1},
\]
and
\[
\boxed{S_{\rm sq}(n)=1\iff n\text{ is a perfect square}}.
\]

**Proof.** \(Y_{\rm sq}\le\sqrt n\), so \(Y_{\rm sq}^2\le n\). Equality forces \(Y_{\rm sq}=\sqrt n\), an integer divisor, and conversely each square has this divisor.

**Scope:** Every integer \(n\ge1\).  
**Source:** S12 §8.

### PR-007-036 — Semiprime factor-eccentricity identity

**Classification:** Universal exact arithmetic.

For primes \(p\le q\) and \(n=pq\),
\[
\boxed{Y_{\rm sq}(n)=p,\quad Z_{\rm sq}(n)=q,\quad
S_{\rm sq}(n)=p/q}.
\]

**Proof.** The positive divisors of \(pq\) not exceeding \(\sqrt{pq}\) have largest element \(p\) (including \(p=q\), where the largest is the square root).

**Scope:** All semiprimes, including prime squares.  
**Source:** S12 §8.

### PR-007-037 — Cube-root roughness yields at most two prime factors

**Classification:** Universal exact arithmetic implication.

For integers \(E\ge2\) and \(2\le n\le E\), suppose every prime factor \(r\mid n\) satisfies \(r>E^{1/3}\). Then
\[
\boxed{\Omega(n)\le2}.
\]
Thus \(n\) is prime or semiprime.

**Proof.** If \(n\) had at least three prime factors with multiplicity, their product would exceed \(E^{1/3}\cdot E^{1/3}\cdot E^{1/3}=E\), contradicting \(n\le E\).

**Scope:** All integers \(2\le n\le E\) with the stated roughness condition.  
**Source:** S12 §9.

### PR-007-038 — Finite CRT local minimum for coprime midpoints

**Classification:** Universal exact finite-wheel extremal theorem.

Fix a finite set \(\mathcal F\) of distinct odd primes. For midpoint \(M\) define
\[
\operatorname{Surv}_{\mathcal F}(M)=
\prod_{r\in\mathcal F}(r-\nu_r(2M)),
\quad
\nu_r(2M)=
\begin{cases}
1,&r\mid M,\\
2,&r\nmid M.
\end{cases}
\]
Then
\[
\boxed{
\operatorname{Surv}_{\mathcal F}(M)\ge
\prod_{r\in\mathcal F}(r-2)
}
\]
with equality exactly when \(\gcd(M,\prod_{r\in\mathcal F}r)=1\). Every midpoint \(M=2^a\), \(a\ge0\), realizes this equality.

**Proof.** Each factor is either \(r-2\) or the larger \(r-1\). Equality occurs precisely when every factor takes its smaller value. Powers of 2 are coprime to every odd prime.

**Scope:** Complete CRT periods for every finite family of distinct odd primes.  
**Source:** S12 §5.

### PR-007-039 — Rational complementary-anchor floor identity

**Classification:** Universal exact floor-function theorem.

Let \(\lambda\ge2\) be prime, \(1\le k<\lambda\), and \(N\ge0\). Then
\[
\boxed{
\left\lfloor\frac{kN}{\lambda}\right\rfloor+
\left\lfloor\frac{(\lambda-k)N}{\lambda}\right\rfloor
=
\begin{cases}
N,&\lambda\mid N,\\
N-1,&\lambda\nmid N.
\end{cases}
}
\]

**Proof.** Write \(kN=\lambda a+r\), \(0\le r<\lambda\). Then
\[
(\lambda-k)N=\lambda(N-a)-r.
\]
For \(r=0\), the second floor is \(N-a\). For \(1\le r<\lambda\), it is \(N-a-1\). Since \(\lambda\) is prime and \(1\le k<\lambda\), \(r=0\iff\lambda\mid N\).

**Scope:** Every prime \(\lambda\), admissible \(k\), and nonnegative integer \(N\).  
**Source:** S12 §11.

### PR-007-040 — One-cell rational-anchor complement

**Classification:** Universal exact conditional floor identity.

Under PR-007-039 and \(\lambda\nmid N\),
\[
\boxed{
N-\left\lfloor\frac{kN}{\lambda}\right\rfloor
=
\left\lfloor\frac{(\lambda-k)N}{\lambda}\right\rfloor+1.
}
\]

**Proof.** Rearrange the second case of PR-007-039.

**Scope:** Every nonzero prime-modulus remainder in the rational-anchor family.  
**Source:** S12 §11.

### PR-007-041 — Rational-anchor location retains prime-square phase data

**Classification:** Universal exact modular dependency.

Fix prime \(\lambda\) and \(1\le k<\lambda\). For \(N=\lambda^2t+u\), \(0\le u<\lambda^2\),
\[
\boxed{
\left\lfloor\frac{kN}{\lambda}\right\rfloor
=k\lambda t+\left\lfloor\frac{ku}{\lambda}\right\rfloor}.
\]
Consequently,
\[
\boxed{
\left\lfloor\frac{kN}{\lambda}\right\rfloor\bmod\lambda
=
\left\lfloor\frac{k(N\bmod\lambda^2)}{\lambda}\right\rfloor\bmod\lambda.
}
\]

**Proof.** Substitute \(N=\lambda^2t+u\) and take the integer floor, then reduce modulo \(\lambda\).

**Scope:** Every \(N\ge0\), prime \(\lambda\), and admissible \(k\).  
**Source:** S12 §11.

### PR-007-042 — Exact modular-signature additive homomorphism

**Classification:** Universal exact group homomorphism.

Let \(\mathcal F=(r_1,\dots,r_s)\) be a finite family of positive moduli and define
\[
\sigma_{\mathcal F}(n)=(n\bmod r_1,\dots,n\bmod r_s)
\in\prod_{i=1}^s\mathbb Z/r_i\mathbb Z.
\]
Then
\[
\boxed{\sigma_{\mathcal F}(x+y)=\sigma_{\mathcal F}(x)+\sigma_{\mathcal F}(y)}
\]
and
\[
\boxed{\sigma_{\mathcal F}(E-x)=\sigma_{\mathcal F}(E)-\sigma_{\mathcal F}(x)}.
\]

**Proof.** Residue reduction is a homomorphism on each coordinate. Take their product.

**Scope:** All integers \(x,y,E\) and finite modulus families.  
**Source:** S11 §7.

### PR-007-043 — Reflected forbidden residue set

**Classification:** Universal exact modular classification.

For prime modulus \(r\) and pair \((x,E-x)\), the raw divisibility obstructions are
\[
\boxed{x\bmod r\in\{0,E\bmod r\}}.
\]
The raw forbidden-set cardinality is
\[
\boxed{
\bigl|\{0,E\bmod r\}\bigr|=
\begin{cases}
1,&r\mid E,\\
2,&r\nmid E.
\end{cases}}
\]

**Proof.** The first endpoint has residue zero when \(x\equiv0\pmod r\). The reflected endpoint has residue zero when \(x\equiv E\pmod r\). The two residues coincide exactly when \(r\mid E\).

**Scope:** All integer pairs and positive prime moduli, at the raw divisibility level.  
**Sources:** S11 §6–7, S12 §4.

### PR-007-044 — Modular signature ray reconstruction

**Classification:** Universal Euclidean quotient/remainder identity.

For positive modulus \(d\) and integer \(N\ge0\), define
\[
Q=\lfloor N/d\rfloor,\qquad R=N\bmod d.
\]
Then
\[
\boxed{N=dQ+R},\qquad\boxed{0\le R<d}.
\]
For fixed integers \(Q\ge0\) and \(R\ge0\), the valid modular ray consists of moduli \(d>R\) and integers \(N=dQ+R\).

**Scope:** All positive moduli and nonnegative integers.  
**Source:** S11 §8.

### PR-007-045 — Exact residue-class count in a finite window

**Classification:** Universal exact floor-function identity.

Let \(a,L,r,m\) be integers with \(m\ge1\), \(L\ge0\), and \(0\le r<m\). The number of integers
\[
n\in\{a,a+1,\dots,a+L-1\}\quad\text{with}\quad n\equiv r\pmod m
\]
equals
\[
\boxed{
\left\lfloor\frac{a+L-1-r}{m}\right\rfloor-
\left\lfloor\frac{a-1-r}{m}\right\rfloor
}.
\]

**Proof.** Count integers \(j\) satisfying \(a\le mj+r\le a+L-1\) by subtracting the floor counts at the two endpoints.

**Scope:** All integer windows and moduli with the indicated bounds.  
**Source:** S11 §16.

### PR-007-046 — Exact reflected Goldbach-window survivor criterion

**Classification:** Universal finite-set equivalence.

Let even \(E\ge4\), and let a finite integer interval \(I(a,L)\) of cardinality \(L\) satisfy
\[
I(a,L)\subseteq\{2,\dots,\lfloor E/2\rfloor\}.
\]
Define
\[
B_E(a,L)=
\{x\in I(a,L): x\text{ composite}\ \lor\ E-x\text{ composite}\}.
\]
Then
\[
\boxed{
\exists x\in I(a,L):
\operatorname{Prime}(x)\land\operatorname{Prime}(E-x)
\iff |B_E(a,L)|<L.
}
\]

**Proof.** Every pair of positive integers \(x,E-x\ge2\) is prime-prime exactly when neither endpoint is composite. The complement of \(B_E(a,L)\) inside \(I(a,L)\) has cardinality \(L-|B_E(a,L)|\).

**Scope:** Every even target and admissible finite window.  
**Source:** S11 §16.

### PR-007-047 — Totient and radical periodicity

**Classification:** Universal exact multiplicative arithmetic.

For integer \(n\ge2\), let \(\operatorname{rad}(n)=\prod_{r\mid n,\ r\ {\rm prime}}r\). Then
\[
\boxed{
\phi(n)=n\prod_{r\mid n}\left(1-\frac1r\right)},\qquad
\boxed{\frac{n}{\phi(n)}
=\prod_{r\mid n}\frac r{r-1}}.
\]
For any integer \(x\),
\[
\boxed{\gcd(x,n)=1\iff\gcd(x,\operatorname{rad}(n))=1},
\]
so the coprimality indicator repeats with period \(\operatorname{rad}(n)\).

**Proof.** Euler's totient formula and the fact that \(n\) and \(\operatorname{rad}(n)\) have the same distinct prime divisors.

**Scope:** Every integer \(n\ge2\).  
**Source:** S11 §10.

### PR-007-048 — Dyadic shell index

**Classification:** Universal exact arithmetic.

For integer \(N\ge1\), let \(j=\lfloor\log_2N\rfloor\) and \(z=N-2^j\). Then
\[
\boxed{N=2^j+z,\qquad 0\le z<2^j},
\]
and therefore
\[
\boxed{2^j\le N<2^{j+1}}.
\]

**Scope:** Every positive integer \(N\).  
**Sources:** S11 §11, S12 §7.

### PR-007-049 — Exact finite historical divisibility control

**Classification:** Direct integer arithmetic.

For \(E=10^{15}\) and midpoint \(M=E/2=500{,}000{,}000{,}000{,}000\), the upper endpoint at radius \(R=1\) is
\[
M+1=500{,}000{,}000{,}000{,}001.
\]
Its decimal digit sum is 6, so
\[
\boxed{3\mid(M+1)}.
\]

**Scope:** The explicitly displayed integer target and radius.  
**Source:** S11 §13.

## 7. Batch results and mathematical custody

**Numbered exact records:** PR-007-001 through PR-007-049.

**Principal universal areas:** dependent arithmetic fibers; quotient/remainder and valuation reconstruction; composite ownership; strict prime-layer cardinality; signed Bonferroni moments; primorial signed-discrepancy recurrence; first-owner Boolean products; exact Binary and Square Processions; finite-wheel extremal density; rational-anchor floor and prime-square phase; modular signature homomorphism; reflected finite-window counts.

**Bounded arithmetic result:** the exact fifth-order residual equals the count of six-active-owner layers over even targets \(10\le E\le358746\). Its bound is secured by the seven-distinct-odd-prime product \(4{,}849{,}845\).

**Source-level computational information:** S03–S10 specify generators, input ranges, independent audits, and reproducible output objects. The mathematical records above extract their exact identities and bounded arithmetical consequences. The September 18–19 retrospective sources S11 and S12 also preserve the explicit historical integer divisibility example PR-007-049.

**Variable separation:** strict \(p<M\) versus inclusive \(p\le M\); \(R\) physical radius versus Euclidean remainder; \(S_j(E)\) owner moment versus \(S_j^{\rm raw}\) prime-stage survivor count; \(\Delta_t(E)\) Bonferroni excess versus \(\mathscr D_j\) primorial discrepancy; \(D(E)\) diagonal indicator versus dyadic processions; \(Q_j\) primorial modulus versus quotient \(Q\).
