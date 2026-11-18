---
title: "5UP — Exact Species / Track F / PrimeEX / GPF: Formulations, Limits, and Applications"
project: "5UP / MUR / FiberSpace"
date: "2026-10-11"
document_type: "Research reference and continuity checkpoint"
focus: "Definitions, exact identities, native formulations, bounds, and possible applications"
---

# 5UP — Exact Species (ES), Track F, PrimeEX Expansion, and GPF Applications

**Reference date:** 2026-10-11  
**Scope:** Formal mathematical definitions; eight exact arithmetic species; canonical Unit Procession; prime-exponent and quotient/residual formulations; GPF-rooted populations; magnitude, exponent, and physical-domain limits; native Lean interfaces; ES/Track F and related applications.

## Scope and interpretation

This is a **formulation-focused** research reference. Goldbach is treated as an **application domain** in which the exact definitions, classifications, geometric identities, counts, and candidate-space structures can be expressed and investigated. The framework does not presuppose whether the research objective is to define, characterize, verify, refute, or prove a particular conjectural statement. A theorem is quoted with its explicit hypotheses; observations, mathematical identities, and host-accepted module interfaces are distinguished where relevant.

The three related responsibilities are:

1. **Exact Species (ES):** distinguish the complete arithmetic factor states without overlapping categories.
2. **Track F:** place those states in canonical physical MUR/Goldbach endpoint spaces, with exact ownership, reflection, demand, and capacity descriptions.
3. **PrimeEX / GPF:** expose native prime-exponent information, recursively construct factor families, enumerate populations rooted at a terminal greatest prime factor, and obtain magnitude restrictions.

Their connection is the chain

\[
\text{Unit Procession}\rightarrow\text{native exponent state}\rightarrow\text{exact species}
\rightarrow\text{GPF-rooted populations}\rightarrow\text{species limits}
\rightarrow\text{physical cells and capacity}.
\]

---

# 1. Definitions and notation

For all integers \(N\ge2\), denote:

\[
\begin{aligned}
q(N)&=\operatorname{LPF}(N), &&\text{least prime factor},\\
g(N)&=\operatorname{GPF}(N), &&\text{greatest prime factor},\\
Z(N)&=N/q(N), &&\text{canonical cofactor},\\
v_p(N)&=\max\{e\ge0:p^e\mid N\}, &&\text{prime valuation (prime }p\text{)},\\
\Omega(N)&=\sum_{p\mid N}v_p(N), &&\text{prime factors with multiplicity},\\
\omega(N)&=\#\{p:p\text{ prime},\ p\mid N\}, &&\text{distinct prime factors},\\
\lambda(N)&=\operatorname{sort}_{\downarrow}\{v_p(N):p\mid N\}, &&\text{exponent signature}.
\end{aligned}
\]

Here \(p\mid N\) within a prime-support sum means **prime** \(p\). For example,

\[
72=2^3\cdot3^2,\qquad
\Omega(72)=5,\qquad
\omega(72)=2,\qquad
\lambda(72)=(3,2).
\]

Write \(P_1=2<P_2=3<P_3=5<\cdots\), with \(P_n\) the \(n\)-th prime. Fixed-GPF populations below always have \(\operatorname{GPF}(N)=P_n\); they are **not** automatically bounded by value.

## 1.1 Canonical Unit Procession

For \(N\ge2\):

\[
\boxed{U(N)=(X,Y,Z)=\left(N,\operatorname{LPF}(N),\frac{N}{\operatorname{LPF}(N)}\right).}
\]

The reconstruction identity and factor rectangle are

\[
\boxed{X=YZ=N,\qquad \operatorname{Area}=YZ=N.}
\]

The derived canonical perimeter is

\[
\boxed{W=2(Y+Z).}
\]

For a prime \(p\), \(U(p)=(p,p,1)\). For a mixed semiprime \(pq\) with \(p<q\), \(U(pq)=(pq,p,q)\). For a prime square \(p^2\), \(U(p^2)=(p^2,p,p)\).

The cofactor \(Z(N)\) of a composite is its **greatest proper divisor**. It is distinct from the greatest *prime* factor except in special cases. Iterating the cofactor parent from a composite removes the smallest prime factor at each step and ends at \(\operatorname{GPF}(N)\).

Example:

\[
105\xrightarrow{\,Z\,}35\xrightarrow{\,Z\,}7,
\quad \operatorname{LPF}(105)=3,\quad Z(105)=35,\quad\operatorname{GPF}(105)=7.
\]

A useful augmented arithmetic state is

\[
\boxed{G(N)=\bigl(X,Y,Z,W,\Omega(N),\omega(N),\lambda(N)\bigr).}
\]

This retains the original 3D Unit Procession while adding a derived perimeter and exact factor profile.

---

# 2. The eight exact arithmetic species

The authoritative exact descriptor is \(\lambda(N)\), with \(\Omega\) and \(\omega\) as its aggregate parameters. The eight named species form a mutually exclusive and exhaustive partition for \(N\ge2\).

| # | Species | Exact exponent signature | Conditions | Example |
|---:|---|---|---|---:|
| 1 | Prime | \((1)\) | \(\Omega=\omega=1\) | \(7\) |
| 2 | Mixed semiprime | \((1,1)\) | \(\Omega=\omega=2\) | \(15=3\cdot5\) |
| 3 | Prime square | \((2)\) | \(\Omega=2,\ \omega=1\) | \(25=5^2\) |
| 4 | Simple three-factor squarefree | \((1,1,1)\) | \(\Omega=\omega=3\) | \(30=2\cdot3\cdot5\) |
| 5 | Squarelike three-factor | \((2,1)\) | \(\Omega=3,\ \omega=2\) | \(12=2^2\cdot3\) |
| 6 | Prime cube | \((3)\) | \(\Omega=3,\ \omega=1\) | \(27=3^3\) |
| 7 | Higher squarefree complex | \((1,\ldots,1)\), length \(k\ge4\) | \(\Omega=\omega=k\ge4\) | \(210=2\cdot3\cdot5\cdot7\) |
| 8 | Higher repeated-prime complex | All other partitions of \(k\ge4\) | \(\Omega=k>\omega\) | \(72=2^3\cdot3^2\) |

**Exact conventions:**

- Species 2 contains **distinct** semiprimes; species 3 separately contains prime squares.
- Species 7 and 8 retain a full \(k\)-dependent exponent profile beyond their named family labels.
- Species 8 includes pure powers \(p^k\) for \(k\ge4\), as well as mixed repeated-prime products.
- \(1\) is the multiplicative identity and lies outside the eight-species partition; \(0\) has its own origin/anchor role in modular formulations.

### 2.1 Unit Procession examples across all species

| Species | \(N=X\) | \(Y=\operatorname{LPF}(N)\) | \(Z=N/Y\) |
|---|---:|---:|---:|
| Prime | 7 | 7 | 1 |
| Mixed semiprime | 15 | 3 | 5 |
| Prime square | 25 | 5 | 5 |
| Simple three-factor | 30 | 2 | 15 |
| Squarelike three-factor | 12 | 2 | 6 |
| Prime cube | 27 | 3 | 9 |
| Higher squarefree | 210 | 2 | 105 |
| Higher repeated-prime | 72 | 2 | 36 |

---

# 3. PrimeEX: native quotient/residual exponent expansion

For \(N\ge0\) and prime \(p\ge2\), define the four-field *two-level* arithmetic signature

\[
\operatorname{PrimeEX}_p(N)=(Q,r,eQ,er)
\]

by

\[
Q=\left\lfloor\frac Np\right\rfloor,\qquad r=N\bmod p,
\qquad eQ=\left\lfloor\frac Qp\right\rfloor,\qquad er=Q\bmod p.
\]

The exact reconstruction is

\[
\boxed{N=pQ+r=p^2eQ+p\,er+r,\qquad0\le r,er<p.}
\]

**Interpretation:** \(eQ\) is a second quotient, not the prime exponent itself; \(er\) is the second residual. Consecutive zero residuals define exact prime-power depth.

For positive \(N\),

\[
\begin{aligned}
r\ne0&\iff v_p(N)=0,\\
r=0,\ er\ne0&\iff v_p(N)=1,\\
r=er=0&\iff v_p(N)\ge2.
\end{aligned}
\]

If \(r=er=0\), then \(eQ=N/p^2>0\), hence the exact recursion is

\[
\boxed{
v_p(N)=\begin{cases}
0,&r\ne0,\\
1,&r=0,\ er\ne0,\\
2+v_p(eQ),&r=er=0.
\end{cases}}
\]

In full quotient-tower notation,

\[
Q_p^0(N)=N,\quad
Q_p^{j+1}(N)=\lfloor Q_p^j(N)/p\rfloor,\quad
R_p^j(N)=Q_p^j(N)\bmod p,
\]

and

\[
\boxed{v_p(N)=\min\{j\ge0:R_p^j(N)\ne0\}}
\]

for positive \(N\) and prime \(p\). The valuation is the number of **initial consecutive zero residuals**.

### 3.1 Worked PrimeEX examples

| \(N\) | \(p\) | \((Q,r,eQ,er)\) | \(v_p(N)\) |
|---:|---:|---|---:|
| 180 | 2 | (90, 0, 45, 0) | 2 |
| 180 | 3 | (60, 0, 20, 0) | 2 |
| 180 | 5 | (36, 0, 7, 1) | 1 |
| 8 | 2 | (4, 0, 2, 0) | 3, after continuing |
| 19 | 3 | (6, 1, 2, 0) | 0 |
| 7 | 7 | (1, 0, 0, 1) | 1 |

The \(19,p=3\) row demonstrates why the second residual must be interpreted together with the first: \(er=0\) with \(r\ne0\) indicates no prime-3 divisibility.

The full support/exponent profile permits exact reconstruction:

\[
\boxed{N=\prod_{p\in\operatorname{PrimeSupport}(N)}p^{v_p(N)}.}
\]

### 3.2 Distinct exponent concepts

The project uses related but distinct quantities:

| Concept | Meaning |
|---|---|
| Prime valuation \(v_p(N)\) | Exact depth of an individual prime divisor |
| Base-power depth \(v_B(N)\) | Largest \(e\) with \(B^e\mid N\), for \(B\ge2\) and positive \(N\) |
| Generative exponent \(E\) | Parameter of a family \(X_E=A B^E+C\) |
| Exponent phase | Residual behavior of \(B^E\bmod m\) in a specified modular family |
| Exponent signature \(\lambda(N)\) | Sorted exact prime valuations used by ES |

For \(B=\prod_{p\mid B}p^{a_p}\),

\[
\boxed{v_B(N)=\min_{p\mid B}\left\lfloor\frac{v_p(N)}{a_p}\right\rfloor.}
\]

When interpreting historical “modulo-one” notation, ordinary modular arithmetic still has \(N\bmod1=0\); the historical slot represents exponent/scale metadata, not an alternate nonzero remainder modulo one.

### 3.3 Native formulations and API boundaries

The reviewed native ES/PrimeEX sources expose the following named concepts:

| Native name / surface | Role |
|---|---|
| `FiveUP.HasExactScaleDepth p n e` | Exact power \(p^e\mid n\), \(p^{e+1}\nmid n\) semantics |
| `nativePrimeSupport x` | Prime-divisor support |
| `nativeExponentValue x p`, `NativeExponentAt x p e` | Certified prime multiplicity |
| `omega5UP x`, `bigOmega5UP x` | Distinct support and total multiplicative depth |
| `NamedArithmeticSpecies` | Native eight-way species classification |
| `PEX6` | PrimeEX-depth equivalence with ES exponent fields |
| `PEX8` / `eDepth` | Executable certified prime-exponent depth |
| `endpointOwnerState x` | LPF owner, owner-depth, cofactor and cofactor species |
| `nativeGreatestPrimeFactor x` | Terminal prime / GPF label |
| `RadiusOccupationLabel.profiles`, `.gpfs` | Native profiles and GPFs for both physical endpoints |

These are source-level interfaces. Public Python API operation availability depends on the *specific installed native service and its advertised operation list*; internal Lean definitions and service operations are separate surfaces.

---

# 4. GPF-rooted ancestry and exact per-prime populations

## 4.1 Canonical parent/child construction

For composite \(N\), the immediate greatest-proper-factor parent is

\[
\boxed{Z(N)=N/\operatorname{LPF}(N).}
\]

Starting at root prime \(P_n\), the inverse factor progression attaches prime \(q\) satisfying \(q\le\operatorname{LPF}(A)\) to parent \(A\), producing \(Aq\). This gives canonical nondecreasing prime-removal order and eliminates duplicate multiplication permutations.

Selected root-7 branches:

```text
7 -> 14 -> 28                (2²·7)
7 -> 35 -> 105 -> 210       (2·3·5·7)
7 -> 49 -> 98                (2·7²)
```

GPF \(P_n\) is the terminal **root label**. It is not the immediate LPF first owner and not the greatest-proper-factor coordinate. For \(N=105\): LPF = 3; cofactor/parent = 35; GPF = 7.

## 4.2 Exact population counts per GPF

Fix \(P_n=\operatorname{GPF}(N)\); let \(k=\Omega(N)\). With \(\binom ab=0\) outside the conventional feasible range, define

\[
\boxed{S(n,k)=\binom{n-1}{k-1}}
\]

for squarefree depth \(k\), and

\[
\boxed{A(n,k)=\binom{n+k-2}{k-1}}
\]

for all products at fixed depth, with repetition allowed.

For higher repeated-prime species (#8), fixed depth \(k\ge4\) gives

\[
\boxed{R(n,k)=A(n,k)-S(n,k)
=\binom{n+k-2}{k-1}-\binom{n-1}{k-1}.}
\]

| ES # | Arithmetic species | Exact count per terminal prime \(P_n\) |
|---:|---|---|
| 1 | Prime | \(1\) |
| 2 | Mixed semiprime | \(n-1\) |
| 3 | Prime square | \(1\) |
| 4 | Three-factor squarefree | \(\binom{n-1}{2}\) |
| 5 | Three-factor squarelike | \(2(n-1)\) |
| 6 | Prime cube | \(1\) |
| 7 | Higher squarefree | \(\sum_{k=4}^{n}\binom{n-1}{k-1}\) |
| 8 | Higher repeated-prime | \(R(n,k)\) for each **fixed** \(k\ge4\); all-depth family infinite |

Species #5 has **two distinct orientations**:

\[
\{P_i^2P_n: i<n\}\quad\text{and}\quad\{P_iP_n^2:i<n\}.
\]

Each contributes exactly \(n-1\) distinct integers, hence the total \(2(n-1)\).

### Counts for first five GPF roots

| Species | \(P_1=2\) | \(P_2=3\) | \(P_3=5\) | \(P_4=7\) | \(P_5=11\) |
|---|---:|---:|---:|---:|---:|
| 1 Prime | 1 | 1 | 1 | 1 | 1 |
| 2 Mixed semiprime | 0 | 1 | 2 | 3 | 4 |
| 3 Prime square | 1 | 1 | 1 | 1 | 1 |
| 4 Simple three-factor | 0 | 0 | 1 | 3 | 6 |
| 5 Squarelike three-factor | 0 | 2 | 4 | 6 | 8 |
| 6 Prime cube | 1 | 1 | 1 | 1 | 1 |
| 7 Higher squarefree (all \(k\ge4\)) | 0 | 0 | 0 | 1 | 5 |
| 8 Higher repeated-prime (**\(k=4\) only**) | 1 | 4 | 10 | 19 | 31 |

For root \(P_4=7\), the depth-3 squarelike products are

\[
\{28,63,175\}\ \cup\ \{98,147,245\}.
\]

The depth-4 population at root 7 has \(A(4,4)=20\) products: \(S(4,4)=1\) squarefree product (210), and \(R(4,4)=19\) repeated-prime products.

## 4.3 Full exponent-signature count

Let \(\lambda=(e_1,\dots,e_d)\) be a multiset of positive prime exponents with \(k=\sum e_i\). Let \(m_j\) be the number of occurrences of exponent \(j\) in this multiset. The exact number of distinct products with terminal prime \(P_n\) and signature \(\lambda\) is

\[
\boxed{C(n,\lambda)=\binom{n-1}{d-1}\frac{d!}{\prod_{j\ge1}m_j!}.}
\]

Interpretation: choose \(d-1\) additional distinct primes below \(P_n\), include \(P_n\), then assign the exponent multiset uniquely up to repeated exponent values.

At depth \(k=4\):

| Signature | Species | Count per \(P_n\) |
|---|---|---|
| \((1,1,1,1)\) | 7 | \(\binom{n-1}{3}\) |
| \((2,1,1)\) | 8 | \(3\binom{n-1}{2}\) |
| \((2,2)\) | 8 | \(n-1\) |
| \((3,1)\) | 8 | \(2(n-1)\) |
| \((4)\) | 8 | \(1\) |

The ordinary generating functions for complete fixed-GPF depth populations are

\[
\sum_{k\ge1}A(n,k)t^k=\frac{t}{(1-t)^n},
\qquad
\sum_{k\ge1}S(n,k)t^k=t(1+t)^{n-1}.
\]

These are concise generating identities over all depths; they do not introduce a numerical endpoint cutoff.

---

# 5. Species limits and magnitude restrictions

“Limits” may mean: (i) minimum possible magnitude, (ii) exponent-depth ceiling under a height, (iii) root-availability cutoff, or (iv) physical interval clipping. These are separate restrictions.

## 5.1 General factor-profile lower bounds

For \(N\ge2\), \(k=\Omega(N)\), \(g=\operatorname{GPF}(N)\) and \(q=\operatorname{LPF}(N)\),

\[
\boxed{q^k\le N},\qquad
\boxed{g\,2^{k-1}\le N}.
\]

If \(N\) is odd,

\[
\boxed{g\,3^{k-1}\le N}.
\]

If the complete root exponent \(e_g=v_g(N)\) is retained, and every remaining supported prime is at least \(b\), then

\[
\boxed{g^{e_g}b^{k-e_g}\le N.}
\]

The exact multiplicative reconstruction is

\[
N=\prod_{p\in\operatorname{PrimeSupport}(N)}p^{v_p(N)}.
\]

The corresponding minimum-product formulation, for assigned \(b(p)\le p\) on the supported primes, is

\[
\prod_{p\in\operatorname{PrimeSupport}(N)}b(p)^{v_p(N)}\le N.
\]

These express native full-profile lower floors that can be applied either to a whole endpoint or to its Unit-Procession cofactor \(Z\).

## 5.2 Minimum magnitude by species and fixed GPF

Assume the species exists at the selected root \(g=P_n\).

| ES # | Species | General minimum / bound at GPF \(g\) | Odd-domain minimum / bound |
|---:|---|---|---|
| 1 | Prime | \(N=g\) | \(g\ge3\), \(N=g\) |
| 2 | Mixed semiprime | \(N\ge2g\) | \(N\ge3g\) |
| 3 | Prime square | \(N=g^2\) | \(g\ge3\), \(N=g^2\) |
| 4 | Three distinct primes | \(N\ge6g\) | \(N\ge15g\) |
| 5 | Squarelike three-factor | \(N=q^2g\ge4g\) **or** \(N=qg^2\ge2g^2\), \(q<g\) | \(N\ge9g\) **or** \(N\ge3g^2\) |
| 6 | Prime cube | \(N=g^3\) | \(g\ge3\), \(N=g^3\) |
| 7 | Higher squarefree depth \(k\ge4\) | \(N\ge g\prod_{i=1}^{k-1}P_i\), \(n\ge k\) | \(N\ge g\prod_{i=2}^{k}P_i\), \(n\ge k+1\) |
| 8 | Higher repeated-prime depth \(k\ge4\) | \(N\ge g2^{k-1}\) | \(N\ge g3^{k-1}\) |

The squarelike three-factor row preserves its two orientations. For a given fixed root, the lower bound \(\min(4g,2g^2)\) can be taken across their union when that family is available; the orientation-specific expressions convey stronger information.

Squarefree minimum cofactors at GPF \(g\) are:

| Total distinct factors \(k\) | Unrestricted minimum cofactor | Odd minimum cofactor |
|---:|---:|---:|
| 2 | 2 | 3 |
| 3 | 6 | 15 |
| 4 | 30 | 105 |
| 5 | 210 | 1155 |

At a fixed LPF owner \(q=P_n\), the corresponding squarefree \(k\)-factor minimum uses the owner and next \(k-1\) prime bases:

\[
\boxed{N\ge\prod_{i=n}^{n+k-1}P_i.}
\]

This is a **different anchoring convention** from the fixed-GPF minimum; it must be applied to the correct rail.

For a fixed signature and fixed root exponent, minimum products can be formulated by assigning larger remaining exponents to the smallest eligible distinct primes. If the root exponent is not prescribed, evaluate the eligible root-exponent choices and select the minimum. The exact support restrictions determine feasibility.

## 5.3 Finite height and exponent ceiling

If \(2\le N\le H\), then for every prime \(p\),

\[
\boxed{v_p(N)\le\lfloor\log_p H\rfloor,\qquad
\Omega(N)\le\lfloor\log_2 H\rfloor.}
\]

Consequently, a height-bound family has finitely many admissible exponent signatures. For an *odd* integer \(N\), \(\Omega(N)\le\lfloor\log_3H\rfloor\).

A fixed root \(g\), species and depth \(k\) can contribute to a height-bounded family only if its minimum-product floor does not exceed the height.

### Value-bounded species cells

For terminal prime \(P_n\), signature \(\lambda\), and \(H\ge2\), define the finite set

\[
\mathcal C(n,\lambda;H)=
\{N\in\mathbb N:2\le N\le H,\ \operatorname{GPF}(N)=P_n,\ \lambda(N)=\lambda\}.
\]

Its cardinality is the exact **magnitude-truncated** population. Unrestricted \(C(n,\lambda)\) is an upper bound for this cardinality and coincides with it when \(H\) admits the entire family at the stated fixed depth.

---

# 6. Track F / Exact Species physical formulation

For an even target \(E=2M\), let

\[
L_R=M-R,\qquad U_R=M+R,
\]

with radius \(R\) ranging over the **native physical domain** \(\mathcal R_M=\operatorname{midpointParitySpace}(M)\) for the chosen theorem. The endpoints obey

\[
\boxed{L_R+U_R=2M,\qquad L_RU_R=M^2-R^2.}
\]

The ordered pair-species function is

\[
\boxed{\Sigma_M(R)=(\sigma(L_R),\sigma(U_R)).}
\]

Define each exact ordered species cell by

\[
\mathcal R_{a,b}(M)=\{R\in\mathcal R_M:\sigma(L_R)=a,\ \sigma(U_R)=b\}.
\]

These give a disjoint and exhaustive partition:

\[
\boxed{\mathcal R_M=\bigsqcup_{a,b=1}^{8}\mathcal R_{a,b}(M),\qquad
|\mathcal R_M|=\sum_{a,b=1}^{8}|\mathcal R_{a,b}(M)|.}
\]

The distinguished \((1,1)\) cell is the prime–prime cell, equivalent to the corresponding Goldbach endpoint predicate under the established physical-domain hypotheses. The other ordered cells provide a complete exact description of all other species arrangements, including composite/composite configurations.

This formulation is a tool for classifying and comparing arithmetic states. It is neutral regarding which theorem, characterization, or test a later research step may pose.

## 6.1 Unit-Procession perimeter representations

For prime endpoints \(A\le B\), with \(A+B=E\), the multiplicative semiprime or square witness is

\[
N=AB,\qquad U(N)=(AB,A,B),\qquad
\boxed{W(N)=2(A+B)=2E.}
\]

This maps a pair-sum identity to a fixed-perimeter Unit-Procession rectangle. Equal primes \(A=B\) correspond to prime-square witnesses.

For the **even target itself**, separately,

\[
U(E)=\left(E,2,\frac E2\right),\qquad
\boxed{W(E)=E+4.}
\]

The witness rectangle and the target rectangle are distinct objects, related through the common target \(E\). The reflected complement rectangle \((L_R,U_R)\) also has a different role from the canonical LPF rectangle \((Y,Z)\).

## 6.2 Species-dependent physical clipping

Suppose the lower endpoint has an established species minimum \(A\) and the upper endpoint minimum \(B\). Then every matching radius satisfies

\[
A\le M-R,\qquad B\le M+R.
\]

Equivalently, in the nonnegative radius domain,

\[
\boxed{\max(0,B-M)\le R\le M-A.}
\]

If \(A+B>2M\), that ordered species cell is empty. Exact clipping also retains the native parity condition, endpoint floor, diagonal allowance, and source-specific exceptions. These restrictions provide species feasibility information in fixed targets and bounded waves.

---

# 7. Track F / ES12 development and native formulations

The reviewed cumulative Track F source organizes the exact arithmetic and physical framework in the following way:

| Layer | Formulation or interface |
|---|---|
| ES3–ES11 | Native species, exact pair partition, prime bridge, owners, reflected coordinates, cube projection, occupation |
| ES12A | LPF/GPF/exponent-depth compatibility and exact occupation identities |
| ES12B | Demand/capacity and occupation-gap implication interfaces |
| ES12C1 | Overlap, effective credit, signed owner transfer |
| ES12C2 | Wheel-support normalization and semiprime/square frontier |
| ES12C3 | Bounded semiprime source populations and owner counting |
| ES12C4 | Reflected semiprime cells and full-phase correspondence |
| ES12C5 | Clipped Wave/Shear interval counts and residual-slack envelope |
| ES12C6 | Native demand construction and its exact source/cardinality bridge |

**Accepted integration reference:** `5UP_TrackF_ES12C_Integration_v0_1_1`, host acceptance `20261010T212109934532Z`; `FiberSpaceTrackF` entry point; the reviewed acceptance audit lists 434 ordered foundation reports. This line records provenance of the named theorem surfaces without inferring any additional mathematical conclusion from the report count.

## 7.1 Native ES12C6 demand

The accepted definition is

```lean
es12c6Demand M N =
  (es12c6LowPrimeSources M N).card +
  (es12c6HighCount M N - es12c6CompositeCount M N)
```

where natural-number subtraction is saturated at zero. The accepted theorem relates this native construction to the base-safe source population:

```lean
FiveUP.UnitModular.TrackC.es12c6_demand_eq_baseSafe_card
    (M N : ℕ)
    (hM : 3 ≤ M)
    (hN : 2 ≤ N)
    (hActive : N ^ 2 ≤ 2 * M)
    (hcut : 2 * M < (N + 1) ^ 3) :
    es12c6Demand M N = (baseSafeSources M N).card
```

The corresponding cardinality/inequality interface, under its named cutoff, owner and capacity hypotheses, expresses

\[
\boxed{
D(M,N)-\operatorname{factorCappedCapacity}(M,N,D,S)
\le |\operatorname{goldbachSet}(M)|.
}
\]

Sufficient strict relations appearing in the accepted source include

\[
\operatorname{factorCappedCapacity}(M,N,D,S)<D(M,N)
\]

and a credit-corrected form

\[
\operatorname{resonanceCappedCapacity}(M,N,D)
<D(M,N)+\operatorname{factorEffectiveCredit}(M,N,D,S).
\]

Each relation is a named arithmetic condition with its declared native domain and cutoff. It can be studied, refined, or compared in the exact species geometry without predetermining a broader research objective.

## 7.2 Semiprime-specific cube frontier and GPF counts

If a positive composite \(x\) has no prime factor \(\le N\), and

\[
x<(N+1)^3,
\]

then every prime factor exceeds \(N\), so \(\Omega(x)\le2\). Thus \(x\) is either species 2 (mixed semiprime) or species 3 (prime square).

For a height \(H\) and cutoff \(K\), the canonical ordered factors of relevant semiprimes satisfy \(K<a\le b\), \(a,b\) prime, and \(ab\le H\). Define

\[
\mathcal A(H,K)=\{a\text{ prime}:K<a,\ a^2\le H\}.
\]

Then the exact bounded semiprime count, including the square diagonal once, is

\[
\boxed{
|\mathcal S(H,K)|=
\sum_{a\in\mathcal A(H,K)}
\left(\pi\!\left(\left\lfloor\frac Ha\right\rfloor\right)-\pi(a)+1\right).
}
\]

The smaller factor \(a\) is the LPF and the larger factor \(b\) is the GPF. This is a bounded member count, unlike the unrestricted GPF-rooted formulas in §4.

## 7.3 Exact reflection and phase cells

Track F ES12C4–C5 uses canonical reflected semiprime equations of the form

\[
\boxed{2M=ab+qr,\qquad a\le b,\quad q\le r,}
\]

with all source, cutoff, parity, prime support, ownership, and physical interval conditions stated in the selected native theorem. The phase parametrization can be expressed as

\[
b=\rho+kr,\qquad q=q_0-ak
\]

on a clipped valid parameter range. Wave residual and Shear quotient formulations preserve exact reflection conditions; the finite clipping identifies which arithmetically possible products actually occur as physical endpoints.

At a resonant owner stage, a capacity definition may cap effective credit. Keep three quantities separate: **raw exclusion incidence**, **distinct physical exclusions**, and **effective post-cap credit**. Likewise distinguish full prime-root families from physical/source-truncated populations.

---

# 8. GPF applications across the project

## 8.1 GPF roots and canonical counting

The GPF root indexes complete multiplicative factor families. At fixed root \(P_n\), \(\omega\), \(\Omega\), and \(\lambda\) supply increasingly precise exact populations. This is useful for counting mixed semiprimes, square orientations, higher squarefree products, repeated-prime families, and bounded subfamilies.

## 8.2 GPF stage accounting in Track C

A prime-rooted stage can organize semiprime sources by their largest prime factor. Its uniqueness supports disjoint stage accounting when each carrier is assigned by its canonical GPF. The actual first-owner/LPF label remains an independent arithmetic coordinate. For physical capacity calculations, the relevant set is the **intersection** with the target's candidate region and witness constraints.

## 8.3 Species-dependent magnitude filters

Root exponent and full prime support give size floors such as \(g^{e_g}b^{k-e_g}\le N\). When applied to \(N\le H\) or to an endpoint \(M\pm R\), they yield exact feasibility restrictions. Higher squarefree families use primorial cofactors; repeated-prime families use their distinct multiplicity profiles.

## 8.4 Track A anchored blocks

Within fixed primorial anchors, the native species/GPF information supports counting which species and cofactor forms can occur on particular rows. A physically valid row can be removed from a species-specific candidate class only when its native floor or factor-support restriction excludes it. The Track A and BC source notes include interfaces such as `feasibleSpeciesRows_eq_speciesRows`, `SpeciesRayCompatible`, and `speciesPrunedTailSlots` for preserving exact row populations under certified filters.

## 8.5 Track B and exponent phase

The quotient-tower depth \(v_p(N)\) is different from modular generative exponent phase. A prime-power divisibility profile can nevertheless label activation thresholds when an anchored wave moves through a numerical range. Coprime exponent phases and noncoprime transient/locking behavior are separate exact modular descriptions.

## 8.6 5iBER / API and data representations

PrimeEX provides native arithmetic metadata and a depth bridge while preserving the standard 5iBER quotient/residual machinery. Rooted count formulas are compact descriptions of depth-indexed families. A data representation or codec applies its own separate encoding and size contract; mathematical reconstruction and computational storage are separate application questions.

## 8.7 Geometric complementary and semiprime witnesses

A Goldbach-related prime pair \(A+B=E\) produces a product witness \(N=AB\) with factor-perimeter \(2E\). GPF and LPF respectively supply the larger and smaller prime factors of that witness. Reflected midpoint coordinates supply \(L_RU_R=M^2-R^2\). These are exact, interoperable geometrical descriptions of the same pair arithmetic.

---

# 9. Compact native development map

Use the established kernel constructs as authoritative sources for individual operations and types:

```text
Unit/geometry:
  LPF, N / LPF, nativeGreatestPrimeFactor
  endpointOwnerState, RadiusOccupationLabel

Exact multiplicity/species:
  FiveUP.HasExactScaleDepth
  nativePrimeSupport, nativeExponentValue, NativeExponentAt
  omega5UP, bigOmega5UP, NamedArithmeticSpecies

PrimeEX:
  PEX6 (depth ↔ ES exponent)
  PEX8 / eDepth (certified executable depth)

Physical/Track F:
  FiveUP.midpointParitySpace
  FiveUP.UnitModular.baseSafeSources
  FiveUP.UnitModular.TrackC.es12c6Demand
  FiveUP.UnitModular.TrackC.factorCappedCapacity
  FiveUP.UnitModular.TrackC.factorEffectiveCredit
  ES12A / ES12B / ES12C1–ES12C6

Track A / BC compatibility surfaces:
  feasibleSpeciesRows_eq_speciesRows
  SpeciesRayCompatible, speciesPrunedTailSlots
  sharedBCCapacity, goldbach_of_jointBC_gap
```

Where a document gives a mathematical formula rather than an existing declaration name, treat that formula as a **definition or statement schema** and reconcile it to the currently imported Lean type before using it in code. Public API operations are independently versioned from kernel declarations.

---

# 10. Reference checkpoints and provenance

The following are the primary existing research records reviewed for this reference:

1. **5UP / 5iBER Exact Arithmetic Species — Lean Development Path (2026-10-07)** — original eight-species and exact physical-domain plan.
2. **5UP / Track F Exact Goldbach Decomposition and Accepted ES12C Integration (2026-10-10)** — cumulative ES12C1–C6 sources, demand theorem, 434-report integration receipt.
3. **5UP ES/PrimeEX Arithmetic Species Developer Recommendations (2026-10-08)** — four-field PrimeEX semantics, canonical cofactor ancestry, fixed-root species count formulas and signature count identities.
4. **ES12C2 Accepted PrimeEX Count Review (2026-10-08/09)** — exact arithmetic combinatorial controls and bounded-count definitions.
5. **Exact Species Upgrades: Native Factor-Profile Minimum Bounds Plan (2026-10-10)** — magnitude floors, native exponent interfaces, GPF/LPF specialization and physical-cell clipping.
6. **ES12C4 Research Goals and Python → Lean Handoff (2026-10-09)** — reflected semiprime cells and ownership/resonance quantities.
7. **Track A Primorial/Flicker Exact Population Lean Path (2026-10-11)** — anchored block species, physical row filters, and Track F/BC interfaces.

Selected direct project references:

- [Exact Species Lean Path](https://drive.google.com/file/d/1xDHhHaO3rbYh9giytwNDd7ssSULSyNdi/view)
- [Final ES12C6 source](https://drive.google.com/file/d/1o1HaS01bfg-zOOlCqO-GKd3fzaWcJkmg/view)
- [PEX6 species bridge](https://drive.google.com/file/d/10gnTcOHwIlBo2PZJnTZNI7gh_YBiM44j/view)
- [PEX8 executable depth](https://drive.google.com/file/d/1MNz25Lo1spdnHzMIIS2uajvTHlFJdPKE/view)
- [Accepted ES12C integration baseline](https://drive.google.com/drive/folders/1OrayHXKr7vMufGpRSR6T4K8cZcIJXS9T)
- [Current A/BC kernel reference](https://drive.google.com/drive/folders/1w65YTWzkZGzS6xbNklMSbkNUrzqY0TNe)
- [LedgerLog](https://drive.google.com/drive/folders/194otbZVLR-zVlTP-2J_nkOppyE1_NPkU)

---

## Summary of the exact formulations

\[
\boxed{
\begin{gathered}
U(N)=\bigl(N,\operatorname{LPF}(N),N/\operatorname{LPF}(N)\bigr),\\
\sigma(N)\longleftarrow\bigl(\Omega(N),\omega(N),\lambda(N)\bigr),\\
\operatorname{PrimeEX}_p(N)=(Q,r,eQ,er),\\
N=p^2eQ+p\,er+r,\\
S(n,k)=\binom{n-1}{k-1},\quad
A(n,k)=\binom{n+k-2}{k-1},\\
C(n,\lambda)=\binom{n-1}{d-1}\frac{d!}{\prod_jm_j!},\\
\mathcal R_M=\bigsqcup_{a,b}\mathcal R_{a,b}(M),\\
L_R+U_R=2M,\quad L_RU_R=M^2-R^2.
\end{gathered}
}
\]

The combined definitions make it possible to describe integers and complementary pairs by canonical factors, exact prime multiplicity, named species, terminal GPF roots, magnitude restrictions, native modular phase, and bounded physical position—all with explicit domain conventions.
