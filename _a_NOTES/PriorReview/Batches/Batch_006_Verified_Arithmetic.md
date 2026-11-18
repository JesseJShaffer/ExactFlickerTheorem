# Batch 006 — Verified Arithmetic and Theorem Records

**Project:** 5UP / MUR — ProjectReview  
**Batch:** 006 of 057  
**Source dates:** 2026-09-15–2026-09-16  
**Source population:** 12 assigned Markdown documents, 71,881 inventory bytes  
**Method:** Explicit domains, quantified assertions, exact algebraic derivations, source-reported finite validation, and source-linked theorem statements.

## 1. Exact source register

Every citation `SNN` below refers to the filename and exact Google Drive item shown here.

- **S01** [Lean_q0_Core_Reduction_Fixed_Extremal_2026-09-15__lib-d608ef21.md](https://drive.google.com/file/d/1g6rtdSTVAXZPKVzb5s2tRU3LxCyLu16f/view)
- **S02** [Lean_Full_Oriented_Canonical_Dual_2026-09-15__lib-2513dc12.md](https://drive.google.com/file/d/1ubteS_BDEErgWHNYUxsgVePlHQp6Jk3h/view)
- **S03** [Lean_Full_Oriented_Dual_Graph_2026-09-15__lib-1db31dd6.md](https://drive.google.com/file/d/1o8RdMqxPT7HMEM6ui5J37n2OlKOZV0wK/view)
- **S04** [5UP_MUR_Current_Conversation_Archive_2026-09-15_UPDATED(1)__lib-6420ea6c.md](https://drive.google.com/file/d/1OKXxFmxNIgkWLfReEiGeq1O6drCGcOuM/view)
- **S05** [Lean_Diagonal_Anchor_Coverage_2026-09-16__lib-64b913ab.md](https://drive.google.com/file/d/1WEDo4Ey2qw2zBA8furvN-QQUVmaYzMVc/view)
- **S06** [2026-09-16__README__lib-6ea43114.md](https://drive.google.com/file/d/1x7yvbyp6W3GKIcZtKer2L-Q0prbBlqbl/view)
- **S07** [2026-09-16__RUN_FIRST_CELL_ANCHOR_V2__lib-e2d6ba51.md](https://drive.google.com/file/d/1lW7JEu8tvhfb5iDfpbU3L2ifcpylAN13/view)
- **S08** [First_Cell_Anchor_E10_Run_Review_2026-09-16__lib-37e37fc9.md](https://drive.google.com/file/d/1oWS7k1fO2m5ZKUkU4CmG7kKfJo7kqXN7/view)
- **S09** [Prime_Gap_LPF_and_Prime_Source_Cross_Audit_2026-09-16__lib-6814f7d5.md](https://drive.google.com/file/d/1CGbVhmz99NYjyfRidEDcdcQVeptaunJW/view)
- **S10** [2026-09-16__RUN_OUTER_PRIME_SHELL_V1__lib-1b643da7.md](https://drive.google.com/file/d/184urHrjRz1ne1v_6fkPhJvur0Pu6CUQJ/view)
- **S11** [Complementary_Procession_and_New_Data_Rigor_Review_2026-09-16__lib-353a4095.md](https://drive.google.com/file/d/1vU75HbIwU3zFS0JT5T82VbSazIxP4bgN/view)
- **S12** [2026-09-16__COUNTERCASE_OBSTRUCTION_FORMALIZATION__lib-e171e3d5.md](https://drive.google.com/file/d/1cxrijUvSKxBmqqzeifI19-eyacyrPfNs/view)

## 2. Variable dictionaries and domain separation

### 2.1 Fixed-target and oriented-prime-source namespace

| Symbol | Definition, type, and range |
|---|---|
| \(E\) | A fixed even target, generally \(E=2M\ge10\) |
| \(M\) | The positive integer midpoint \(E/2\) |
| \(P\) | An **odd prime source** for the fixed target: \(3\le P\le E-3\) in the full oriented domain; some earlier experiments use \(P\le M\) |
| \(Q\) or \(Z\) | The reflected complement \(Q=Z=E-P\); for a strict lower-half source \(P<M\), \(Z>M\) |
| \(r\) | An odd prime divisor or least-prime-factor owner of \(Q\), when explicitly specified |
| \(A\) | The entire power \(r^\alpha\), with exponent \(\alpha\ge1\), removed from a single-active-owner composite complement; **\(A\) is a positive integer owner power**, rather than the prime itself |
| \(S\) | Terminal prime in \(Q=A S\), where \(S>\sqrt E\) in the specified non-prime-power M1 classification |
| \(T\) | Translated even target \(T=P+S\), with \(T<E\) |
| \(q_0\) | Smallest prime partner in the **canonical representation of \(T\)**; its partner is \(H=T-q_0\) |
| \(H\) | Large canonical prime partner of \(T\), with \(H\ge q_0\) |
| M1 | Composite complements with exactly one **distinct active odd prime owner**, counted relative to the declared cutoff; non-prime-power M1 here has \(Q=A S\) |
| GOOD | A prime source \(P\) for which \(E-P\) is prime |
| MULTI | A prime source whose composite complement has multiple distinct active prime owners |
| PRIME_POWER | A source whose complement is a prime power |
| STRICT | A canonical translated pair with \(q_0<H\), equivalently the translated target has an unequal-prime pair |

The M1 notation is local to the prime-source decomposition. An M1 edge and the canonical pair \(q_0+H=T\) refer to **two distinct even targets**, \(E\) and \(T\).

### 2.2 Consecutive-prime anchor and first-cell namespace

| Symbol | Definition |
|---|---|
| \(p<q\) | **Consecutive primes**, usually both odd and \(p\ge5\). This \(p\) is an anchor and is distinct from the fixed-target prime source \(P\) |
| \(g=q-p\) | Consecutive-prime gap, an even positive integer when \(p,q\) are odd |
| \(h\) | Even anchor displacement with \(0\le h<2g\), so the target is \(E_h=2p+h\) |
| \(a\) | Retained prime summand of \(E_h\), with \(3\le a\le p\) for odd-prime bridge calculations |
| \(b\) | Reflected summand \(b=E_h-a\) |
| \(W_p(x)\) | Quotient \(\lfloor x/p\rfloor\) |
| \(V_p(x)\) | Remainder \(x\bmod p\), satisfying \(0\le V_p(x)<p\) |
| \(L(p)\) | Greatest **even** consecutive-coverage displacement from \(2p\), where defined; a verified coverage span \(L_0\) provides \(L(p)\ge L_0\) |
| \(K_{\min}(E_h)\) | Minimum witness radius for a **single target \(E_h\)** in the specified radius convention |

The fixed-target symbols \(E,P\) and moving-anchor symbols \(E_h,p,q\) belong to separate parameter families. Prime \(q\) in the anchor namespace is a consecutive prime; \(q_0\) in the M1 namespace is a canonical small prime partner.

### 2.3 Complementary procession and incidence namespace

For a fixed \(E=2M\ge10\), define
\[
\mathcal C_E=\{P\in\mathbb N: \operatorname{Prime}(P),\ 3\le P<M\},
\qquad
Z_E(P)=E-P.
\]
Let
\[
\mathcal R_E=\{r:\operatorname{Prime}(r),\ r\text{ odd},\
 r\le \lfloor\sqrt{E-3}\rfloor\}.
\]
For \(r\in\mathcal R_E\), write
\[
\mathcal A_r(E)=\{P\in\mathcal C_E:r\mid Z_E(P)\}.
\]
The following counts refer to **this complementary domain**:
\[
K_E=|\mathcal C_E|,\quad
U_E=\left|\bigcup_{r\in\mathcal R_E}\mathcal A_r(E)\right|,
\quad G_E=K_E-U_E.
\]
The diagonal indicator \(D_E=1\) when \(M\) is prime, and \(D_E=0\) otherwise.

For each \(P\in\mathcal C_E\), let
\[
m_E(P)=|\{r\in\mathcal R_E:r\mid Z_E(P)\}|,
\quad B_E=|\{P:m_E(P)\ge1\}|.
\]
Write \(H_j(E)=|\{P:m_E(P)=j\}|\), and define the intersection moments
\[
S_j(E)=\sum_{P\in\mathcal C_E}\binom{m_E(P)}j.
\]
Here \(H_j\) means a **multiplicity histogram**, while \(H\) without a subscript means the **large canonical prime partner**. Similarly, \(S_j(E)\) denotes an incidence moment, while \(S\) in the M1 namespace denotes the **terminal prime**.

Source-run counts below retain their original domains and experimental protocols.

---

## 3. Canonical M1 translation and dual reductions

### PR-006-001 — Non-prime-power M1 translation identities

**Classification:** Universal exact arithmetic, conditional on the stated M1 factorization.

**Statement and hypotheses.** Let \(E\ge10\) be even, \(P\) an odd prime with \(3\le P\le E-3\), and suppose
\[
E-P=A S,\quad A=r^\alpha\ge3,\quad r\text{ odd prime},\
\alpha\ge1,\quad S\text{ prime},\quad S>\sqrt E.
\]
Set \(T=P+S\). Then
\[
\boxed{E-T=(A-1)S},\qquad \boxed{T<E},\qquad
\boxed{T\text{ is even}},\qquad \boxed{2S\mid(E-T)}.
\]

**Derivation.** Substitution gives \(E-T=P+AS-P-S=(A-1)S\). The owner power \(A\) is odd, so \(A-1\) is even. Both \(P,S\) are odd primes; hence \(T\) is even. Since \(A\ge3\), \(T<E\).

**Scope:** Every fixed even \(E\) and qualifying non-prime-power M1 edge.  
**Source:** S01–S04.

### PR-006-002 — Terminal-source localization and lower-half translated-target bound

**Classification:** Universal exact conditional inequalities.

**Statement and hypotheses.** Let \(E\ge10\) be even, let \(P\) be an odd prime, and suppose
\[
E-P=A S,\quad A=r^\alpha\ge3,\quad S\text{ prime},\quad S>\sqrt E.
\]
For \(T=P+S\), one has
\[
\boxed{S<(E/3)},\qquad
\boxed{E-T=(A-1)S\ge2S}.
\]
With the **additional lower-half condition** \(3\le P<M=E/2\),
\[
\boxed{T<\frac{2E}{3}}.
\]

**Proof.** Since \(AS=E-P<E\) and \(A\ge3\), one has \(S<E/A\le E/3\).
Also \((A-1)S\ge2S\). In the lower-half branch,
\[
AS=E-P>E/2,\qquad
(A-1)S=\frac{A-1}{A}(E-P)\ge\frac23(E-P)>\frac E3,
\]
hence \(T=E-(A-1)S<2E/3\).

**Scope:** The first two inequalities hold on the full qualifying oriented M1 domain; the last uses \(P<E/2\).  
**Sources:** S01, S02, S04; lower-half M1 characterization in the preceding batch.

### PR-006-003 — Global injectivity of fixed-\(E\) translated targets

**Classification:** Universal exact conditional injection.

For two qualifying M1 edges \((P_1,A_1,S_1)\), \((P_2,A_2,S_2)\) at the **same** target \(E\), where \(S_i\) are primes exceeding \(\sqrt E\), define \(T_i=P_i+S_i\). Then
\[
\boxed{T_1=T_2\Longrightarrow S_1=S_2\ \text{and }P_1=P_2}.
\]

**Proof.** Equality of targets yields
\[
D:=E-T_1=(A_1-1)S_1=(A_2-1)S_2.
\]
Here \(0<D<E\). Both prime \(S_1,S_2\) divide \(D\). If distinct, their product exceeds \(E\), whereas any positive divisor product from two distinct primes dividing \(D\) is at most \(D\). Thus \(S_1=S_2\), then \(P_i=T_i-S_i\) gives \(P_1=P_2\).

**Scope:** The full oriented qualifying M1 source domain, with target \(E\) fixed.  
**Sources:** S02–S04.

### PR-006-004 — Canonical prime-partner ordering

**Classification:** Universal exact conditional order relation.

Let a translated target \(T=P+S\) have a canonical prime pair \(T=q_0+H\), where \(q_0\) is the least prime that occurs as a summand of \(T\) and \(H=T-q_0\). Then
\[
\boxed{q_0\le\min(P,S)},\qquad
\boxed{H\ge\max(P,S)}.
\]

**Proof.** \(P\) and \(S\) are both prime summands of \(T\). Hence the minimum eligible prime partner satisfies \(q_0\le P,S\). Subtracting from \(T\) gives \(H\ge T-\min(P,S)=\max(P,S)\).

**Scope:** Every represented even \(T\) with the indicated canonical pair.  
**Sources:** S01–S04.

### PR-006-005 — Canonical displacement and fixed points

**Classification:** Universal exact conditional equivalences.

Under PR-006-004,
\[
\boxed{H-P=S-q_0\ge0},
\]
and
\[
\boxed{H=P\iff q_0=S},\qquad
\boxed{q_0=P\iff H=S}.
\]

**Proof.** From \(H+q_0=P+S\), rearrange. Each equality follows by cancellation.

**Scope:** Each fixed-\(E\) qualifying M1 edge and its canonical translated target.  
**Sources:** S01–S04.

### PR-006-006 — Source membership of canonical translated endpoints

**Classification:** Universal exact conditional embedding.

Suppose \(P,S\) are odd primes, \(E-P=AS\) with \(A\ge3\), and \(T=P+S=q_0+H<E\), where \(q_0,H\) are prime. Then
\[
\boxed{3\le q_0\le E-3},\qquad
\boxed{3\le H\le E-3}.
\]

**Proof.** Both canonical summands are odd primes, hence each is at least 3. Because their sum \(T<E\), each is at most \(T-3<E-3\), and therefore at most \(E-3\) as an integer.

**Scope:** Full oriented fixed-\(E\) prime-source domain.  
**Sources:** S02–S04.

### PR-006-007 — Two monotone canonical branches

**Classification:** Universal exact conditional monotonicity.

Define the canonical **small** output \(F_{\downarrow}(P)=q_0\) and **large** output \(F_{\uparrow}(P)=H\) for an M1 source satisfying PR-006-004. Then
\[
\boxed{F_{\downarrow}(P)\le P},\qquad
\boxed{F_{\uparrow}(P)\ge P}.
\]
An edge with \(F_{\downarrow}(P)\ne P\) is strictly decreasing; an edge with \(F_{\uparrow}(P)\ne P\) is strictly increasing.

**Proof.** Apply PR-006-004.

**Scope:** All qualifying M1 vertices; iterated edges have the additional hypothesis that each destination is also an M1 vertex.  
**Sources:** S01–S04.

### PR-006-008 — Finite strict small-branch termination

**Classification:** Universal finite-set theorem under strict-descent hypotheses.

For a fixed \(E\), let \(V\subseteq\{3,\ldots,E-3\}\) be a finite set of prime-source vertices. If every mapped continuation \(P\mapsto q_0\in V\) obeys \(q_0<P\), then each continuation chain terminates in at most \(|V|-1\) edges, and every terminal vertex has no continuing strict-small edge in \(V\).

**Proof.** A strictly descending finite sequence of distinct members of \(V\) contains at most \(|V|\) vertices.

**Scope:** Finite oriented prime-source subgraphs with strictly descending small-partner transitions.  
**Sources:** S01–S04.

### PR-006-009 — Finite strict large-branch termination

**Classification:** Universal finite-set theorem under strict-ascent hypotheses.

For a fixed \(E\) and finite prime-source vertex set \(V\), every chain consisting solely of strict \(P\mapsto H>P\) transitions inside \(V\) terminates within at most \(|V|-1\) transitions.

**Proof.** A strictly increasing sequence in a finite totally ordered set has pairwise distinct vertices.

**Scope:** Finite oriented M1 subgraphs with strictly increasing large-partner transitions.  
**Sources:** S02–S04.

### PR-006-010 — Strict canonical-pair fixed-point separation

**Classification:** Universal exact conditional property.

Assume the canonical translated pair is **strict**: \(q_0<H\). Then
\[
\boxed{(q_0=P)\lor(H=P)\ \text{may occur, and both equalities occur in disjoint cases}.}
\]
Equivalently, at least one canonical output differs from \(P\).

**Proof.** If \(q_0=P=H\), then \(q_0=H\), contradicting \(q_0<H\).

**Scope:** Non-diagonal translated prime pairs.  
**Sources:** S03, S04 and the corrected domain in S05.

### PR-006-011 — Strict dual-M1 graph transitions

**Classification:** Exact conditional finite-graph construction.

Fix even \(E\). Vertices are qualifying **non-diagonal** M1 sources \(P\). A directed edge joins \(P\) to \(q_0\) when \(q_0\ne P\) and \(q_0\) is M1, and joins \(P\) to \(H\) when \(H\ne P\) and \(H\) is M1. Every such edge has a prime-source endpoint in \([3,E-3]\). The \(q_0\) edges are strictly decreasing and the \(H\) edges strictly increasing.

**Proof.** PR-006-006–PR-006-010.

**Scope:** Finite directed graph for a single even target \(E\), with canonical strict pairs.  
**Sources:** S03–S05.

### PR-006-012 — Directed acyclicity supplies a terminal-class reduction

**Classification:** General conditional finite-digraph theorem.

Let \(V\) be a finite set of non-diagonal M1 sources at one fixed \(E\). Assume (i) every vertex in \(V\) has at least one canonical non-self output; (ii) every such output belongs to \(V\) or to a designated terminal class; (iii) the induced strict dual graph on \(V\) is acyclic. Then every vertex in \(V\) has a finite directed continuation ending in a terminal class.

**Proof.** Follow a directed output from each vertex. If no terminal class were reached, the finite graph would contain an infinite walk in \(V\), which would repeat a vertex and form a directed cycle.

**Scope:** Any fixed target and its finite strict dual-M1 graph satisfying the displayed graph hypotheses.  
**Sources:** S03, S04; diagonal partition from S05.

### PR-006-013 — Diagonal M1 collision and the diagonal prime pair

**Classification:** Universal exact conditional arithmetic.

**Statement and hypotheses.** Suppose an M1 complement satisfies
\[
E-P=A S,\quad A=r^\alpha\ge3,\quad S>\sqrt E,
\]
and \(S=P\). Then
\[
\boxed{E=(A+1)P},\qquad
\boxed{T=P+S=2P},\qquad
\boxed{P^2>E},\qquad
\boxed{A+1<P}.
\]
The translated target \(T=2P\) has the **diagonal prime representation** \((P,P)\). The September 16 source defines \((P,P)\) as the designated collision representation.

**Proof.** Substitution gives \(E=(A+1)P\) and \(T=2P\). Since \(S=P>\sqrt E\), \(P^2>E=(A+1)P\); division by \(P>0\) yields \(P>A+1\). The diagonal pair is prime because \(P\) is prime.

**Scope:** Every diagonal M1 instance, using the source's explicit \((P,P)\) collision override.  
**Source:** S05.

### PR-006-014 — Complete fixed-target Goldbach witness count in oriented coordinates

**Classification:** Universal exact arithmetic correspondence.

For fixed even \(E=2M\), define the full oriented odd prime-source set
\[
\mathcal O_E=\{P:\operatorname{Prime}(P),\ 3\le P\le E-3\}.
\]
Let \(G_{\rm ori}(E)=|\{P\in\mathcal O_E:\operatorname{Prime}(E-P)\}|\). Let \(G_{\rm strict}(E)\) count unordered unequal-prime pairs, and \(D_E=\mathbf 1_{\operatorname{Prime}(M)}\). Then
\[
\boxed{G_{\rm ori}(E)=2G_{\rm strict}(E)+D_E.}
\]

**Proof.** Reflection \(P\mapsto E-P\) pairs the two orientations of each unequal-prime representation. The single equal-prime representation \(M+M\) supplies one fixed point when \(M\) is prime.

**Scope:** Every even \(E\ge10\).  
**Sources:** S02, S05, S11, S12.

## 4. Prime-anchor geometry, diagonal and finite bridge

### PR-006-015 — First modular cell and zero spine

**Classification:** Universal Euclidean division identity.

For integers \(p\ge2\), \(0\le t<p\), and
\(W_p(x)=\lfloor x/p\rfloor\), \(V_p(x)=x\bmod p\),
\[
\boxed{(W_p(p+t),V_p(p+t))=(1,t)},\qquad
\boxed{(W_p(2p),V_p(2p))=(2,0)}.
\]

**Proof.** Divide \(p+t\) and \(2p\) by \(p\). The remainders are \(t\) and \(0\), respectively.

**Scope:** Every integer modulus \(p\ge2\).  
**Sources:** S05–S08.

### PR-006-016 — Strict first-cell residual ramp

**Classification:** Universal exact arithmetic.

For \(p\ge2\) and integers \(0\le t_1<t_2<p\),
\[
\boxed{V_p(p+t_1)=t_1<t_2=V_p(p+t_2).}
\]

**Proof.** PR-006-015.

**Scope:** Every modulus \(p\ge2\) and ordered integer offsets inside the first cell.  
**Sources:** S05–S08.

### PR-006-017 — Next-prime gap as the first-cell residual

**Classification:** General exact arithmetic using the standard Bertrand bound.

If \(p\ge3\) and \(q\) is its next prime, then
\[
p<q<2p,\qquad
\boxed{V_p(q)=q-p},\qquad
\boxed{2(q-p)-2=2V_p(q)-2}.
\]

**Proof.** Bertrand's theorem supplies \(q<2p\); write \(q=p+(q-p)\) and apply PR-006-015.

**Scope:** Every odd prime anchor \(p\ge3\) and its next prime \(q\).  
**Sources:** S05, S08.

### PR-006-018 — Exact first-cell anchor Goldbach pair

**Classification:** Universal prime arithmetic.

For every prime \(p\),
\[
\boxed{2p=p+p}.
\]

**Scope:** Every prime \(p\), with the anchor target \(E=2p\).  
**Sources:** S05–S08.

### PR-006-019 — Consecutive-prime anchor coverage predicate

**Classification:** Exact quantified definition and monotonicity.

Let \(p<q\) be consecutive odd primes, and let \(L\ge0\) be an **even integer**. Define \(\operatorname{Cov}(p,L)\) by
\[
\forall h\in2\mathbb Z,\quad 0\le h\le L
\Longrightarrow
\exists\,a,b\ {\rm prime}:\ 3\le a\le p,\ a+b=2p+h.
\]

If \(L_1,L_2\) are even integers with \(0\le L_1\le L_2\), then
\[
\boxed{\operatorname{Cov}(p,L_2)\Longrightarrow\operatorname{Cov}(p,L_1)}.
\]

**Proof.** The quantified displacement range for \(L_1\) is contained in that for \(L_2\).

**Scope:** Consecutive odd-prime anchors; source definitions S05 and S08.  
**Sources:** S05–S08.

### PR-006-020 — Exact consecutive-prime bridge interval

**Classification:** General conditional interval theorem.

Let \(p<q\) be consecutive odd primes and \(g=q-p\). Assume
\[
\operatorname{Cov}(p,2g-2).
\]
Then every even integer \(E_h\) in
\[
\boxed{2p\le E_h<2q}
\]
has a prime representation \(E_h=a+b\) with \(3\le a\le p\).

**Proof.** Every even \(E_h\in[2p,2q)\) has a unique even displacement \(h=E_h-2p\) satisfying \(0\le h\le2g-2\). Apply the coverage assumption.

**Scope:** A single consecutive-prime anchor interval.  
**Sources:** S05, S08, S09.

### PR-006-021 — Universal anchored-interval cover implies Goldbach

**Classification:** General conditional theorem with explicit prime-anchor quantifiers.

Assume that **for every prime \(p\ge3\)** with next prime \(q\),
\[
\operatorname{Cov}(p,2(q-p)-2).
\]
Then every even integer \(E\ge6\) has a representation as a sum of two primes. Together with \(4=2+2\), every even integer \(E\ge4\) has such a representation.

**Proof.** The intervals \([2p,2q)\) cover every even integer \(E\ge6\), as consecutive-prime anchors grow unboundedly and adjacent intervals touch. Apply PR-006-020 in the interval containing \(E\), with the initial \(p=3\) anchor giving \(6=3+3\).

**Scope:** All even \(E\ge4\), conditional on the displayed coverage hypothesis for every prime \(p\ge3\).  
**Sources:** S05, S08, S09.

### PR-006-022 — Exact diagonal prime anchors across consecutive primes

**Classification:** Universal arithmetic.

For consecutive odd primes \(p<q\), put \(g=q-p\) and \(E_h=2p+h\). Then three even target representations are
\[
\boxed{E_0=p+p},\quad
\boxed{E_g=p+q},\quad
\boxed{E_{2g}=q+q}.
\]

**Proof.** Substitute \(h=0,g,2g\); \(g\) is even since \(p,q\) are odd.

**Scope:** Every consecutive odd-prime pair.  
**Source:** S09.

### PR-006-023 — Interior record-gap composite partners

**Classification:** Universal exact conditional obstruction geometry.

For consecutive odd primes \(p<q\), set \(g=q-p\).
If \(0<h<g\), then
\[
\boxed{p+h\ \text{is composite}}
\]
because \(p<p+h<q\).
If \(g<h<2g\), then
\[
\boxed{p+h-g\ \text{is composite}}
\]
because \(p<p+h-g<q\).

**Scope:** Integer displacements with the displayed strict inequalities, including the even displacements relevant to Goldbach.  
**Source:** S09.

### PR-006-024 — Complete proper-owner horizon for prime-anchor extension

**Classification:** Universal exact arithmetic under an explicit retained-source domain.

Let \(p<q\) be consecutive odd primes, \(p\ge5\), and \(0<h<2(q-p)\) even. Let \(a\) be an **odd prime** with \(3\le a\le p\), \(E_h=2p+h\), and \(b=E_h-a\). Then
\[
\boxed{p<b<2q},\qquad
\boxed{b<p^2}.
\]
If \(b\) is composite, its least prime factor \(r=\operatorname{LPF}(b)\) satisfies
\[
\boxed{3\le r\le\sqrt b<\sqrt{2q}<p}.
\]
Equivalently, composite \(b\) has an odd prime owner
\[
\boxed{r<\sqrt{2q}\quad\text{with}\quad a\equiv E_h\pmod r}.
\]

**Proof.** Since \(h\ge2\) and \(a\le p\), \(b\ge p+h>p\). Since \(h\le2(q-p)-2\) and \(a\ge3\), \(b\le2q-5<2q\). Bertrand gives \(q<2p\), so \(2q<4p<p^2\) for \(p\ge5\). The composite least-prime-factor bound gives \(r\le\sqrt b\). As \(E_h\) is even and \(a\) odd, \(b\) is odd, hence \(r\ge3\). Divisibility of \(b=E_h-a\) is the displayed congruence.

**Scope:** Every odd consecutive-prime pair with \(p\ge5\), every interior even bridge displacement and every retained odd prime source \(a\le p\).  
**Sources:** S05, S08, S09.

### PR-006-025 — Active-prime modular signature is a complete extension classifier

**Classification:** Universal exact conditional equivalence.

Under the hypotheses of PR-006-024,
\[
\boxed{
\operatorname{Prime}(b)
\iff
\forall r\le p,\ \operatorname{Prime}(r)\Longrightarrow r\nmid b
\iff
\forall r\le p,\ \operatorname{Prime}(r)\Longrightarrow
a\not\equiv E_h\pmod r.
}
\]

**Proof.** The integer \(b\) satisfies \(p<b<p^2\). Every composite \(b\) has a prime divisor \(r< p\), while a prime \(b>p\) is divisible by no prime \(r\le p\). The equivalence between divisibility and congruence follows from \(b=E_h-a\).

**Scope:** Every retained odd source in the bridge range.  
**Sources:** S05, S08, S09.

### PR-006-026 — Exact coverage span and next-anchor reach

**Classification:** Universal arithmetic of finite even progressions.

For consecutive odd primes \(p<q\), the interval \([2p,2q)\) contains exactly
\[
\boxed{q-p=g}
\]
even targets, and its maximum even displacement from \(2p\) is
\[
\boxed{2g-2}.
\]

**Proof.** The even targets have displacements \(h=0,2,\dots,2g-2\).

**Scope:** All consecutive odd primes \(p<q\).  
**Sources:** S05, S08.

### PR-006-027 — Finite first-cell anchor sweep through ten million

**Classification:** Source-reported finite exhaustive computational validation.

The `first-cell-anchor-E10-v2` run in S08 records:
\[
\boxed{348{,}511\text{ prime anchors }5\le p\le5{,}000{,}000},
\]
\[
\boxed{348{,}511\text{ passing consecutive-prime bridge intervals}},
\]
and \(0\) failure, unresolved, identity-failure, and M1-diagonal-collision rows. The checked interval contains
\[
\boxed{5{,}000{,}006\text{ even targets from }10\text{ through }10{,}000{,}020}.
\]
For the largest observed consecutive-prime gap, \(p=4{,}652{,}353\), \(q=4{,}652{,}507\), the required bridge displacement was \(306\), and the recorded certified lower span was \(306\).

**Finite verification:** S08 states that the coverage ledger was checked against its manifest, first-cell residuals, zero spines, required spans, and recorded lower bounds, with zero mismatches.

**Scope:** Exactly the prime anchors and even targets stated in the run record.  
**Sources:** S06–S08.

## 5. Complementary prime layers and proper-owner incidence

### PR-006-028 — Strict complementary prime-layer geometry

**Classification:** Universal arithmetic and reflection bijection.

For even \(E=2M\ge10\), every \(P\in\mathcal C_E\) has a reflected complement \(Z=E-P\) satisfying
\[
\boxed{M<Z\le E-3},\qquad \boxed{Z\text{ odd}}.
\]
Each \(P\) specifies one unordered off-diagonal Goldbach candidate \(\{P,Z\}\); every off-diagonal odd-prime Goldbach pair has exactly one lower prime \(P<M\).

**Proof.** \(P<M\) gives \(Z=2M-P>M\), while \(P\ge3\) gives \(Z\le E-3\). Oddness follows because \(E\) is even and \(P\) odd. Sorting the two summands gives a unique lower member.

**Scope:** Every even \(E\ge10\).  
**Sources:** S11, S12.

### PR-006-029 — Complete strict-complement owner bound

**Classification:** Universal exact arithmetic equivalence.

For \(P\in\mathcal C_E\),
\[
\boxed{
Z_E(P)\text{ composite}
\iff
\exists\,r\in\mathcal R_E:\ r\mid Z_E(P)
}.
\]
In addition, every such incidence has a proper owner \(r<Z_E(P)\).

**Proof.** A composite \(Z\) has an odd prime factor \(r\le\sqrt Z\le\sqrt{E-3}\). Conversely, \(r\le\sqrt{E-3}<M<Z\) for \(E=2M\ge10\), so a prime divisor \(r\) is proper.

**Scope:** Every strict complementary prime layer.  
**Source:** S12.

### PR-006-030 — Prime-modular incidence and fixed-target slice

**Classification:** Universal exact modular equivalence.

For every \(P\in\mathcal C_E\) and \(r\in\mathcal R_E\),
\[
\boxed{r\mid Z_E(P)\iff P\equiv E\pmod r}.
\]

**Proof.** \(r\mid(E-P)\) is equivalent to \(E-P\equiv0\pmod r\).

**Scope:** Every fixed even target \(E\ge10\) and each active owner \(r\in\mathcal R_E\).  
**Sources:** S11, S12.

### PR-006-031 — Proper composite owner / prime-complement partition

**Classification:** Universal exact finite-set identity.

Using \(\mathcal A_r(E)\), \(K_E\), \(U_E\), and \(G_E\) as defined in §2.3:
\[
\boxed{
\mathcal C_E=
\{P:\operatorname{Prime}(E-P)\}
\ \sqcup\
\bigcup_{r\in\mathcal R_E}\mathcal A_r(E)
},
\]
and therefore
\[
\boxed{G_E+U_E=K_E}.
\]

**Proof.** PR-006-029 classifies precisely the composite complements, and positive integers \(Z_E(P)>M\ge5\) have prime/composite partition.

**Scope:** Every even \(E\ge10\).  
**Sources:** S11, S12.

### PR-006-032 — Total odd-prime Goldbach representations

**Classification:** Universal exact counting identity.

Let \(N_E\) be the number of unordered representations of \(E=2M\ge10\) as two **odd primes**. Then
\[
\boxed{N_E=G_E+D_E}.
\]

**Proof.** Strict off-diagonal representations correspond bijectively to the prime-complement subset of \(\mathcal C_E\). The midpoint pair \(M+M\) contributes exactly when \(M\) is prime.

**Scope:** Every even \(E\ge10\).  
**Sources:** S11, S12.

### PR-006-033 — Exact fixed-target obstruction-cover equivalence

**Classification:** Universal exact logical equivalence.

For even \(E\ge10\), using the counts in §2.3:
\[
\boxed{
E\text{ has an odd-prime Goldbach representation}
\iff
D_E+K_E-U_E\ge1
}.
\]
Equivalently,
\[
\boxed{N_E=D_E+K_E-U_E}.
\]

**Proof.** Substitute PR-006-031 into PR-006-032.

**Scope:** Every even \(E\ge10\).  
**Source:** S12.

### PR-006-034 — Forward-shadow and fixed-target incidence transposition

**Classification:** Universal exact conditional congruence equivalence.

For fixed odd primes \(P,r\) and even \(E>2P\) with \(P\in\mathcal C_E\), suppose \(r\in\mathcal R_E\). Define the forward shadow
\[
\mathrm{Sh}(P,r)=
\{E\text{ even}: E>2P,\ E\equiv P+r\pmod{2r},\ (E-P)/r\ge3\}.
\]
Then
\[
\boxed{E\in\mathrm{Sh}(P,r)\iff P\in\mathcal A_r(E)}.
\]

**Proof.** Since \(E-P\) and \(r\) are odd, \(r\mid(E-P)\) is equivalent to \(E-P\) being an **odd multiple** of \(r\), which is \(E-P\equiv r\pmod{2r}\). Properness and \(E-P>M>r\) ensure the multiplier is an odd integer at least \(3\).

**Scope:** The displayed \(E,P,r\) domain, with active owner membership \(r\in\mathcal R_E\).  
**Source:** S12.

### PR-006-035 — Exact prime-owner intersection class

**Classification:** Universal exact CRT identity.

For a finite nonempty set \(J\subseteq\mathcal R_E\) of distinct prime owners, let
\[
d_J=\prod_{r\in J}r.
\]
Then
\[
\boxed{
\bigcap_{r\in J}\mathcal A_r(E)
=
\{P\in\mathcal C_E:P\equiv E\pmod{d_J}\}.
}
\]

**Proof.** Divisibility by all distinct primes \(r\in J\) is equivalent to divisibility by their product \(d_J\), and \(r\mid(E-P)\) holds precisely when \(P\equiv E\pmod r\).

**Scope:** Every finite nonempty set of distinct active prime owners.  
**Source:** S12.

### PR-006-036 — Coalesced owner capacity

**Classification:** Universal exact conditional classification.

Let \(r\in\mathcal R_E\) be prime with \(r\mid E\). Then
\[
\boxed{\mathcal A_r(E)=\{r\}},\qquad
\boxed{|\mathcal A_r(E)|=1}.
\]

**Proof.** If \(P\in\mathcal A_r(E)\), then \(r\mid(E-P)\) and \(r\mid E\) give \(r\mid P\); since \(P\) is prime, \(P=r\). The active condition \(r\le\sqrt{E-3}<M\) makes \(P=r\) a strict layer, and \(r\mid(E-r)\) supplies membership.

**Scope:** Every active prime owner \(r\) dividing the fixed even target \(E\).  
**Sources:** S11, S12.

### PR-006-037 — Intersections containing two distinct coalesced owners

**Classification:** Universal exact obstruction intersection.

For any set \(J\subseteq\mathcal R_E\) containing distinct primes \(r_1,r_2\) with \(r_1\mid E\) and \(r_2\mid E\),
\[
\boxed{\bigcap_{r\in J}\mathcal A_r(E)=\varnothing.}
\]

**Proof.** A prime source in the intersection would equal \(r_1\) and \(r_2\) by PR-006-036.

**Scope:** Every such owner set.  
**Source:** S12.

### PR-006-038 — Single-coalesced-prime intersection criterion

**Classification:** Universal exact conditional set classification.

Let \(J\subseteq\mathcal R_E\) and suppose \(r\in J\) satisfies \(r\mid E\). Then
\[
\boxed{
\bigcap_{t\in J}\mathcal A_t(E)
=
\begin{cases}
\{r\},& d_J\mid(E-r),\\
\varnothing,&d_J\nmid(E-r).
\end{cases}
}
\]

**Proof.** PR-006-036 forces every source in the intersection to be \(r\). PR-006-035 reduces its membership to the displayed product-divisibility test.

**Scope:** Every active owner set containing a target-dividing owner \(r\).  
**Source:** S12.

### PR-006-039 — Complete prime-source multiplicity/overlap identity

**Classification:** Universal exact finite-count identity.

Let \(m_E(P)\) count distinct active owners of each \(P\in\mathcal C_E\), and define
\[
I_E=\sum_{P\in\mathcal C_E}m_E(P),\qquad
\mathrm{Prior}_E=\sum_{P\in\mathcal C_E}\max(m_E(P)-1,0).
\]
Then
\[
\boxed{K_E+\mathrm{Prior}_E=I_E+G_E}.
\]

**Proof.** For every integer \(m\ge0\),
\[
1+\max(m-1,0)=m+\mathbf1_{m=0}.
\]
Summing over all source layers yields the identity.

**Scope:** Every fixed even \(E\ge10\).  
**Sources:** S09, S11, S12.

### PR-006-040 — Exact Bonferroni odd-truncation identity

**Classification:** Universal exact finite combinatorial identity.

Using the multiplicity histogram \(H_m(E)\) and moments \(S_j(E)\) of §2.3, for each **odd positive** integer \(t\) define
\[
T_t(E)=\sum_{j=1}^{t}(-1)^{j+1}S_j(E).
\]
Then
\[
\boxed{
T_t(E)=B_E+\Delta_t(E),\qquad
\Delta_t(E)=\sum_{m\ge1}H_m(E)\binom{m-1}{t}\ge0.
}
\]
Here \(\binom{m-1}t=0\) for \(t>m-1\).

**Proof.** For \(m\ge1\), the alternating binomial identity gives
\[
\sum_{j=1}^{t}(-1)^{j+1}\binom mj
=1+\binom{m-1}{t}
\]
when \(t\) is odd. Sum with weights \(H_m(E)\). The case \(m=0\) contributes zero.

**Scope:** Every finite source population and every odd truncation order \(t\ge1\).  
**Sources:** S10–S12.

### PR-006-041 — Certified positive strict-pair lower bound

**Classification:** Universal exact conditional inequality.

For any fixed even \(E\ge10\) and odd order \(t\),
\[
\boxed{
K_E-T_t(E)=G_E-\Delta_t(E)\le G_E.
}
\]
In particular,
\[
\boxed{K_E>T_t(E)\Longrightarrow G_E\ge1}.
\]

**Proof.** PR-006-040 gives \(T_t=B_E+\Delta_t\). PR-006-031 gives \(G_E=K_E-B_E\). Subtracting yields the exact equation. Positive integer \(G_E\) supplies a strict prime-pair witness.

**Scope:** Every fixed even target and odd PIE truncation.  
**Sources:** S10–S12.

### PR-006-042 — Exact finite complementary certificate at \(E=100\)

**Classification:** Source-reported exact finite audit.

The complementary countercase audit reports the following carrier:
\[
E=100,\qquad
K_{100}=14,\quad U_{100}=8,\quad G_{100}=6,
\]
with nine recorded owner incidences. The identity is
\[
\boxed{14=8+6}.
\]

**Scope:** Exact finite target \(E=100\), source-reported checked layer and owner audit.  
**Sources:** S11, S12.

## 6. Additional finite run records and cross-track relations

### PR-006-043 — Fixed-\(E\) full oriented M1 graph census

**Classification:** Source-reported finite exact computation.

For \(E=10{,}000{,}000\), S04 reports:
- \(664{,}578\) oriented odd prime sources.
- \(224{,}266\) non-prime-power M1 sources: \(119{,}024\) lower and \(105{,}242\) upper.
- \(164{,}655\) strict dual M1 edges.
- Kahn residual node count \(0\), directed-cycle examples \(0\).
- Translated-target collisions \(0\), canonical-pair collisions \(0\), and arithmetic identity failures \(0\).

S03 records the full-oriented dual graph construction and associated terminal-class accounting.

**Scope:** Finite source graph for \(E=10{,}000{,}000\).  
**Sources:** S02–S04.

### PR-006-044 — Finite q₀ core and root–sink accounting

**Classification:** Source-reported finite exact directed-forest census.

For the September 15 \(E=10{,}000{,}000\) q₀-core calculation, the source reports:
\[
74\text{ nodes},\quad63\text{ roots},\quad52\text{ sinks},\quad11\text{ merge units}.
\]
The exact observed conservation is
\[
\boxed{63=52+11}.
\]
The core consisted of 6 GOOD, 44 MULTI and 24 M1 source nodes; 3 and 7 were the two recorded fixed q₀ nodes.

**Scope:** Specified \(E=10{,}000{,}000\) q₀-core dataset.  
**Sources:** S01, S02, S04.

### PR-006-045 — Finite prime-source/prime-gap cross-audit

**Classification:** Source-reported finite exact audits.

S09 lists five midpoints \(M=166,346,100000,1000000,5000000\) and records the exact multiplicity identity \(K+\mathrm{Prior}=I+G\) at each. At \(M=5{,}000{,}000\):
\[
\boxed{
K=348{,}512,\quad G=38{,}807,\quad
\mathrm{Prior}=342{,}968,\quad
I=652{,}673
}
\]
and
\[
\boxed{348{,}512+342{,}968=652{,}673+38{,}807=691{,}480}.
\]
The record-gap audit covers 113 selected consecutive-prime gaps, with size range 2 through 154, all 113 composite interiors assigned LPF owners, and zero identity failures.

**Scope:** The five listed midpoints and the 113 selected gap anchors.  
**Source:** S09.

### PR-006-046 — Finite outer-shell odd-order certificates

**Classification:** Source-reported finite exact bounded computations.

The outer-prime-shell review reports:
- 77 of 77 anchor bridge cases passed on the tested population.
- 200 of 200 deep targets completed their local checks.
- 51 of 51 large-scale stress targets through \(E=10^{10}\) had a positive Bonferroni lower bound at odd order at most 5.
- Closing order distribution: 9 at order 1, 12 at order 3, 30 at order 5.
- At \(E=10^{10}\), \(K=220{,}098{,}288\), \(G=18{,}200{,}488\), maximum observed owner multiplicity \(8\), order-five lower bound \(16{,}405{,}691\), order-seven error \(222\), and exact order-nine expansion.

**Scope:** Reported finite anchor and stress target lists. The \(K\) and \(G\) here refer to the outer-shell run's declared target carrier, rather than the strict complementary set \(\mathcal C_E\).  
**Sources:** S10, S11.

### PR-006-047 — Finite even-target verification through \(10^7\)

**Classification:** Source-reported finite exhaustive arithmetic verification.

The `5UP_11D_Audited` run reviewed in S11 reports a complete even-target population
\[
\boxed{4\le E\le10{,}000{,}000,\quad E\equiv0\pmod2},
\]
with
\[
\boxed{4{,}999{,}999\text{ even targets}},
\]
50 of 50 chunks completed, 4,016,278 branch misses subjected to the audit protocol, and zero recorded targets without a Goldbach representation.

**Scope:** The exact finite range and reported generator/audit protocol.  
**Source:** S11.

### PR-006-048 — Exact outer/complementary off-diagonal count equality

**Classification:** Universal exact bijective count identity.

For even \(E=2M\ge10\), the complementary orientation chooses smaller odd prime \(P<M\) and prime complement \(Z=E-P>M\). The outer orientation chooses larger prime \(Z>M\) with prime complement \(P=E-Z<M\). Reflection is an involution, giving
\[
\boxed{G_{\rm complementary}(E)=G_{\rm outer}(E)=G_E}
\]
when both count precisely the same off-diagonal unordered prime pairs.

**Proof.** Map \((P,Z)\leftrightarrow(Z,P)\). It preserves primality, sum and inverse.

**Scope:** Every even target with matched strict off-diagonal domains.  
**Source:** S11.

### PR-006-049 — First-owner partition of complete record-gap interiors

**Classification:** Universal exact finite-set partition.

Let \(p<q\) be consecutive primes and
\[
I_{p,q}=\{n\in\mathbb N:p<n<q\}.
\]
Every \(n\in I_{p,q}\) is composite, and its least prime factor \(r(n)\) satisfies
\[
\boxed{r(n)\le\sqrt n<\sqrt q}.
\]
Thus
\[
\boxed{
I_{p,q}=
\bigsqcup_{\substack{r\text{ prime}\\r<\sqrt q}}
\{n\in I_{p,q}:\operatorname{LPF}(n)=r\}.
}
\]

**Proof.** Consecutive primality implies every intermediate integer is composite. The least-prime-factor square-root bound and uniqueness provide the partition.

**Scope:** Every consecutive prime pair \(p<q\).  
**Source:** S09.

### PR-006-050 — Exact near-square semiprime record-gap example

**Classification:** Explicit finite arithmetic verification.

For the record-gap example \(p=7{,}784{,}039\), \(q=7{,}784{,}159\), the number
\[
n=7{,}784{,}099=p+60=q-60
\]
satisfies
\[
\boxed{n=2789\cdot2791=2790^2-1}.
\]
Its two displayed factors are prime and its least prime factor is 2789. This realizes a balanced semiprime with LPF close to the square-root frontier.

**Scope:** The explicitly stated three integers and their arithmetic factorization.  
**Source:** S09.

### PR-006-051 — Coupled anchor-signature and strict-source modular restriction

**Classification:** Cross-source exact arithmetic.

Let \(p<q\) be consecutive odd primes, \(E_h=2p+h\) with even \(0<h<2(q-p)\), \(a\) an odd prime with \(3\le a\le p\), and \(b=E_h-a\). For each odd prime \(r<\sqrt{2q}\),
\[
\boxed{
r\mid b\iff a\equiv E_h\pmod r}.
\]
Every composite \(b\) has at least one such \(r\), whereas a prime \(b\) has none. The bridge coverage statement \(\operatorname{Cov}(p,2(q-p)-2)\) can therefore be expressed as the existence, for each bridge target \(E_h\), of a retained prime \(a\le p\) outside the union of these explicit target-phase residue classes.

**Derivation.** Combine PR-006-024, PR-006-025 and the finite-set union construction of PR-006-031.

**Scope:** Every consecutive odd-prime bridge with \(p\ge5\) and its interior even displacements.  
**Sources:** S05, S09, S12.

### PR-006-052 — Exact complementary owner incidence and Bonferroni count chain

**Classification:** Cross-source universal exact identity.

For each fixed even \(E=2M\ge10\), the cardinalities defined in §2.3 satisfy
\[
\boxed{N_E=D_E+G_E=D_E+K_E-U_E}.
\]
For every odd positive truncation order \(t\),
\[
\boxed{
N_E
=D_E+K_E-T_t(E)+\Delta_t(E).
}
\]

**Derivation.** PR-006-031, PR-006-032 and PR-006-040. All terms are indexed by the **same strict complementary prime-source carrier \(\mathcal C_E\)**.

**Scope:** Every even \(E\ge10\) and every odd order \(t\ge1\).  
**Sources:** S11, S12.

## 7. Batch closure and source custody

**Numbered mathematical records:** PR-006-001–PR-006-052.

**Major universal/conditional systems extracted:** fixed-\(E\) M1 translation and injectivity; canonical pair extremality; strict dual source maps; first modular cell; consecutive-prime coverage and source modular certificates; strict complementary incidence, CRT intersections, coalesced owner classes and exact Bonferroni identities.

**Source-reported bounded systems:** \(E=10^7\) full-oriented M1 graph, 348,511 finite prime-anchor bridges, 113 selected record gaps, five specified prime-source midpoints, 51 outer-shell stress targets through \(10^{10}\), complementary \(E=100\), and an audited even-target interval through \(10^7\).

**Variable controls:** \(P\) and \(p\) are different prime namespaces; \(E\) and \(E_h\) distinguish fixed from moving targets; \(q_0\) and \(q\) distinguish canonical partner from next prime; \(H\) and \(H_j\) distinguish canonical large prime from a multiplicity histogram; \(S\) and \(S_j\) distinguish terminal prime from intersection moments; \(A=r^\alpha\) is an owner power; \(K_E\), \(K_{\min}(E_h)\), and \(L(p)\) have separate definitions.

**Proof provenance:** The documents supply arithmetic proofs and source-reported finite audit results. Named Lean declarations in these September checkpoints are recorded as proposed interfaces and are identified by their actual evidence category in the cited sources.
