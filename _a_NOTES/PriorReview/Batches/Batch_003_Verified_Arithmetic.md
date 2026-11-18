# Batch 003 — Verified Arithmetic and Theorems

**Project:** 5UP ProjectReview  
**Batch:** 003 / 057  
**Source dates:** 2026-09-15  
**Source count:** 12 Markdown files  
**Source volume:** 93,265 bytes (inventory manifest)  
**Record convention:** Every result states its variables, assumptions, mathematical conclusion, derivation or finite evidence, and source. **Source-reported finite records** reproduce the source's stated domain and results. **Derived arithmetic identities** include a complete argument. **Conditional theorems** present their hypotheses as part of the statement.

## Source register

| ID | Source | Drive reference |
|---|---|---|
| S01 | `2026-09-15__RESEARCH_PLAN_v2__lib-d8f353b2.md` | [Source](https://drive.google.com/file/d/1iRfU1YrmF2AMeMNLzz--UVuEjne5diCU/view) |
| S02 | `2026-09-15__README_v2__lib-b5453ba1.md` | [Source](https://drive.google.com/file/d/1GaAIHA7c8Z2eJ3u6C6HrGGVerJrGilUE/view) |
| S03 | `2026-09-15__STEP6_PLAN_v1__lib-cc138486.md` | [Source](https://drive.google.com/file/d/1vnzD4L9INIeIxEwhFevV9Tt3Nmftp-3h/view) |
| S04 | `2026-09-15__README_v1__lib-59477022.md` | [Source](https://drive.google.com/file/d/1nHLN515uae48RXaf8I0WErBNWA_8u1kT/view) |
| S05 | `2026-09-15__README_v1(1)__lib-c64a9eda.md` | [Source](https://drive.google.com/file/d/1I3VT6huUReAyOnYP7QgDEwnAV1MsiKc7/view) |
| S06 | `2026-09-15__FIX_v1_1__lib-311f9690.md` | [Source](https://drive.google.com/file/d/1_av6hxi5iu_RPlrIytaaLnv__gXk-05p/view) |
| S07 | `2026-09-15__README_v1(2)__lib-fe1a8def.md` | [Source](https://drive.google.com/file/d/1KHI8c2lJ7-fYiy7SGMmG648v03SQVZfZ/view) |
| S08 | `2026-09-15__STEP7_PLAN_v1(1)__lib-ee64c698.md` | [Source](https://drive.google.com/file/d/1F8HjK0PTvKDmDr1Edsp0yLrzQyuLNIhy/view) |
| S09 | `Lean_Phase_Credit_Fork_Recommendations_2026-09-15__lib-b581283c.md` | [Source](https://drive.google.com/file/d/1qBSxd7nbfwBnaOiYbouIMzfGpC4bojTC/view) |
| S10 | `5UP_MUR_Space_Chat_Archive_2026-09-15(1)__lib-32f2f789.md` | [Source](https://drive.google.com/file/d/1fJ9F4Lb9t9BXT3uDQ7eMEImb7ojF5VFW/view) |
| S11 | `2026-09-15__README_v1(3)__lib-892dac47.md` | [Source](https://drive.google.com/file/d/1UZejk-djYhf6rJnQ6JK4Tdyq4aj3LhQZ/view) |
| S12 | `2026-09-15__VALIDATION_v1__lib-23910dfd.md` | [Source](https://drive.google.com/file/d/1xvlOlPquEAGPInSKQ9sxgzMVZBYDl2yh/view) |

---

## A. Physical coordinates, first ownership and exact incidence

### PR-003-001 — Physical paired-endpoint coordinates

**Classification:** Universal exact arithmetic identity.  
**Statement.** For integers \(M\ge2\) and \(0\le R\le M-2\), write \(E=2M\). Then

\[
L=M-R,\qquad U=M+R,\qquad L+U=E,\qquad 2\le L\le M\le U\le E-2.
\]

Conversely, for every integer \(L\) with \(2\le L\le M\), the unique radius is \(R=M-L\) and the companion endpoint is \(E-L\).

**Proof.** Substitute \(R=M-L\) and use the bounds.  
**Scope:** Every even \(E\ge4\) and every admissible physical radius.  
**Sources:** S01 §R02; S03 §S6.3; S08 §S07.4.

### PR-003-002 — Canonical folding of reflected coordinates

**Classification:** Universal exact finite-set representation.  
**Statement.** On the coordinate carrier \(2\le x\le E-2\) define

\[
\pi_E(x)=\min(x,E-x),\qquad R_E(x)=M-\pi_E(x).
\]

Then \(\pi_E(x)=\pi_E(E-x)\), and the image \(\pi_E(S)\) of any finite coordinate set \(S\) has one representative per reflected unordered endpoint pair represented in \(S\). The map \(p\mapsto M-p\) bijects that image with a finite set of admissible radii.

**Proof.** Reflection interchanges the two inputs of the minimum. The minimum is at most \(M\) and at least 2. Every unordered pair \(\{x,E-x\}\) has a unique minimum.  
**Scope:** Every even \(E\ge4\), including windows intersecting the midpoint.  
**Source:** S01 §R02.

### PR-003-003 — Proper-generator completeness at the target square-root cutoff

**Classification:** Universal exact arithmetic theorem.  
**Statement.** Let \(E\ge4\) be even and \(2\le x\le E-2\). Define

\[
D_E(x)=\{\ell:\ \ell\text{ prime},\ \ell\le\lfloor\sqrt E\rfloor,
\ (\ell\mid x\land\ell<x)\lor(\ell\mid E-x\land\ell<E-x)\}.
\]

Then

\[
\boxed{D_E(x)=\varnothing\iff x\text{ and }E-x\text{ are prime}.}
\]

**Proof.** A composite endpoint \(n\) has a prime divisor \(\ell\le\sqrt n<\sqrt E\) with \(\ell<n\), placing it in \(D_E(x)\). Each divisor in \(D_E(x)\) certifies a proper composite endpoint.  
**Scope:** The full admissible coordinate carrier, with the prime-equality exception explicit.  
**Source:** S01 §R02.

### PR-003-004 — Exact incidence, redundancy and witness conservation

**Classification:** Universal finite-set identity.  
**Statement.** For any finite admissible coordinate set \(S\) and \(k(x)=|D_E(x)|\), put

\[
K=|S|,\quad I=\sum_{x\in S}k(x),\quad
P=\sum_{x\in S}\max(k(x)-1,0),\quad
G=|\{x\in S:k(x)=0\}|.
\]

Then

\[
\boxed{K+P=I+G},\qquad
\boxed{K-G=I-P}.
\]

**Proof.** For each \(k\in\mathbb N\),
\(1+\max(k-1,0)=k+\mathbf1_{k=0}\). Sum over \(S\).  
**Scope:** Every finite admissible coordinate set and every proper prime-generator selection whose multiplicity is defined by set cardinality.  
**Sources:** S01 §R02; S03 §S6.5; S08 §S07.6.

### PR-003-005 — Least-owner/later-generator representation of redundancy

**Classification:** Universal finite-set identity.  
**Statement.** At a candidate \(x\) with \(D_E(x)\ne\varnothing\), let \(r(x)=\min D_E(x)\). The set

\[
J_E(S)=\{(x,r(x),\ell):x\in S,\ \ell\in D_E(x),\ \ell>r(x)\}
\]

has cardinality

\[
\boxed{|J_E(S)|=P.}
\]

**Proof.** A candidate with \(k(x)>0\) has exactly \(k(x)-1\) generators larger than its least owner. A candidate with \(k(x)=0\) contributes zero. Sum over candidates.  
**Scope:** Every finite candidate set with finite ordered generator-hit sets.  
**Sources:** S01 §R02; S03 §S6.2.

### PR-003-006 — Canonical radius domain and retained pair count

**Classification:** Universal exact finite-set identity.  
**Statement.** For finite \(S\subseteq[2,E-2]\cap\mathbb Z\), let \(S_c=\pi_E(S)\). The number of distinct unordered prime pairs represented in \(S\) equals

\[
\boxed{\#\{p\in S_c:\operatorname{Prime}(p)\land\operatorname{Prime}(E-p)\}.}
\]

**Proof.** PR-003-002 supplies a bijection from represented unordered endpoint pairs to canonical lower endpoints; endpoint primality is invariant under reflection.  
**Scope:** Every finite reflected coordinate selection, including selections that contain both orientations.  
**Sources:** S01 §R02; S03 §S6.3.

### PR-003-007 — Exact generator-prefix survivor conservation

**Classification:** Universal finite-set identity.  
**Statement.** For a finite canonical lower-candidate set \(C\) of cardinality \(L\) and cutoff \(z\ge2\), let \(D_{E,z}(p)\) be the subset of proper generators \(\ell\le z\). Set

\[
I_z=\sum_{p\in C}|D_{E,z}(p)|,\quad
P_z=\sum_{p\in C}\max(|D_{E,z}(p)|-1,0),\quad
K_z=\#\{p\in C:D_{E,z}(p)=\varnothing\}.
\]

Then

\[
\boxed{L+P_z=I_z+K_z},\qquad
\boxed{K_z=L-I_z+P_z}.
\]

**Proof.** Apply PR-003-004 to the cutoff-dependent hit sets.  
**Scope:** Every finite proper-generator prefix and admissible canonical candidate set.  
**Sources:** S03 §S6.5; S08 §S07.6.

### PR-003-008 — Four-state classification of prefix survivors

**Classification:** Universal exact partition identity.  
**Statement.** Partition the \(K_z\) surviving candidates by endpoint state \(PP,PC,CP,CC\), where \(P\) means prime and \(C\) means composite. Put \(G=PP\) and \(\operatorname{ResidualBad}_z=PC+CP+CC\). Then

\[
\boxed{K_z=PP+PC+CP+CC},\qquad
\boxed{G=K_z-\operatorname{ResidualBad}_z}.
\]

Every prime pair belongs to the survivor set for every proper-generator cutoff, giving \(PP=G\) at all cutoffs.

**Proof.** Each integer endpoint \(\ge2\) has exactly one of the two primality classifications. Proper prime-divisor tests retain each prime endpoint. The four cases are disjoint and exhaustive on the survivor set.  
**Scope:** Every finite canonical candidate set and proper-divisor prefix.  
**Sources:** S03 §S6.5; S08 §S07.6.

### PR-003-009 — Conditional positive-witness certificate from residual capacity

**Classification:** General conditional theorem.  
**Statement.** For any admissible canonical candidate set and prime cutoff \(z\), if

\[
\operatorname{ResidualBad}_z<K_z,
\]

then its prime-pair count satisfies

\[
\boxed{G=K_z-\operatorname{ResidualBad}_z\ge1.}
\]

More generally, if \(\operatorname{ResidualBad}_z\le U<K_z\) for an independently specified number \(U\), the same conclusion follows.

**Proof.** PR-003-008 gives the exact difference. Both quantities are integer counts.  
**Scope:** Every finite candidate set fulfilling the displayed numerical hypotheses.  
**Sources:** S03 §S6.5; S08 §S07.6.

### PR-003-010 — Prefix monotonicity and witness preservation

**Classification:** Universal exact set inclusion.  
**Statement.** For \(2\le z_1\le z_2\), the prime-prefix survivor sets satisfy

\[
\boxed{\operatorname{Survive}_{z_2}(C)\subseteq\operatorname{Survive}_{z_1}(C)},\qquad
\boxed{K_{z_2}\le K_{z_1}}.
\]

The prime-pair witness set is contained in every prefix survivor set, and its cardinality \(G\) is independent of the cutoff.

**Proof.** The later prefix includes every earlier testing prime. Every proper generator obstruction persists. Prime endpoints satisfy every proper-divisor test.  
**Scope:** All nested prime cutoffs on a fixed target and fixed candidate set.  
**Sources:** S03 §S6.5; S08 §S07.3–S07.6.

---

## B. Window geometry and exact finite-domain population

### PR-003-011 — Midpoint reflection cardinality for the original radius-75 interval

**Classification:** Exact finite-window identity.  
**Statement.** For \(M\ge77\), the integer window \([M-75,M+76)\) contains 151 coordinates and exactly 76 distinct unordered pairs under reflection \(x\leftrightarrow2M-x\).

**Proof.** It contains \(R=0\) once and the 75 pairs \(\{M-j,M+j\}\) for \(1\le j\le75\). The 151 coordinates therefore represent \(1+75=76\) unordered pairs.  
**Scope:** The unclipped radius-75 midpoint window.  
**Source:** S03 §S6.1.

### PR-003-012 — Equal-cardinality lower-candidate windows

**Classification:** Exact bounded-domain construction.  
**Statement.** Let \(E=2M\), \(M\ge L+1\), \(L=151\), and let \(c=\lfloor Eu/v\rfloor\) for one of the specified anchor fractions. Define

\[
a=\min(\max(2,c-75),M-L+1),\qquad C=[a,a+L)\cap\mathbb Z.
\]

Then \(\boxed{|C|=151}\), every \(p\in C\) satisfies \(2\le p\le M\), and the mapping \(p\mapsto\{p,E-p\}\) is injective. For \(c=M\),

\[
\boxed{C=\{M-150,\ldots,M\}},\quad R\in\{0,\ldots,150\}.
\]

**Proof.** Since \(M-L+1\ge2\), the clamp gives \(2\le a\le M-L+1\); therefore \(a+L-1\le M\). Distinct lower endpoints yield distinct unordered pairs. At the midpoint \(c=M\), the clamp selects the upper allowed start \(M-L+1=M-150\).  
**Scope:** The Step 6 placement geometry where every window fits within the canonical lower carrier.  
**Source:** S03 §S6.3.

### PR-003-013 — Full residue coverage by 210 consecutive even targets

**Classification:** Exact modular counting identity.  
**Statement.** For any integer \(E_0\) even, the 210 even integers

\[
E_j=E_0+2j\quad(0\le j<210)
\]

have midpoints \(M_j=E_0/2+j\) occupying all 210 classes modulo 210 exactly once.

**Proof.** Addition of \(j=0,1,\ldots,209\) traverses each residue class modulo 210 exactly once.  
**Scope:** Every 210-target consecutive-even block.  
**Source:** S03 §S6.4.

### PR-003-014 — Step 6 predetermined target and window census size

**Classification:** Exact finite-design cardinality.  
**Statement.** The three source-design blocks

\[
\begin{aligned}
 &[100020000,100020418]_{\mathrm{even}},\\
 &[10000020000,10000020418]_{\mathrm{even}},\\
 &[1000000000020000,1000000000020418]_{\mathrm{even}}
\end{aligned}
\]

contain 210 targets apiece. Across the five stated anchor fractions, their candidate-window population has

\[
\boxed{3\cdot210=630\text{ target positions}},\qquad
\boxed{630\cdot5=3150\text{ windows}}.
\]

**Proof.** Each block's even integers form an arithmetic progression with 210 terms. Multiply by the five placements per target.  
**Scope:** The explicitly specified Step 6 finite experiment design.  
**Source:** S03 §S6.4.

### PR-003-015 — Panel sliding-window start cardinality

**Classification:** Exact finite combinatorial identity.  
**Statement.** In a canonical panel of \(L_{\mathrm{panel}}=2567\) consecutive lower candidates, the number of length-151 consecutive subwindows is

\[
\boxed{2567-151+1=2417}.
\]

For 82 targets with five panels apiece, the planned panel count is

\[
\boxed{82\cdot5=410}.
\]

**Proof.** Each subwindow is determined by its starting position, which ranges from the first panel position through the \((2567-151+1)\)-st.  
**Scope:** The Step 7 panel design.  
**Sources:** S08 §S07.4; S07.

### PR-003-016 — Existence of a length-151 witness window within a larger panel

**Classification:** Universal finite-interval theorem.  
**Statement.** Let \(P\) be an interval of 2,567 consecutive canonical lower candidates. Every \(p\in P\) belongs to at least one consecutive length-151 subinterval \(W\subseteq P\). Consequently, if \(p\) is a prime-pair witness in \(P\), then a length-151 subwindow of \(P\) contains that witness.

**Proof.** For the index \(i\in\{0,\ldots,2566\}\), choose a start \(s=\min(i,2416)\). Then \(s\le i\le s+150\), so the candidate belongs to the length-151 subwindow beginning at \(s\).  
**Scope:** Every sufficiently long integer panel, specialized to the Step 7 dimensions.  
**Source:** S08 §S07.4.

### PR-003-017 — Window coordinates and complement phases

**Classification:** Universal exact modular identity.  
**Statement.** For any even \(E\), integer \(x\), and modulus \(\ell\ge2\), direct and reflected obstruction phases satisfy

\[
\boxed{\ell\mid x\iff x\equiv0\pmod\ell},\qquad
\boxed{\ell\mid E-x\iff x\equiv E\pmod\ell}.
\]

Thus a proper prime generator has at most two candidate phase classes modulo \(\ell\), coalescing into one class exactly when \(\ell\mid E\).

**Proof.** The second equivalence follows by adding \(x\) to the divisibility relation; coalescence is \(0\equiv E\pmod\ell\). Proper-divisor endpoint cases are supplied by the generator definition in PR-003-003.  
**Scope:** Every even target, prime generator and integer coordinate.  
**Sources:** S01 §R02; S03 §S6.5; S09 §3.

---

## C. Quotient–remainder and factor-space transformations

### PR-003-018 — Full modular-signature coordinate reconstruction

**Classification:** Universal exact arithmetic identity.  
**Statement.** For positive \(d\) and nonnegative integer \(n\), put \(Q_d(n)=\lfloor n/d\rfloor\) and \(R_d(n)=n\bmod d\). Then

\[
\boxed{n=dQ_d(n)+R_d(n)},\qquad 0\le R_d(n)<d.
\]

At a residual zero, \(R_d(n)=0\), the quotient \(Q_d(n)\) is the exact cofactor \(n/d\).

**Proof.** Euclidean division with remainder.  
**Scope:** All \(n\ge0\) and \(d\ge1\).  
**Source:** S10 Part I, “Core modular-signature direction.”

### PR-003-019 — Exact multiplication operator on one modular coordinate

**Classification:** Universal exact arithmetic operator identity.  
**Statement.** For \(a\ge0\), \(d\ge1\) and canonical \((Q,R)\) with \(0\le R<d\), define

\[
\mathcal M_{a,d}(Q,R)
=\left(aQ+\left\lfloor\frac{aR}{d}\right\rfloor,\ aR\bmod d\right).
\]

Then

\[
\boxed{\operatorname{Sig}_d(an)=\mathcal M_{a,d}(\operatorname{Sig}_d(n))}.
\]

**Proof.** Expand \(an=adQ+aR=d(aQ+\lfloor aR/d\rfloor)+(aR\bmod d)\).  
**Scope:** All nonnegative integer multipliers and positive moduli.  
**Source:** S10 Part I; Part II §3.

### PR-003-020 — Composition of modular multiplication operators

**Classification:** Universal exact arithmetic identity.  
**Statement.** For \(a,b\ge0\) and \(d\ge1\),

\[
\boxed{\mathcal M_{a,d}\circ\mathcal M_{b,d}=\mathcal M_{ab,d}}
\]

on all canonical quotient–remainder coordinates.

**Proof.** Both sides produce the unique Euclidean quotient and remainder of \(ab(dQ+R)\) at modulus \(d\), by PR-003-019.  
**Scope:** All canonical signatures and nonnegative multipliers.  
**Source:** S10 Part I; Part II §3.

### PR-003-021 — Least-owner cofactor and multiplicative depth

**Classification:** Universal exact arithmetic identities.  
**Statement.** For a prime \(p\) and integer \(Q\ge1\), let \(n=pQ\). Then

\[
\boxed{\Omega(n)=1+\Omega(Q)}.
\]

If \(p\) is the least prime factor of \(n\), then every prime divisor of \(Q\) is at least \(p\). In particular, if \(\Omega(n)=k\ge2\) and \(\operatorname{LPF}(n)=p\),

\[
\boxed{n\ge p^k},
\]

with equality at \(n=p^k\). For every earlier prime \(r<p\),

\[
\boxed{r\mid pQ\iff r\mid Q}.
\]

**Proof.** Fundamental theorem of arithmetic gives multiplicity additivity. Under the least-owner condition the remaining \(k-1\) prime factors are all at least \(p\), so the product is at least \(p^k\). Since \(r\) and \(p\) are distinct primes, Euclid's lemma gives the last equivalence.  
**Scope:** All prime-owned integers and all multiplicative depths \(k\ge2\).  
**Source:** S10 Part I, “Core modular-signature direction.”

### PR-003-022 — Totient under insertion of a prime factor

**Classification:** Universal exact multiplicative arithmetic identity.  
**Statement.** For prime \(p\) and positive integer \(Q\),

\[
\boxed{\varphi(pQ)=
\begin{cases}
(p-1)\varphi(Q),&p\nmid Q,\\
p\varphi(Q),&p\mid Q.
\end{cases}}
\]

**Proof.** If \(p\nmid Q\), multiplicativity of Euler's totient gives \(\varphi(p)\varphi(Q)=(p-1)\varphi(Q)\). If \(p\mid Q\), write \(Q=p^ar\) with \(a\ge1\) and \(\gcd(p,r)=1\), then compare \(\varphi(p^{a+1})\) and \(\varphi(p^a)\).  
**Scope:** All positive integers \(Q\) and prime \(p\).  
**Source:** S10 Part II §5.

### PR-003-023 — Exact reflected-partition residue coordinates

**Classification:** Universal exact congruence identity.  
**Statement.** For integer \(E\) and \(t\) define \(x=2+t\), \(y=E-2-t\). For every positive modulus \(d\),

\[
\boxed{d\mid x\iff t\equiv-2\pmod d},\qquad
\boxed{d\mid y\iff t\equiv E-2\pmod d}.
\]

**Proof.** Rearrange \(2+t\equiv0\) and \(E-2-t\equiv0\) modulo \(d\).  
**Scope:** All integer partition coordinates and positive moduli.  
**Source:** S10 Part II §5.

---

## D. Paired CRT signatures and exact wheel moments

### PR-003-024 — Paired odd-prime wheel count

**Classification:** Universal exact CRT product theorem.  
**Statement.** Let \(W\) be a squarefree product of finitely many **odd** primes \(q\), and fix an integer \(n\). Define

\[
A_W(n)=\{a\bmod W:\gcd(2a+1,W)=1,\ \gcd(2(n-1-a)+1,W)=1\}.
\]

Then

\[
\boxed{|A_W(n)|=\prod_{q\mid W}\begin{cases}
q-1,&q\mid n,\\
q-2,&q\nmid n.
\end{cases}}
\]

**Proof.** For each odd \(q\), the two forbidden classes are \(a\equiv-2^{-1}\) and \(a\equiv n-2^{-1}\pmod q\). They coincide when \(q\mid n\). Hence the allowed class count is \(q-1\) or \(q-2\) respectively. CRT multiplies the independent allowed counts across distinct prime moduli.  
**Scope:** Every squarefree odd wheel \(W\) and all integer targets \(n\).  
**Source:** S10 Part I, “Paired-signature work.”

### PR-003-025 — Exact complete-wheel mean paired density

**Classification:** Universal finite-period averaging identity.  
**Statement.** With \(W\) as in PR-003-024, define \(D_W(n)=|A_W(n)|/W\). For uniformly enumerated classes \(n\bmod W\),

\[
\boxed{\frac1W\sum_{n\bmod W}D_W(n)=\left(\frac{\varphi(W)}W\right)^2.}
\]

**Proof.** By CRT, the distribution of \(n\bmod q\) over the complete wheel is uniform and independent among prime factors. The local average of the allowed fraction is

\[
\frac1q\frac{q-1}{q}+\frac{q-1}{q}\frac{q-2}{q}=
\left(\frac{q-1}{q}\right)^2.
\]

Multiply over primes \(q\mid W\), then use \(\varphi(W)/W=\prod_{q\mid W}(1-1/q)\).  
**Scope:** Every finite squarefree odd-prime wheel and the complete set of its target residue phases.  
**Source:** S10 Part II §8 (mean density).

### PR-003-026 — Exact complete-wheel second moment of paired density

**Classification:** Derived universal finite-period identity.  
**Statement.** Under PR-003-024,

\[
\boxed{\frac1W\sum_{n\bmod W}D_W(n)^2
=\prod_{q\mid W}\frac{(q-1)(q^2-3q+3)}{q^3}.}
\]

**Proof.** For each prime factor \(q\), the allowed fraction equals \((q-1)/q\) for the single phase \(n\equiv0\), and \((q-2)/q\) for each of the other \(q-1\) phases. Therefore its squared local average is

\[
\frac1q\left(\frac{q-1}{q}\right)^2+
\frac{q-1}{q}\left(\frac{q-2}{q}\right)^2
=\frac{(q-1)(q^2-3q+3)}{q^3}.
\]

CRT phase factorization multiplies these terms.  
**Scope:** Every finite squarefree odd-prime wheel, complete phase average.  
**Source:** S10 Part II §8 (second-moment research); derivation displayed here.

---

## E. Signed defects, phase accounting and stagewise recurrences

### PR-003-027 — Phase-credit coordinate change

**Classification:** Exact algebraic decomposition from source-defined quantities.  
**Statement.** Suppose the defect ledger uses

\[
B=R-C-O,
\]

where \(R=\operatorname{RawRoundingDefect}\), \(C=\operatorname{EndpointEqualityCorrection}\), and \(O=\operatorname{PriorOverlapSignedDefect}\). Set \(\Phi=R-C\) and \(V=-O\). Then

\[
\boxed{B=\Phi+V.}
\]

**Proof.** Substitute \(\Phi\) and \(V\) in the source's exact ledger.  
**Scope:** Every midpoint in the domain of the source's exact defect ledger.  
**Sources:** S09 §§1–2; S10 Part II §10.

### PR-003-028 — Stagewise survivor-conditioned discrepancy identity

**Classification:** Universal exact finite-sieve recurrence.  
**Statement.** Let \(C\) be the initial candidate count and consider a stage with prime \(p\), local forbidden-class count \(\nu_p\in\{1,2\}\), survivor count \(S_-\) before filtering, and number \(H_p\) of those survivors removed at this stage. Define

\[
f_p=1-\frac{\nu_p}{p},\qquad
\delta_p=H_p-\frac{\nu_p}{p}S_-,\qquad S_+=S_--H_p.
\]

Then

\[
\boxed{S_+=f_pS_- -\delta_p.}
\]

**Proof.** The right side is \(S_--\frac{\nu_p}{p}S_- -H_p+\frac{\nu_p}{p}S_-=S_--H_p\).  
**Scope:** Every finite stage with \(p>\nu_p\), including both one-class coalesced and two-class split phases.  
**Sources:** S09 §10; S10 Part II §12.

### PR-003-029 — Exact signed-defect transition

**Classification:** Universal exact arithmetic recurrence.  
**Statement.** Let \(A_+=f_pA_-\) be the corresponding model stage and let \(D_-=A_--S_-\), \(D_+=A_+-S_+\). Then

\[
\boxed{D_+=f_pD_-+\delta_p.}
\]

**Proof.** Substitute the formulas for \(A_+\) and \(S_+\) from PR-003-028.  
**Scope:** Every finite stage with the stated definitions.  
**Sources:** S09 §10; S10 Part II §12.

### PR-003-030 — Normalized stagewise discrepancy telescoping

**Classification:** Universal exact finite-recurrence identity.  
**Statement.** Assume \(A_-=A_{i-1}>0\), \(A_+=A_i=f_iA_{i-1}>0\) at each stage and \(D_0=0\). With \(\theta_i=\delta_i/A_i\),

\[
\boxed{\frac{D_m}{A_m}=\sum_{i=1}^{m}\theta_i.}
\]

In the source's final-stage notation \(A_m=\operatorname{correlatedGoldbachMain}(M)\) and \(D_m=\operatorname{goldbachBoundaryDefect}(M)\), this becomes

\[
\boxed{\frac{\operatorname{goldbachBoundaryDefect}(M)}{
\operatorname{correlatedGoldbachMain}(M)}=\sum_i\theta_i.}
\]

**Proof.** Divide PR-003-029 by \(A_i=f_iA_{i-1}\) to obtain \(D_i/A_i=D_{i-1}/A_{i-1}+\delta_i/A_i\). Sum the successive differences and apply \(D_0=0\).  
**Scope:** Every finite nonzero model-survivor stage chain with the stated initial condition.  
**Source:** S10 Part II §12.

### PR-003-031 — Integer-numerator phase/overlap decomposition

**Classification:** Universal exact algebraic identity.  
**Statement.** Suppose \(H_p=T_p-P_p\), \(S_-=C-B_-\) and define

\[
\Delta_p=pH_p-\nu_pS_-,\quad
\Phi_p=pT_p-\nu_p C,\quad
\mathcal K_p=pP_p-\nu_p B_-.
\]

Then

\[
\boxed{\Delta_p=\Phi_p-\mathcal K_p.}
\]

**Proof.** Expand the difference:
\(\Phi_p-\mathcal K_p=p(T_p-P_p)-\nu_p(C-B_-)=pH_p-\nu_pS_-\).  
**Scope:** Every finite stage satisfying the source's raw-hit, prior-hit and survivor decompositions.  
**Source:** S10 Part II §12.

### PR-003-032 — Conditional retention inequality in normalized coordinates

**Classification:** Exact equivalence under positive normalization.  
**Statement.** For any \(A>0\) and \(D=A-S\), the two inequalities

\[
\boxed{\frac{D}{A}\le\frac3{13}}
\quad\text{and}\quad
\boxed{10A\le13S}
\]

are equivalent. Under the stagewise assumptions of PR-003-030, the equivalent normalized condition is

\[
\boxed{\sum_i\theta_i\le\frac3{13}}.
\]

**Proof.** \(D/A=1-S/A\); rearranging \(1-S/A\le3/13\) yields \(S/A\ge10/13\). Apply PR-003-030.  
**Scope:** Every positive model count \(A\) and associated exact survivor count \(S\).  
**Sources:** S09 §6; S10 Part II §12.

### PR-003-033 — Conditional phase-corrected overlap allowance

**Classification:** General conditional theorem in exact defect coordinates.  
**Statement.** Let \(A>0\), \(S=A-D\), \(D=\Phi+V\) and suppose

\[
\boxed{V\le\frac3{13}A-\Phi.}
\]

Then

\[
\boxed{10A\le13S.}
\]

**Proof.** Substitute the assumed allowance into \(D=\Phi+V\), yielding \(D\le3A/13\). Apply PR-003-032.  
**Scope:** Every instance satisfying the source-defined phase/overlap ledger and the displayed overlap allowance hypothesis.  
**Source:** S09 §6.

---

## F. Finite recorded arithmetic and validation populations

### PR-003-034 — Astra v2 finite placement and diagnostic results

**Classification:** Source-reported bounded arithmetic census.  
**Statement.** The v2 result summaries recorded in S03 §S6.1 specify:

| Measured population | Recorded result |
|---|---:|
| Local regression tests | 12 passed |
| Selected diagnostic windows | 298 completed |
| Archived diagnostic count/classification disagreements | 0 |
| Fresh even targets | 315 completed |
| Radius-75, prime-31-residue-score placement successes | 133 of 315 |
| Radius-75 midpoint successes | 66 of 315 |
| Radius-75 successes in at least one of five placements | 258 of 315 |
| Largest observed best radius among five placements | 387 |

For the v2 reconciliation, the user's terminal report records eight original Astra/S2 target comparisons reconciled following its inventory repair.

**Evidence:** Source-reported v2 summaries and terminal output, as transcribed in the Step 6 plan.  
**Scope:** The stated finite v2 target/window selections and eight reconciliation comparisons.  
**Source:** S03 §S6.1.

### PR-003-035 — Astra Step 6 finite canonical-window results

**Classification:** Source-reported bounded arithmetic census.  
**Statement.** The Step 7 research plan records a 630-target Step 6 population with five 151-candidate canonical windows per target. The \(z=997\) selector categories are:

\[
\boxed{412\ \text{successful selected placements}},\qquad
\boxed{136\ \text{missed successful alternative placements}},\qquad
\boxed{82\ \text{all-five-empty target panels}},
\]

with

\[
\boxed{412+136+82=630}.
\]

The 82 all-five-empty targets are distributed as 1 near \(10^8\), 15 near \(10^{10}\), and 66 near \(10^{15}\).

**Evidence:** S08 §S07.1 source-reported Step 6 census.  
**Scope:** The exact 630-target Step 6 population under its five-placement, canonical-candidate protocol.  
**Sources:** S08 §S07.1; S07.

### PR-003-036 — Prime-wave genealogy and cross-projection finite audit

**Classification:** Source-reported exact-integer validation records.  
**Statement.** S10 records the following completed runs:

| Run | Exact reported domain/population | Recorded result |
|---|---|---|
| Full-signature wave genealogy | Integer domain 2 through 10,000,000; 445 odd-prime waves | 0 wave-identity failures; 444 complete square bands |
| Prime-power activation/operator probe | 487 power-layer rows; 444 complete square bands | 0 exact-structural failures; 0 isolated-deletion failures |
| Cross-projection bridge | Integer domain 1 through 10,000,000; 446 prime waves; 3,161 full moduli | 25,288 fracture/modulus bridge rows; 0 implementation and self-test failures |
| Even-signature interaction lattice | Even targets through 10,000,000; selected larger windows | 56,898 selected lattice rows; 8,694 prime-power states; 0 mixed CRT class failures |

**Evidence:** User terminal records reproduced in S10 Part II §§3–8.  
**Scope:** The listed finite program domains and counted populations.  
**Source:** S10.

### PR-003-037 — Exact phase-credit/frontier finite audit

**Classification:** Source-reported bounded rational/integer arithmetic audit.  
**Statement.** The phase-credit frontier transcribed in S09 and S10 covers every midpoint \(131\le M\le5,000,000\), a population of \(4,999,870\) midpoints. Its report records:

| Audit field | Recorded value |
|---|---:|
| Retention inequality failures | 0 |
| Positive total phase-credit targets | 0 |
| Positive simple phase-upper targets | 0 |
| Phase-corrected overlap failures | 0 |
| Exact Fraction validation failures | 0 |
| Local phase-identity failures | 0 |
| Worst phase-corrected overlap/allowance ratio | 0.942969210371… at \(M=166\) |
| Maximum observed phase credit | −3.058175158175… at \(M=132\) |
| Maximum observed simple phase upper | −2.075757575758… at \(M=132\) |

The separately reported boundary-defect frontier over the same midpoint count has zero retention failures and records worst retention ratio 0.789814987758 at \(M=496\), \(E=992\), with 13 recorded prime pairs at that target.

**Evidence:** User terminal output in S10 Part II §§10–11, and finite-review transcription in S09 §§1, 5 and 7.  
**Scope:** The explicitly enumerated midpoint range and stated selected structural checks.  
**Sources:** S09; S10.

### PR-003-038 — Stagewise survivor-discrepancy finite audit

**Classification:** Source-reported exact finite-stage validation.  
**Statement.** The source's stagewise run reports 32 selected frontier midpoints and two large exact midpoints \(10^7,10^8\). The completed output records:

| Field | Reported result |
|---|---:|
| Stage-identity failures | 0 |
| Retention failures | 0 |
| Targets crossing the 3/13 ratio at an intermediate generator stage | 0 |
| Largest final relative defect | 0.182264997175 at \(M=496\) |
| Largest intermediate cumulative relative defect | 0.182264997175 at \(M=496\) |

**Evidence:** User terminal output captured in S10 Part II §13.  
**Scope:** Those 34 selected midpoints and their generator-stage sequences.  
**Source:** S10.

### PR-003-039 — Step 7 v1.1 protocol-persistence finite tests

**Classification:** Recorded bounded software validation.  
**Statement.** Source S06 records a reproduced Python-tuple/JSON-list protocol mismatch and six passing software-only regression tests for the revised persistence guard, including a restart across two independent processes. The original ten test records contain ten passes and zero errors/failures. The revised Step 7 test action comprises 16 tests in total.

**Evidence:** The versioned fix statement and the source's recorded test execution.  
**Scope:** The described saved-protocol equality, restart, source/environment/geometry-change and file-preservation fixtures.  
**Sources:** S06; S07.

### PR-003-040 — Step 8 release validation on synthetic fixtures

**Classification:** Recorded finite software validation.  
**Statement.** The Step 8 release record documents 15 passing software-only tests: nine coverage-state tests and six protocol-guard tests. Covered cases include strict/equal gap comparisons, simulated interruption and resume, checksum changes, missing-target rejection and preservation of a recorded bridge PASS after a later extension failure. Python source compilation and Bash syntax checks also passed.

**Evidence:** Release validation dated 2026-09-15.  
**Scope:** The fifteen fixed synthetic software cases.  
**Source:** S12.

---

## Exact results and scope index

| Group | Result IDs | Proven scope |
|---|---|---|
| Physical pairing, proper generators, canonical folding, signed incidence and owner reindexing | PR-003-001–010 | Every admissible finite paired candidate set and generator cutoff |
| Window cardinalities, modular target blocks and panel containment | PR-003-011–017 | All mathematically admissible windows with stated lengths, and the enumerated experimental designs |
| Quotient/remainder operations, canonical LPF factorization and totient/partition bridges | PR-003-018–023 | All positive moduli and stated integer domains |
| Paired CRT wheel population and complete-period moments | PR-003-024–026 | Every finite squarefree odd-prime wheel and full residue period |
| Signed defect, normalized stagewise telescope and conditional retention | PR-003-027–033 | All stages and positive-model regimes satisfying the displayed hypotheses |
| Reproduced finite audit and validation records | PR-003-034–040 | Explicit v2, Step 6, 5UP modular, phase/frontier and software populations |

**Total result entries:** 40.  
**Document inputs:** S01–S12, in their numbered Batch 003 manifest order.  
**Result language:** Affirmative theorem statements, explicit conditional hypotheses, exact finite populations, and source-linked derivations.
