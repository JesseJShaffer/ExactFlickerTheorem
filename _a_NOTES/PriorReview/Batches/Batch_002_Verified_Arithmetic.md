# Batch 002 — Verified Arithmetic and Theorems

**Project:** 5UP ProjectReview  
**Batch:** 002 / 057  
**Source dates:** 2026-09-09 to 2026-09-13  
**Source count:** 12 Markdown files  
**Source volume:** 130,089 inventoried bytes  
**Recording standard:** Affirmative mathematical statements, explicit quantifiers, exact hypotheses, derivations, finite domains, and source provenance.

## Source register

| Source | Filename and direct record | Primary mathematical material |
|---|---|---|
| S01 | [Formalizing prime sieves in LEAN (12)(1)](https://drive.google.com/file/d/1mcwPu238d_YR4gVy8VBT-ovFslHFJP1G/view) | Streaming analysis definitions for shell capacity, composite occupancy and safety margin |
| S02 | [Formalizing prime sieves in LEAN (11)(1)](https://drive.google.com/file/d/1Mv-GNpNt9xvtyjp85alzvF5kzO4eOVAJ/view) | Shell-packing statistics and least-factor/cofactor aggregate definitions |
| S03 | [Formalizing prime sieves in LEAN (10)(1)](https://drive.google.com/file/d/1jTroCvyeyUCsIduprBWEfeIadmthDCj5/view) | LPF sieve, square-shell occupancy and distinct LPF–cofactor coordinates |
| S04 | [MATHEMATICAL_NOTE](https://drive.google.com/file/d/1V_LdYlHajEYPkOxEqWS12cO4C-sf9XRt/view) | Infinite-family nested-prior correction lower bound; exact incidence identity; six reproduced extremal coefficients |
| S05 | [README — Goldbach combined-window envelope](https://drive.google.com/file/d/1op1cGYWXZEQKnnQgImo9RtyH_5-EvRaC/view) | Combined-window minimum, exact finite scan and six extremal records |
| S06 | [5UP Modular–Unit Research Plan](https://drive.google.com/file/d/1bY-rU0PIw7wYmK54ayNribU2ZK7xhz0L/view) | Unit/modular coordinates, prime-gap pulses, exact successor formula, bounded generator audit |
| S07 | [Director Assignments](https://drive.google.com/file/d/19TW4wuk7v2AEo9Jbqdjuj1Vhlfoo-_fI/view) | Paired obstruction count, sliding updates and strict conditional existence criterion |
| S08 | [Step 1 Prime Signature Specification v0.2](https://drive.google.com/file/d/1N8I-_YE9mpYeNyyPzSDw2xR2JjbSgGPN/view) | Full and decision hit sets, next-prime gap, labelled signatures, transition identities |
| S09 | [Step 1 Lean Handoff v0.1](https://drive.google.com/file/d/1bzS4FYlwOL5AfeWP-Qh5AIsNHK4KS8N7/view) | Formally stated Lean theorem targets, definitions, exact mathematical implications |
| S10 | [Project Coordination Plan](https://drive.google.com/file/d/1vDAqvkXo9I7m9FPDLA_zgzxUZpjAOoXj/view) | Clipped sliding coverage, multiplicity accounting, cube-root roughness, finite restricted-domain counts |
| S11 | [Goldbach Modular Research Agent Brief](https://drive.google.com/file/d/1V_-Jbh4WNk791LFvKsowsmYPZcCSWaA2/view) | Parity quotient addition, Goldbach surjectivity equivalence, paired forbidden residues, periodic counting |
| S12 | [Full Modular Signature Gap Patterns](https://drive.google.com/file/d/1NYE528Q35mCej68q9EbhDitn7ElrxCcs/view) | Factor-pair reflection, prime-square generator activation, fixed square bands, exact prime-gap covering equivalence |

## Part A — Exact modular arithmetic and prime-generator identities

### PR-002-001 — Euclidean quotient–remainder coordinates

**Classification:** Universal arithmetic identity.  
**Statement.** For every integer \(n\ge0\) and modulus \(m\ge2\), put
\[
Q_m(n)=\left\lfloor\frac nm\right\rfloor,\qquad R_m(n)=n\bmod m.
\]
Then
\[
\boxed{n=mQ_m(n)+R_m(n),\qquad 0\le R_m(n)<m.}
\]
For \(n\ge2\), the 5UP Unit Procession has \(n=Y(n)Z(n)\) with \(Y(n)=\operatorname{LPF}(n)\) and \(Z(n)=n/Y(n)\); in this coordinate convention a prime \(n\) has \((Y,Z)=(n,1)\).

**Proof.** Euclidean division gives the first pair of identities. The least prime factor divides every integer \(n\ge2\), so its integer quotient reconstructs \(n\).  
**Scope:** Every \(n\ge0,m\ge2\) for quotient–remainder; every \(n\ge2\) for LPF coordinates.  
**Sources:** S06 (located generator audit and exact arithmetic model), S08 §1, S12 opening.

### PR-002-002 — Exact sawtooth and staircase transitions

**Classification:** Universal arithmetic identity.  
**Statement.** For \(m\ge2\), \(n\ge0\) and \(t\ge0\),
\[
\boxed{R_m(n+t)=(R_m(n)+t)\bmod m,}
\]
\[
\boxed{Q_m(n+t)=Q_m(n)+\left\lfloor\frac{R_m(n)+t}{m}\right\rfloor.}
\]
In particular,
\[
Q_m(n+1)-Q_m(n)={\bf1}_{R_m(n)=m-1},\qquad R_m(n+1)=(R_m(n)+1)\bmod m.
\]
**Proof.** Substitute \(n=mQ_m(n)+R_m(n)\) into \(n+t\) and divide the remainder-plus-displacement by \(m\).  
**Scope:** Every indicated natural \(m,n,t\).  
**Sources:** S06, S12 item 1.

### PR-002-003 — Floor pulse equals the divisibility indicator

**Classification:** Universal arithmetic identity.  
**Statement.** For \(q\ge1\) and \(a=p+d\ge1\), define
\[
B(q,p,d)=\left\lfloor\frac{a}{q}\right\rfloor-\left\lfloor\frac{a-1}{q}\right\rfloor.
\]
Then
\[
\boxed{B(q,p,d)={\bf1}_{q\mid a}.}
\]
The pulse at \(d\) has period \(q\), with strike phase \(d\equiv-p\pmod q\).

**Proof.** Consecutive nonnegative integer quotients increase by one precisely when the upper integer is a multiple of \(q\). Periodicity follows from divisibility modulo \(q\).  
**Scope:** \(q\ge1,\ p+d\ge1\).  
**Sources:** S06 exact arithmetic model, S08 §2, S09 floor-pulse declaration.

### PR-002-004 — Generator-window primality equivalence

**Classification:** Universal exact arithmetic theorem.  
**Statement.** Fix a prime \(p\ge3\) and \(1\le d<p\). Define
\[
H_p^{\rm all}(d)=\{q:\ q\text{ prime},\ q<p,\ q\mid p+d\},
\]
\[
H_p^{\rm dec}(d)=\{q\in H_p^{\rm all}(d):q^2\le p+d\},
\]
\[
S_p(d)=\prod_{q<p,\,q\text{ prime}}(1-B(q,p,d)).
\]
Then the following four conditions are equivalent:
\[
\boxed{p+d\text{ is prime}\iff H_p^{\rm dec}(d)=\varnothing
\iff H_p^{\rm all}(d)=\varnothing\iff S_p(d)=1.}
\]

**Proof.** If \(p+d\) is composite, it has a prime factor \(q\le\sqrt{p+d}\). Since \(p+d<2p<p^2\), this factor satisfies \(q<p\), hence belongs to both hit sets. Conversely, any \(q<p\) dividing \(p+d\) is a proper divisor, so the positive integer \(p+d\) is composite. The product is one exactly when each divisibility pulse is zero.  
**Scope:** Every prime \(p\ge3\), each \(1\le d<p\).  
**Sources:** S06, S08 §§3–4, S09 central survivor theorem.

### PR-002-005 — Hit multiplicity and the least owner

**Classification:** Universal exact finite-set identity.  
**Statement.** With the preceding definitions,
\[
\mu_p(d)=|H_p^{\rm all}(d)|
\]
counts the distinct preceding-prime generator strikes, and when \(\mu_p(d)>0\),
\[
\boxed{\operatorname{owner}_p(d)=\min H_p^{\rm all}(d)
=\operatorname{LPF}(p+d).}
\]
The complete hit set reconstructs the pair \((\mu_p(d),\operatorname{owner}_p(d))\) and the survivor indicator. The decision hit set reconstructs the survivor indicator.

**Proof.** Every prime factor of \(p+d\) is smaller than \(p\) when it contributes to its least composite divisor in the stated generator window; the minimum of the full hit set is consequently the least prime factor. Cardinality counts the strikes.  
**Scope:** Prime \(p\ge3\), \(1\le d<p\), and \(\mu_p(d)>0\) for the owner formula.  
**Sources:** S08 §§3–4, S09 definition order.

### PR-002-006 — Exact next-prime gap and successor sum/product

**Classification:** Universal arithmetic theorem using Bertrand's postulate.  
**Statement.** For prime \(p\ge3\), let
\[
g(p)=\min\{d:1\le d<p,\ S_p(d)=1\}.
\]
Then \(1\le g(p)<p\), and \(p+g(p)\) is the least prime strictly larger than \(p\). Moreover,
\[
\boxed{g(p)=1+\sum_{k=1}^{p-1}\prod_{j=1}^{k}(1-S_p(j)).}
\]
Thus
\[
\boxed{p_{\rm next}=p+1+\sum_{k=1}^{p-1}\prod_{j=1}^{k}(1-S_p(j)).}
\]

**Proof.** Bertrand's postulate supplies a prime in \((p,2p)\), so the finite survivor set is nonempty. PR-002-004 identifies survivors with primes. Every prefix product is one for \(k<g(p)\) and zero for \(k\ge g(p)\). Exactly \(g(p)-1\) summands equal one.  
**Scope:** All primes \(p\ge3\); the same finite formula directly gives \(g(2)=1\) using its empty prime-generator product.  
**Sources:** S06 exact arithmetic model, S08 §5, S09 next-prime gap.

### PR-002-007 — Exact expanding phase recurrence

**Classification:** Universal modular identity.  
**Statement.** Let \(p' =p+g\), where \(p\) is prime and \(0<g<p\). For each preceding prime \(q<p\), put \(r_q(p)=p\bmod q\), \(\delta_q(p)=(-p)\bmod q\), taking residues in \([0,q)\). Then
\[
\boxed{r_q(p')=(r_q(p)+g)\bmod q,\qquad
\delta_q(p')=(\delta_q(p)-g)\bmod q.}
\]
The newly introduced modulus \(p\) has
\[
\boxed{r_p(p')=g,\qquad\delta_p(p')=p-g.}
\]
**Proof.** Both phase equations follow by adding \(g\) modulo \(q\). For the appended modulus, \(p+g\equiv g\pmod p\) with \(0<g<p\), and \(-g\equiv p-g\pmod p\).  
**Scope:** All \(q<p\) prime and \(0<g<p\); in particular the genuine next-prime gap.  
**Sources:** S08 §7, S09 phase-state transitions.

### PR-002-008 — Injectivity of the domain-labelled expanding prime signature

**Classification:** Universal exact injectivity theorem.  
**Statement.** Define
\[
\Sigma(p)=\bigl(q,\ p\bmod q,\ (-p)\bmod q\bigr)_{q<p,\,q\text{ prime}}
\]
including its set of modulus labels. For prime \(p,r\),
\[
\boxed{\Sigma(p)=\Sigma(r)\implies p=r.}
\]

**Proof.** If \(p<r\), the prime \(p\) belongs to the modulus-label domain of \(\Sigma(r)\) and belongs to no modulus-label entry of \(\Sigma(p)\). Equality of labelled signatures therefore yields equality of their generating primes. The opposite strict order is symmetric.  
**Scope:** All prime inputs.  
**Sources:** S08 §8, S09 signature-domain proof.

### PR-002-009 — Fixed-wheel residue equivalence and a finite collision

**Classification:** Universal CRT periodicity and exact finite arithmetic example.  
**Statement.** For a finite set \(Q\) of pairwise coprime positive moduli, let \(W=\prod_{q\in Q}q\) and \(\sigma_Q(n)=(n\bmod q)_{q\in Q}\). Then
\[
\boxed{\sigma_Q(a)=\sigma_Q(b)\iff a\equiv b\pmod W.}
\]
For \(Q=\{2,3,5,7\}\), the distinct primes 19 and 229 satisfy
\[
\boxed{\sigma_Q(19)=\sigma_Q(229),\qquad 229-19=210=W.}
\]
The full two-record terminal gap history also agrees at source primes 11 and 17:
\[
\boxed{\Gamma(11)=\Gamma(17)=((\{2,3\},2,2),(\varnothing,0,\bot)).}
\]

**Proof.** CRT identifies simultaneous congruences with congruence modulo \(W\). For the finite histories, 12 has preceding-prime divisors 2 and 3; 18 has preceding-prime divisors 2 and 3; their next positions 13 and 19 are prime.  
**Scope:** All specified finite coprime modulus families, with the recorded concrete prime examples.  
**Sources:** S08 §§6, 8; S09 projection collision controls.

## Part B — Full modular signature, square bands, and finite prime-gap coverage

### PR-002-010 — Reflected factor-pair zeros

**Classification:** Universal factorization identity.  
**Statement.** If \(m=dq\), \(2\le d<m\) and \(q=m/d\ge2\), then the divisor column \(d\) in the full modular signature has quotient/remainder coordinate \((q,0)\), while column \(q\) has coordinate \((d,0)\). The two divisor labels agree exactly when \(m=d^2\).

**Proof.** Both coordinates follow from \(m=dq=qd\). Equality of labels is the equation \(d=q\).  
**Scope:** Every composite integer and each proper divisor \(d\ge2\).  
**Source:** S12 item 2.

### PR-002-011 — First new composite exclusion of a prime generator

**Classification:** Universal sieve identity.  
**Statement.** For every prime \(\ell\), its first composite multiple possessing \(\ell\) as least prime factor is \(\ell^2\). Every composite multiple \(\ell c\) with \(2\le c<\ell\) has a prime divisor smaller than \(\ell\).

**Proof.** Every such \(c\ge2\) has a prime factor \(q\le c<\ell\), yielding \(q\mid\ell c\). At \(\ell^2\), all prime factors equal \(\ell\), so its least prime factor is \(\ell\).  
**Scope:** Every prime \(\ell\).  
**Source:** S12 item 3.

### PR-002-012 — Exact primorial sieve on consecutive-prime square bands

**Classification:** Universal primality equivalence.  
**Statement.** Let \(p_k<p_{k+1}\) be consecutive primes and let \(W_k=\prod_{i=1}^k p_i\). For every integer \(m\) satisfying
\[
p_k^2\le m<p_{k+1}^2,
\]
there is an exact equivalence
\[
\boxed{m\text{ is prime}\iff\gcd(m,W_k)=1.}
\]

**Proof.** Every composite \(m\) in the band has a prime divisor \(\ell\le\sqrt m<p_{k+1}\), so \(\ell\mid W_k\). A prime \(m\) in the band is larger than \(p_k\), so it shares no prime factor with \(W_k\).  
**Scope:** Every pair of consecutive primes and every integer in the displayed square band.  
**Source:** S12 item 4.

### PR-002-013 — Quotient-band line and terminal triangle

**Classification:** Universal exact quotient–remainder identity.  
**Statement.** For any \(m\ge2\) and integer divisor label \(d\ge2\), the quotient is \(q=\lfloor m/d\rfloor\) precisely when
\[
\boxed{\frac m{q+1}<d\le\frac mq,\qquad r_d(m)=m-qd.}
\]
For labels in \(m/2<d\le m\), the quotient is one and \(r_d(m)=m-d\); the terminal label \(d=m\) has coordinate \((1,0)\).

**Proof.** The quotient-band interval is an equivalent rearrangement of \(q\le m/d<q+1\), and the remainder follows from Euclidean division.  
**Scope:** Every \(m\ge2\) and every divisor label \(2\le d\le m\).  
**Source:** S12 item 5.

### PR-002-014 — Exact composite coverage by proper prime-square zero sets

**Classification:** Universal finite-interval identity.  
**Statement.** Fix prime \(p\ge2\) and positive integer \(H\). For primes \(\ell\le\sqrt{p+H}\) define
\[
E_\ell(p,H)=\{t\in\{1,\ldots,H\}:\ell\mid p+t,\ \ell^2\le p+t\}.
\]
For \(1\le t\le H\),
\[
\boxed{p+t\text{ composite}\iff t\in\bigcup_{\ell\text{ prime},\,\ell^2\le p+H}E_\ell(p,H).}
\]
The individual exclusion count is exactly
\[
\boxed{|E_\ell(p,H)|=\max\!\left(0,
\left\lfloor\frac{p+H}{\ell}\right\rfloor-
\left\lfloor\frac{\max(p+1,\ell^2)-1}{\ell}\right\rfloor\right).}
\]

**Proof.** Every composite has a prime factor at most its square root, yielding a factor \(\ell\) with \(\ell^2\le p+t\). Conversely, \(\ell^2\le p+t\) and \(\ell\mid p+t\) give a proper composite factorization. The count follows from the number of multiples of \(\ell\) in the interval \([\max(p+1,\ell^2),p+H]\).  
**Scope:** Every prime \(p\ge2\), integer \(H\ge1\), and relevant prime \(\ell\).  
**Source:** S12 theorem-to-investigate section (the composite-coverage equivalence and count have their explicit arithmetic proofs there).

### PR-002-015 — Exact finite-interval first-prime certificate

**Classification:** Universal conditional arithmetic theorem.  
**Statement.** With the preceding \(E_\ell(p,H)\),
\[
\boxed{\left|\bigcup_{\ell}E_\ell(p,H)\right|<H
\iff\exists\,1\le t\le H\text{ with }p+t\text{ prime}.}
\]
Equivalently for prime \(p\),
\[
\boxed{\left|\bigcup_{\ell}E_\ell(p,H)\right|<H
\iff p_{\rm next}-p\le H.}
\]

**Proof.** PR-002-014 partitions the interval \(\{1,\ldots,H\}\) into the composite positions represented by the union and the prime positions represented by the complement. Strictly fewer than \(H\) composite positions is equivalent to a nonempty prime-position complement.  
**Scope:** Every prime \(p\ge2\), integer \(H\ge1\).  
**Source:** S12 precise-theorem section.

### PR-002-016 — Two exact finite prime-gap configurations

**Classification:** Finite exact arithmetic.  
**Statement.** The consecutive primes 23 and 29 have exact gap 6: the intervening integers 24, 25, 26, 27, 28 are composite, with exhibited divisors 2, 5, 2, 3 and 2 respectively.

For the generator primes \(2,3,5,7\), every integer from 200 through 208 has a divisor in that set, with the ordered witnesses
\[
\boxed{(2,3,2,7,2,5,2,3,2).}
\]
The generator set therefore admits a run of nine consecutive obstructed positions and a consecutive-survivor spacing of at least 10 in its periodic wheel.

**Proof.** Direct division verifies each listed factor, and the endpoints 23 and 29 pass complete square-root primality testing. The integers 199 and 209 are coprime to 210 and bound the displayed blocked run.  
**Scope:** The displayed finite integers and the wheel modulo 210.  
**Source:** S12 exact examples and phase comparison.

## Part C — Complementary-pair and owner-incidence identities

### PR-002-017 — Exact modulo-two additive representation

**Classification:** Universal arithmetic equivalence.  
**Statement.** For nonnegative integers \(a,b\), the odd integers \(u=2a+1\) and \(v=2b+1\) satisfy
\[
\boxed{u+v=2(a+b+1).}
\]
In quotient–remainder coordinates modulo 2, addition has the exact carry law
\[
\boxed{(a,1)\oplus(b,1)=(a+b+1,0).}
\]
Let \(A=\{a\ge1:2a+1\text{ is prime}\}\). For any \(n\ge3\), the even integer \(2n\) is a sum of two odd primes exactly when \(n-1\in A+A\). Thus the assertion that every even integer at least six is a sum of two primes is equivalent to
\[
\boxed{A+A=\{2,3,4,\ldots\}.}
\]

**Proof.** Expand \((2a+1)+(2b+1)\) and divide by two. A pair of odd primes at least three yields \(a,b\in A\), and conversely any such \(a,b\) yields an odd-prime representation.  
**Scope:** All \(a,b\ge0\) for addition; all \(n\ge3\) for the prime representation correspondence.  
**Source:** S11 fixed mathematical target and quoted project note P1.

### PR-002-018 — Reflected odd-endpoint forbidden residue phases

**Classification:** Universal modular identity.  
**Statement.** Fix \(n\ge3\), \(1\le a\le n-2\), and the complementary odd endpoints
\[
u=2a+1,\qquad v=2n-2a-1.
\]
For an odd prime \(\ell\), the two divisibility conditions are
\[
\boxed{\ell\mid u\iff a\equiv-2^{-1}\pmod\ell,}
\]
\[
\boxed{\ell\mid v\iff a\equiv n-2^{-1}\pmod\ell.}
\]
The two residue classes coincide exactly when
\[
\boxed{\ell\mid n.}
\]

**Proof.** Multiply the two endpoint divisibility congruences by the inverse of 2 modulo odd \(\ell\). Equality of the two classes is congruence of their difference \(n\) to zero.  
**Scope:** Every \(n\ge3\), admissible \(a\), and odd prime \(\ell\).  
**Source:** S11 item 2.

### PR-002-019 — Incidence, redundancy and survivor conservation

**Classification:** Universal exact finite-set identity.  
**Statement.** Let \(T\) be a finite set of admissible physical candidates, and let \(k(x)\) count the distinct proper certification-prime obstructions of candidate \(x\), counting a prime that hits both endpoints once. Define
\[
K=|T|,\quad I=\sum_{x\in T}k(x),\quad
P=\sum_{x\in T}\max(k(x)-1,0),\quad
G=|\{x\in T:k(x)=0\}|.
\]
Then
\[
\boxed{K+P=I+G.}
\]
Equivalently, with \(B=|\{x:k(x)>0\}|\),
\[
\boxed{B=I-P,\qquad K=B+G.}
\]

**Proof.** At each candidate \(x\),
\[
1+\max(k(x)-1,0)=k(x)+{\bf1}_{k(x)=0}.
\]
Summing proves the identity and its two decompositions.  
**Scope:** Every finite candidate carrier with a finite set of distinct proper obstructions at each member.  
**Sources:** S04 exact incidence identity, S07 shared mathematical contract, S10 S03, S11 item 6.

### PR-002-020 — Independent upper/lower budget criterion

**Classification:** Universal conditional survivor theorem.  
**Statement.** For a finite physical candidate set \(T\), suppose certified quantities \(U,L\) satisfy
\[
I\le U,\qquad L\le P,\qquad U<K+L.
\]
Then
\[
\boxed{G\ge1.}
\]

**Proof.** PR-002-019 gives \(G=K+P-I\). The premises yield \(G\ge K+L-U>0\). As an integer cardinality, \(G\ge1\).  
**Scope:** Every finite carrier and every pair of independently justified bounds satisfying the three hypotheses.  
**Source:** S07 shared mathematical contract; S10 S03.

### PR-002-021 — Exact one-step sliding-window conservation

**Classification:** Universal finite-sum identity.  
**Statement.** For a fixed target midpoint \(M\), let \(m_M(R)\) be the number of distinct proper obstructing primes at radius \(R\), and define for valid length \(L\)
\[
I_M(a,L)=\sum_{R=a}^{a+L-1}m_M(R).
\]
For two consecutive valid windows,
\[
\boxed{I_M(a+1,L)+m_M(a)=I_M(a,L)+m_M(a+L).}
\]
The same equality holds after replacing the summand \(m_M(R)\) by \(\max(m_M(R)-1,0)\) or by \({\bf1}_{m_M(R)=0}\).

**Proof.** Expand each finite sum and cancel all terms corresponding to shared window members. The departing radius \(a\) and arriving radius \(a+L\) give the displayed equality.  
**Scope:** Every fixed \(M\) and adjacent radius windows both contained in the valid offset domain.  
**Source:** S07 SOL boundary-update assignment (elementary exact identity with direct proof).

### PR-002-022 — Exact sliding-window coverage weights and double count

**Classification:** Universal combinatorial identity.  
**Statement.** For \(M\ge2\), use the full radius carrier \(0\le R\le M-2\). Fix \(1\le L\le M-1\), and consider all \(M-L\) length-\(L\) windows whose lower endpoint is a consecutive integer \(a\in\{2,\ldots,M-L+1\}\). The number of these windows containing a radius \(R\) is
\[
\boxed{c(M,L,R)=\min\{L,M-L,M-R-1,R+1\}.}
\]
These weights satisfy
\[
\boxed{1\le c(M,L,R)\le\min(L,M-L),\qquad
\sum_{R=0}^{M-2}c(M,L,R)=L(M-L).}
\]
For every predicate \(W(R)\) on the radius carrier,
\[
\boxed{\sum_{\text{starts }a}|\{R\text{ in window }a:W(R)\}|
=\sum_{\substack{0\le R\le M-2\\W(R)}}c(M,L,R).}
\]

**Proof.** A window includes a radius \(R\) exactly when its start lies in the intersection of an interval of \(L\) permitted starts with the full range of \(M-L\) starts. Counting that intersection gives the minimum formula. Counting the incidences \((a,R)\) by windows gives \(L(M-L)\); counting by radius yields the sum of \(c\). Restricting to \(W(R)\) gives the final double count.  
**Scope:** Every integer \(M\ge2\) and \(1\le L\le M-1\).  
**Source:** S10 S02 coverage consequences of `LPFSlidingCoverageExact` (arithmetic derivation supplied here).

### PR-002-023 — Canonical binomial multiplicity identity

**Classification:** Universal combinatorial identity.  
**Statement.** For \(c\in\mathbb N\), \(k\ge1\),
\[
\boxed{c\binom{k}{2}=c(k-1)+c\binom{k-1}{2}.}
\]
Equivalently, with natural truncated subtraction \(k\mathbin{\dotminus}1\),
\[
\boxed{c\binom{k}{2}=c(k\mathbin{\dotminus}1)+c\binom{k\mathbin{\dotminus}1}{2}}
\]
for every natural \(k\), including \(k=0\).

**Proof.** For \(k\ge1\), Pascal's identity gives \(\binom{k}{2}=\binom{k-1}{1}+\binom{k-1}{2}\). Multiplication by \(c\) gives the formula. At \(k=0\), each term is zero.  
**Scope:** All \(k,c\in\mathbb N\).  
**Source:** S10 S02 owner-multiplicity cancellation formula.

### PR-002-024 — Cube-root roughness gives prime/semiprime endpoints

**Classification:** Universal finite-domain arithmetic theorem.  
**Statement.** Let \(E\ge14\) be even, \(U=\lfloor3E/4\rfloor\), and \(z\) the integer satisfying \(z^3\le U<(z+1)^3\). Let
\[
\mathcal R_E=\left\{q:\left\lceil\frac E4\right\rceil\le q<\frac E2,\quad
\operatorname{LPF}(q)>z,\quad \operatorname{LPF}(E-q)>z\right\}.
\]
For every \(q\in\mathcal R_E\), each endpoint \(q,E-q\) is prime or semiprime (counting prime factors with multiplicity).

**Proof.** Both endpoints lie in \([2,U]\). Every prime factor of either is at least \(z+1\). An endpoint with three prime factors counting multiplicity would be at least \((z+1)^3>U\). Therefore each endpoint has total prime-factor count one or two.  
**Scope:** All even \(E\ge14\) and the displayed restricted interval and roughness conditions.  
**Source:** S10 S04 roughness/semiprime owner arithmetic.

### PR-002-025 — Exact prime/semiprime state conservation

**Classification:** Universal finite-set accounting identity.  
**Statement.** Partition \(\mathcal R_E\) by endpoint status into counts \(PP,PS,SP,SS\), each endpoint being prime or semiprime under PR-002-024. Define \(R_0=|\mathcal R_E|\) and \(I_{\rm coord}=PS+SP+2SS\). Then
\[
\boxed{R_0=PP+PS+SP+SS,}
\]
\[
\boxed{R_0-I_{\rm coord}=PP-SS.}
\]
In particular,
\[
\boxed{I_{\rm coord}<R_0\iff PP>SS\implies PP\ge1.}
\]

**Proof.** The four classifications form a disjoint partition. Substitution and cancellation give \(R_0-I_{\rm coord}=PP-SS\); strict positivity implies an integer count \(PP\ge1\).  
**Scope:** Every even \(E\ge14\) with \(\mathcal R_E\) as defined.  
**Source:** S10 S04 exact ledgers.

## Part D — Positive lower bound along an infinite midpoint family

### PR-002-026 — Linear nested-prior correction lower bound

**Classification:** Infinite-family arithmetic theorem.  
**Statement.** Let \(T(M)=\operatorname{totalNestedPriorCorrectionVolume}(M)\) with each physical offset obstructed by \(k\) distinct generator primes contributing
\[
\binom{\max(k-1,0)}{2}
\]
to \(T(M)\), as in the source's signed-prior ledger. For every positive integer \(t\), set \(M=30t\), \(E=60t\). Then
\[
\boxed{T(30t)\ge t=\frac E{60}.}
\]

**Proof.** Consider the \(t\) distinct eligible offsets \(R_j=30j\) for \(0\le j<t\). Their endpoints are
\[
M-R_j=30(t-j)\ge30,\qquad M+R_j=30(t+j)\ge30.
\]
Each endpoint is divisible by 2, 3 and 5. These three distinct primes lie within the generator cutoff because \(5\le\lfloor\sqrt{60t}\rfloor\), and each is strictly smaller than each endpoint. Consequently \(k(R_j)\ge3\), so its nested-prior contribution is at least \(\binom22=1\). Summing the \(t\) selected nonnegative contributions gives \(T(30t)\ge t\).

**Concrete finite instance.** For \(t=1000\), \(M=30{,}000\),
\[
\boxed{T(30{,}000)\ge1000.}
\]
**Scope:** Every integer \(t\ge1\); source-defined nested-prior correction volume.  
**Source:** S04, “An elementary obstruction to the claimed positive triple bound.”

## Part E — Source-reported exact finite audits and extremal records

### PR-002-027 — Complete small-range combined-window and primality audit

**Classification:** Source-reported finite validation.  
**Statement.** The September 9 window-analysis package records the following executed cross-checks:

- Primality testing compared against an independent sieve for every integer \(0\le n\le50{,}000\).
- Both individual window minima and the combined minimum compared with exhaustive sieve enumeration for every even \(4\le N\le5000\).
- Six supplied large-window peak pairs were independently reconstructed through the winning width, checking both endpoint and midpoint orientations.
- The largest of the six reproduced normalized coefficients was
\[
\boxed{\kappa(N)=\frac{W(N)}{(\ln N)^2}\approx2.414539849154675643}
\]
at \(N=100000853606\), with exact combined width \(W(N)=1549\).

The combined width is defined, for an even target with a prime-pair representation, by
\[
W(N)=\min_{\substack{p+q=N\\p\le q\\p,q\text{ prime}}}\min\!\left(p,\frac N2-p\right).
\]
The source-reported comparison of prime-pair widths uses exact integers and deterministic bounded primality tests; its normalized coefficient is a high-precision numerical real evaluation.

**Scope:** The stated finite integer ranges and the six supplied extremal target records.  
**Sources:** S04 opening and S05 “Performance and validation.”

### PR-002-028 — Exact bounded source-generator coordinate validation

**Classification:** Source-reported finite exact audit.  
**Statement.** The located 5UP baseplate and modular generator functions were executed and checked independently on:

- **4,999** baseplate integer rows \(X=2,\ldots,5000\), using trial division to verify least prime factors and quotients;
- **39,745** modular coordinate rows for \(p\in\{2,3,5,7,17,37,79,113\}\), across the source's configured ranges through \(X=5000\).

The report records agreement of the checked quotient/remainder identities and least factors. The generator data convention uses \((X,Y,Z)=(p,p,1)\) for prime \(X=p\). The explicit sample includes
\[
(X,Y,Z,W_{17},V_{17})=(289,17,17,17,0).
\]

**Scope:** The enumerated finite generator-function tests.  
**Source:** S06, “Located dataset: findings that update this plan.”

### PR-002-029 — Finite restricted-interval experiment record

**Classification:** Source-reported finite integer census.  
**Statement.** The September 12 coordination checkpoint records a restricted-terminal-interval scan of **4,999,994 even targets**, from \(E=14\) through \(E=10{,}000{,}000\). The recorded zero-pair targets in the restricted interval \(\lceil E/4\rceil\le q<E/2\) were
\[
\boxed{E\in\{14,22,38,86\}.}
\]
The checkpoint also records a separate finite **101,303-target** test of the stricter \(PP>SS\) inequality, with nonpositive margins at
\[
\boxed{E\in\{14,22,34,38,74,80,86\}.}
\]

**Scope:** The complete source-reported restricted-target census and the explicitly described 101,303-target research sample.  
**Source:** S10 S01, S04 and S06 evidence inventory.

## Cross-source exact relations

**C-002-A — Prime-generator hit sets and quotient-phase zeros.** PR-002-002, PR-002-003 and PR-002-004 identify every one-endpoint generator strike simultaneously as a remainder zero, a floor-pulse increment, and membership in a prime-divisor hit set. Their common arithmetic condition is \(q\mid p+d\), with square-root decision completeness on the stated generator window.

**C-002-B — Prime-square activation and generator-window completeness.** PR-002-011 and PR-002-012 give fixed prime-square bands; PR-002-004 gives the dynamically growing generator interval. Both realize the same least-prime-factor square-root certificate using different generator-index conventions.

**C-002-C — Paired modular phases and multiplicity accounting.** PR-002-018 supplies the two exact reflected forbidden residue classes. PR-002-019 counts their properly interpreted distinct prime strikes and their incidence multiplicities at finite physical positions.

**C-002-D — Local source windows and exact sliding coverage.** PR-002-019 through PR-002-022 connect each finite physical survivor count to incidence/excess accounting and exact frequency weights under window translation.

## Batch completion register

- **Assigned source occurrences:** 12 of 12 read and indexed.
- **Recorded results:** PR-002-001 through PR-002-029.
- **Universal exact arithmetic and finite-set theorems:** PR-002-001–025.
- **Infinite-family lower bound:** PR-002-026.
- **Source-reported bounded computational records:** PR-002-027–029.
- **Cross-source exact relations:** C-002-A through C-002-D.
- **Output file:** `ProjectReview/Batches/Batch_002_Verified_Arithmetic.md`.
