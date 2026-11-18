# Batch 005 — Verified Arithmetic and Theorems

**Project:** 5UP ProjectReview  
**Batch ID:** 005 / 057  
**Source date:** 2026-09-15  
**Source population:** Twelve LedgerLog Markdown records assigned in the project batch manifest  
**Recorded source size:** 21,909 bytes  
**Mathematical scope:** Universal arithmetic identities, finite-map/forest theorems, conditional constructions, and source-reported exact finite audits

## Source register

- **S01:** [Lean_PrimeSource_PrimeAnchor_Bridge_2026-09-15__lib-ae75afc3.md](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view) — `LedgerLog/2026-09-15/`
- **S02:** [Lean_Global_Translation_Injectivity_Extremal_Bridge_2026-09-15__lib-6addddd5.md](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view) — `LedgerLog/2026-09-15/`
- **S03:** [Lean_Linked_Return_Cover_2026-09-15__lib-1dcc25d3.md](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view) — `LedgerLog/2026-09-15/`
- **S04:** [Lean_Canonical_Anchor_Escalation_2026-09-15__lib-1fbb22c2.md](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view) — `LedgerLog/2026-09-15/`
- **S05:** [Lean_Forward_Prime_Birth_Reflected_Owner_2026-09-15__lib-b621f20c.md](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view) — `LedgerLog/2026-09-15/`
- **S06:** [Lean_Forward_Birth_Candidate_Fix_2026-09-15__lib-79b9c1dc.md](https://drive.google.com/file/d/1Wx2imBX28LCBPcb0MxbaAN7tfB47G_vM/view) — `LedgerLog/2026-09-15/`
- **S07:** [Lean_Prime_Birth_Target_Phase_Cover_2026-09-15__lib-f79e0e70.md](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view) — `LedgerLog/2026-09-15/`
- **S08:** [Lean_Totient_Prime_Birth_Bridge_2026-09-15__lib-84f2877e.md](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view) — `LedgerLog/2026-09-15/`
- **S09:** [Lean_Canonical_Owner_Persistence_2026-09-15__lib-a8bfcbe2.md](https://drive.google.com/file/d/1DkQNqZBbm1bu2obJkIWwF7OT9T8Ksh4R/view) — `LedgerLog/2026-09-15/`
- **S10:** [Lean_Canonical_Forest_Deduplicated_Credit_2026-09-15__lib-25840f45.md](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view) — `LedgerLog/2026-09-15/`
- **S11:** [Lean_Canonical_Basin_Capacity_Test_2026-09-15__lib-d0451bf0.md](https://drive.google.com/file/d/17KKoYnIDNL81vDp95m78-tR2jfmMGfUW/view) — `LedgerLog/2026-09-15/`
- **S12:** [Lean_Canonical_SmallPartner_Descent_2026-09-15__lib-3247b6cb.md](https://drive.google.com/file/d/1GX_1YcIPpd7pM3DQR2kfUJ-B4hAgaLgb/view) — `LedgerLog/2026-09-15/`


## Conventions and domains

Fix an even target \(E=2M\), \(M\ge3\). A *prime source* \(P\) is a prime with \(P\le M\); in the odd-source arithmetic of this batch, \(P\ge3\). Its *complement* is \(Q=E-P\). A *single-active-owner complement* is composite and has one distinct active odd prime factor \(r\le\lfloor\sqrt E\rfloor\). Extract its full \(r\)-adic power \(A=r^a\), giving \(Q=AS\), \(r\nmid S\). The *non-prime-power branch* has \(S>1\), where \(S\) is prime.

For that branch define the *translated target* \(T=P+S\). Let \(q_0\) be the least prime \(q\le T/2\) with \(T-q\) prime. Define its *canonical large anchor* \(H=T-q_0\) and the *linked return complement* \(R=E-H\). A *canonical continuation* is an edge whose destination source remains inside its explicitly specified prime-source class.

Here \(\omega(n)\) counts distinct prime factors and \(\Omega(n)\) counts prime factors with multiplicity. An *active owner* counts a prime divisor in the chosen proper-generator set once. Finite counts are given with their recorded source population and exact arithmetic relations.

---

## Established mathematical records

### PR-005-001 — Single-active-owner cofactor decomposition

**Classification:** Universal arithmetic classification  
**Scope / hypotheses:** Composite complements with exactly one distinct active odd prime divisor

**Statement:** For an even target \(E=2M\), an odd prime source \(P\le M\), and composite \(Q=E-P\), suppose precisely one odd prime \(r\le\lfloor\sqrt E\rfloor\) divides \(Q\). Write
\[
Q=r^aS,\quad a\ge1,\quad r\nmid S.
\]
Then
\[
\boxed{S=1\quad\text{or}\quad (\operatorname{Prime}(S)\ \land\ S>\sqrt E).}
\]

**Proof / exact derivation:** Every prime divisor of \(S\) exceeds \(\sqrt E\) by the unique-active-prime hypothesis. If \(S\) contained two prime factors with multiplicity, their product would exceed \(E\), whereas \(S\le Q<E\). Therefore positive \(S\) has either zero or one prime factor.

**Sources:** [S01](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view), [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-002 — Prime terminal factor is located below the midpoint

**Classification:** Universal arithmetic bound  
**Scope / hypotheses:** The non-prime-power branch of PR-005-001

**Statement:** When \(S\) is prime in \(Q=r^aS\),
\[
\boxed{\sqrt E<S<E/3<M.}
\]

**Proof / exact derivation:** \(r\) is an odd prime, hence \(r^a\ge3\). Thus \(3S\le r^aS=Q=E-P<E\). Since \(E=2M\), \(E/3=2M/3<M\).

**Sources:** [S01](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view), [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-003 — Translated target is a prime pair

**Classification:** Universal arithmetic construction  
**Scope / hypotheses:** Non-prime-power branch with odd prime \(P,S\)

**Statement:** Define \(T=P+S\). Then \(T\) is even and
\[
\boxed{T=P+S,\quad \operatorname{Prime}(P),\quad\operatorname{Prime}(S).}
\]

**Proof / exact derivation:** Both \(P\) and \(S\) are odd primes: \(P\) is the source, and \(S>\sqrt E\ge2\). Their sum is even, and the pair is a prime decomposition of \(T\).

**Sources:** [S01](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view), [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view).

### PR-005-004 — Translation distance and divisibility

**Classification:** Universal arithmetic identity  
**Scope / hypotheses:** Translation \(T=P+S\) with \(E-P=A S\), \(A=r^a\ge3\)

**Statement:** The target displacement is
\[
\boxed{E-T=(A-1)S.}
\]
In particular, \(S\mid(E-T)\) and \(2S\mid(E-T)\).

**Proof / exact derivation:** Subtract \(P+S\) from \(E=P+AS\). Since \(r\) is odd, \(A\) is odd and \(A-1\) is even.

**Sources:** [S01](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view), [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view).

### PR-005-005 — Translated target scale compression

**Classification:** Universal conditional bound  
**Scope / hypotheses:** Odd primes \(P,S\), \(P\le M=E/2\), \(E=P+AS\), odd \(A\ge3\)

**Statement:** The translated even target satisfies
\[
\boxed{T=P+S<\frac{2E}{3}.}
\]

**Proof / exact derivation:** The lower-source condition gives \(P\le AS\). Therefore
\[
\frac{T}{E}=\frac{P+S}{P+AS}\le\frac{A+1}{2A}\le\frac23.
\]
Equality in the first inequality requires \(P=AS\), whereas \(P\) is prime and \(AS\) is composite for \(A\ge3\), \(S>1\). The resulting bound is strict.

**Sources:** [S01](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view), [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view).

### PR-005-006 — Large-prime divisor uniqueness below a bound

**Classification:** Universal arithmetic theorem  
**Scope / hypotheses:** Positive integers \(D<E\) and primes \(S_1,S_2>\sqrt E\)

**Statement:** If both primes divide \(D\), then
\[
\boxed{S_1=S_2.}
\]

**Proof / exact derivation:** Distinct prime divisors have product dividing \(D\). Distinct \(S_1,S_2>\sqrt E\) yield \(S_1S_2>E>D\). Hence the two prime divisors coincide.

**Sources:** [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view).

### PR-005-007 — Global injectivity of the translated target map

**Classification:** Universal arithmetic injection  
**Scope / hypotheses:** Fixed even \(E\) and all non-prime-power edges \(P\mapsto T=P+S\) with prime \(S>\sqrt E\)

**Statement:** For two edges with \(T_1=T_2\),
\[
\boxed{S_1=S_2,\qquad P_1=P_2.}
\]

**Proof / exact derivation:** For each edge, \(S_i\mid E-T_i\) and \(0<E-T_i<E\). Under equal translated targets, both \(S_i\) divide the same \(D=E-T\). PR-005-006 gives \(S_1=S_2\). Subtract from \(T=P_i+S_i\) to obtain \(P_1=P_2\).

**Sources:** [S01](https://drive.google.com/file/d/113WhJkliNwPuFaTGbr1COadb5H3yKfJX/view), [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view).

### PR-005-008 — Canonical least-partner extremal comparison

**Classification:** Universal arithmetic inequality  
**Scope / hypotheses:** A translated target \(T=P+S\) and its least prime partner \(q_0\le T/2\)

**Statement:** Put \(h=\min(P,S)\) and \(H=T-q_0\). Then
\[
\boxed{q_0\le h,\qquad H\ge\max(P,S).}
\]

**Proof / exact derivation:** The prime \(h\) is a valid lower Goldbach partner of \(T\). The least such partner \(q_0\) satisfies \(q_0\le h\). Subtraction from \(T\) reverses the inequality.

**Sources:** [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view), [S03](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view), [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view).

### PR-005-009 — Canonical anchor displacement

**Classification:** Universal arithmetic identity  
**Scope / hypotheses:** \(T=P+S=H+q_0\) in PR-005-008

**Statement:** The canonical anchor satisfies
\[
\boxed{H-P=S-q_0\ge0.}
\]

**Proof / exact derivation:** Rearrange the two representations of \(T\); then use \(q_0\le S\).

**Sources:** [S03](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view), [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view), [S09](https://drive.google.com/file/d/1DkQNqZBbm1bu2obJkIWwF7OT9T8Ksh4R/view).

### PR-005-010 — Canonical anchor fixed point

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Same variables as PR-005-009

**Statement:** \[
\boxed{H=P\iff q_0=S.}
\]

**Proof / exact derivation:** From \(H-P=S-q_0\), equality of either side to zero is equivalent to equality on the other side.

**Sources:** [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view).

### PR-005-011 — Strict upward canonical escalation

**Classification:** Universal finite-order theorem  
**Scope / hypotheses:** A finite sequence of internal M1 sources \(P_j<M\) with canonical destinations \(P_{j+1}=H_j\) in the same class and \(H_j>P_j\)

**Statement:** \[
\boxed{P_0<P_1<\cdots<P_k<M.}
\]
Any such sequence contains at most \(M-1\) distinct positive integer source states.

**Proof / exact derivation:** PR-005-009 gives weak increase; the stated hypothesis gives strict increase at each internal edge. A strict increasing sequence of integers below \(M\) consists of distinct entries and has finite length.

**Sources:** [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view).

### PR-005-012 — Linked return complement formula

**Classification:** Universal arithmetic identity  
**Scope / hypotheses:** Bridge \(E-P=AS\), translated target \(T=P+S=H+q_0\)

**Statement:** Put \(R=E-H\). Then
\[
\boxed{R=(A-1)S+q_0.}
\]

**Proof / exact derivation:** Use \(H=P+S-q_0\) and \(E=P+AS\); subtraction yields the identity.

**Sources:** [S03](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view).

### PR-005-013 — Linked return prime-witness construction

**Classification:** Universal conditional existence theorem  
**Scope / hypotheses:** An edge in PR-005-012 with prime canonical anchor \(H\)

**Statement:** If \(R=E-H\) is prime, then
\[
\boxed{E=H+R}
\]
is a prime-pair representation of \(E\).

**Proof / exact derivation:** \(H\) is prime by its definition as a Goldbach partner for \(T\). If \(R\) is prime, the defining identity \(R=E-H\) supplies the claimed sum.

**Sources:** [S03](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view).

### PR-005-014 — Linked return owner residues

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Positive prime \(d\) dividing the return complement \(R=E-H=(A-1)S+q_0\)

**Statement:** \[
\boxed{d\mid R\iff H\equiv E\pmod d\iff (A-1)S+q_0\equiv0\pmod d.}
\]

**Proof / exact derivation:** These are the three equivalent forms of the exact identity \(R=E-H=(A-1)S+q_0\).

**Sources:** [S03](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view).

### PR-005-015 — Canonical original-owner persistence

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** An original odd prime owner \(r\mid(E-P)\), with prime anchors \(P,H\)

**Statement:** \[
\boxed{r\mid(E-H)\iff r\mid(H-P)\iff 2r\mid(H-P).}
\]

**Proof / exact derivation:** Subtract \(E-P\) from \(E-H\) to obtain the signed difference \(P-H\). As \(P,H\) are odd, \(H-P\) is even. For odd prime \(r\), coprimality \(\gcd(2,r)=1\) upgrades divisibility by \(r\) to divisibility by \(2r\).

**Sources:** [S09](https://drive.google.com/file/d/1DkQNqZBbm1bu2obJkIWwF7OT9T8Ksh4R/view).

### PR-005-016 — Terminal-partner phase criterion for persistence

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Same setting as PR-005-015, with \(H-P=S-q_0\)

**Statement:** \[
\boxed{r\mid(E-H)\iff 2r\mid(S-q_0).}
\]

**Proof / exact derivation:** Substitute \(H-P=S-q_0\) into PR-005-015.

**Sources:** [S09](https://drive.google.com/file/d/1DkQNqZBbm1bu2obJkIWwF7OT9T8Ksh4R/view), [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view).

### PR-005-017 — Same unique active owner on an internal continuation

**Classification:** Universal conditional classification  
**Scope / hypotheses:** Canonical destination remains a single-active-owner complement and original \(r\) belongs to the target active-prime generator set

**Statement:** The unique active owner of \(E-H\) equals original owner \(r\) exactly when
\[
\boxed{2r\mid(S-q_0).}
\]

**Proof / exact derivation:** PR-005-016 characterizes preservation of divisibility by \(r\). The destination has exactly one active prime divisor, so the preserved divisor is its unique active owner.

**Sources:** [S09](https://drive.google.com/file/d/1DkQNqZBbm1bu2obJkIWwF7OT9T8Ksh4R/view), [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view).

### PR-005-018 — Canonical small-partner order

**Classification:** Universal arithmetic inequality  
**Scope / hypotheses:** \(T=P+S=H+q_0\) with \(q_0\) the least prime partner

**Statement:** \[
\boxed{q_0\le\min(P,S)\le P,\qquad H\ge\max(P,S)\ge P.}
\]

**Proof / exact derivation:** Apply PR-005-008 and \(\min(P,S)\le P\le\max(P,S)\).

**Sources:** [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view), [S12](https://drive.google.com/file/d/1GX_1YcIPpd7pM3DQR2kfUJ-B4hAgaLgb/view).

### PR-005-019 — Small-partner fixed point

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Same setting as PR-005-018

**Statement:** \[
\boxed{q_0=P\iff H=S.}
\]

**Proof / exact derivation:** From \(P+S=H+q_0\), rearrange to \(P-q_0=H-S\). Equality holds simultaneously on the two sides.

**Sources:** [S12](https://drive.google.com/file/d/1GX_1YcIPpd7pM3DQR2kfUJ-B4hAgaLgb/view).

### PR-005-020 — Strict small-partner descent

**Classification:** Universal finite-order theorem  
**Scope / hypotheses:** A sequence of internal M1 sources with \(P_{j+1}=q_{0,j}<P_j\)

**Statement:** \[
\boxed{P_0>P_1>\cdots>P_k\ge2.}
\]
Its entries are distinct and the total number of strict steps is at most \(P_0-2\).

**Proof / exact derivation:** Each strict step decreases a positive integer prime source by at least one. The prime-source lower bound is 2. Summing the positive decreases gives the length bound.

**Sources:** [S12](https://drive.google.com/file/d/1GX_1YcIPpd7pM3DQR2kfUJ-B4hAgaLgb/view).

### PR-005-021 — Forward prime-birth criterion

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Each integer \(n\ge2\)

**Statement:** \[
\boxed{\operatorname{Prime}(n)\iff \forall q\text{ prime},\ (q<n\implies q\nmid n).}
\]

**Proof / exact derivation:** A prime has positive divisors 1 and itself. A composite integer has a prime divisor strictly below itself. This characterizes the introduction of a new prime-zero row.

**Sources:** [S05](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-022 — Reflected owner target-phase congruence

**Classification:** Universal modular equivalence  
**Scope / hypotheses:** Even target \(E\), integer source \(P\), prime modulus \(r\)

**Statement:** \[
\boxed{r\mid(E-P)\iff P\equiv E\pmod r.}
\]

**Proof / exact derivation:** \(r\mid(E-P)\) is the definition of congruence of \(P\) and \(E\) modulo \(r\).

**Sources:** [S05](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view), [S07](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-023 — Same-owner spacing for odd prime births

**Classification:** Universal arithmetic theorem  
**Scope / hypotheses:** Distinct odd primes \(P_1,P_2\) with a common odd prime reflected owner \(r\mid(E-P_i)\)

**Statement:** \[
\boxed{2r\mid(P_2-P_1).}
\]

**Proof / exact derivation:** Subtract the two multiples \(E-P_i\) to obtain \(r\mid(P_2-P_1)\). The difference of two odd primes is even, and \(r\) is odd.

**Sources:** [S05](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view), [S06](https://drive.google.com/file/d/1Wx2imBX28LCBPcb0MxbaAN7tfB47G_vM/view).

### PR-005-024 — Adjacent birth half-gap divisibility

**Classification:** Universal arithmetic theorem  
**Scope / hypotheses:** Consecutive odd primes \(P_1<P_2\), \(g=P_2-P_1\), and common odd reflected owner \(r\)

**Statement:** \[
\boxed{r\mid g/2.}
\]

**Proof / exact derivation:** The even gap \(g\) satisfies \(2r\mid g\) by PR-005-023. Divide the integer relation by 2.

**Sources:** [S05](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view), [S06](https://drive.google.com/file/d/1Wx2imBX28LCBPcb0MxbaAN7tfB47G_vM/view).

### PR-005-025 — Gap-dependent repeated-owner candidate set

**Classification:** Universal conditional restriction  
**Scope / hypotheses:** Adjacent odd prime births with gap \(g\) and fixed target \(E\)

**Statement:** Any odd prime owner \(r\) shared by the two composite complements belongs to
\[
\boxed{\mathcal R(E,g)=\{r\text{ odd prime}:r\mid g/2,\ r\nmid E\}.}
\]

**Proof / exact derivation:** The first condition follows from PR-005-024. For prime sources \(P_i\), \(r\mid E\) and \(r\mid(E-P_i)\) would give \(r\mid P_i\), forcing \(r=P_i\). A common owner of two distinct sources therefore divides neither source's target simultaneously.

**Sources:** [S05](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view), [S07](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view).

### PR-005-026 — Coalesced prime-source singleton

**Classification:** Universal arithmetic theorem  
**Scope / hypotheses:** Prime modulus \(r\mid E\), prime source \(P\) with \(r\mid(E-P)\)

**Statement:** \[
\boxed{P=r.}
\]

**Proof / exact derivation:** From \(r\mid E\) and \(r\mid(E-P)\), subtract to obtain \(r\mid P\). Primality of \(P\) gives \(P=r\).

**Sources:** [S05](https://drive.google.com/file/d/1fGMXihVg6EBzfcdokWo2zpgkysiEdMtu/view), [S07](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-027 — Self-reflected new prime row

**Classification:** Universal modular equivalence  
**Scope / hypotheses:** Prime source \(P\) and target \(E\)

**Statement:** \[
\boxed{P\mid(E-P)\iff P\mid E.}
\]

**Proof / exact derivation:** Add \(P\) to \(E-P\) under divisibility by \(P\).

**Sources:** [S07](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-028 — Large prime births use preceding reflected owner rows

**Classification:** Universal conditional theorem  
**Scope / hypotheses:** Prime \(P>\sqrt E\), composite reflected complement \(Q=E-P>1\)

**Statement:** With \(r=\operatorname{LPF}(Q)\),
\[
\boxed{r\le\sqrt Q<\sqrt E<P,\qquad r\nmid E.}
\]

**Proof / exact derivation:** A composite has a least prime divisor at most its square root; \(Q<E\) gives the strict scale inequality. If \(r\mid E\), PR-005-026 would force \(P=r\), contrary to \(r<P\).

**Sources:** [S07](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view), [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-029 — Totient prime-birth classification

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Positive integer \(N\ge2\)

**Statement:** \[
\boxed{\operatorname{Prime}(N)\iff\varphi(N)=N-1.}
\]

**Proof / exact derivation:** Euler's totient counts integers from 1 through \(N\) that are coprime to \(N\). Every integer 1 through \(N-1\) is coprime to a prime \(N\); a composite \(N\) has a proper divisor giving an integer in that range with gcd greater than 1.

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-030 — Prime-square reduced-residue criterion

**Classification:** Universal arithmetic equivalence  
**Scope / hypotheses:** Prime \(p\ge3\), \(W(p)=\prod_{q\le p,\,q	ext{ prime}}q\), and \(p<n<p^2\)

**Statement:** \[
\boxed{\operatorname{Prime}(n)\iff\gcd(n,W(p))=1.}
\]

**Proof / exact derivation:** Every composite \(n<p^2\) has a prime divisor \(q\le\sqrt n<p\), which divides \(W(p)\). Every prime \(n>p\) has gcd 1 with the product of primes up to \(p\).

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-031 — Successor prime as first reduced residue

**Classification:** Universal arithmetic identity using Bertrand’s postulate  
**Scope / hypotheses:** Prime \(p\ge3\)

**Statement:** Let \(p'\) be the least prime greater than \(p\). Then
\[
\boxed{p'=\min\{n>p:\gcd(n,W(p))=1\}.}
\]

**Proof / exact derivation:** Bertrand's theorem gives \(p<p'<2p<p^2\). Every integer \(n\) with \(p<n<p'\) is composite and has a prime divisor below \(p\) by PR-005-030. The prime \(p'\) is coprime to \(W(p)\).

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-032 — Primorial totient formula

**Classification:** Universal arithmetic identity  
**Scope / hypotheses:** A product \(W(p)\) of distinct primes \(q\le p\)

**Statement:** \[
\boxed{\varphi(W(p))=\prod_{q\le p,\;q\text{ prime}}(q-1).}
\]

**Proof / exact derivation:** Euler's totient is multiplicative on coprime factors, and \(\varphi(q)=q-1\) for prime \(q\).

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-033 — Paired CRT local capacity

**Classification:** Universal exact modular count  
**Scope / hypotheses:** Even target \(E\), odd prime modulus \(r\)

**Statement:** Among residues \(P\bmod r\) satisfying \(r\nmid P\) and \(r\nmid(E-P)\), the admissible count is
\[
\boxed{c_r(E)=\begin{cases}r-1,&r\mid E,\\r-2,&r\nmid E.\end{cases}}
\]

**Proof / exact derivation:** The excluded residues are \(P\equiv0\pmod r\) and \(P\equiv E\pmod r\). They coincide exactly for \(r\mid E\).

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-034 — Paired CRT complete-wheel count

**Classification:** Universal exact modular count  
**Scope / hypotheses:** Finite set \(\mathcal P\) of distinct odd primes, \(W=\prod_{r\in\mathcal P}r\)

**Statement:** The complete residue count satisfying both coprimality tests is
\[
\boxed{C_W(E)=\prod_{r\in\mathcal P}c_r(E).}
\]

**Proof / exact derivation:** CRT identifies residues modulo \(W\) with tuples of residues modulo each prime factor. The admissible choices are independent across the prime coordinates and multiply.

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-035 — Paired totient-normalized fraction

**Classification:** Universal exact modular identity  
**Scope / hypotheses:** The CRT wheel in PR-005-034

**Statement:** \[
\boxed{\frac{C_W(E)}{\varphi(W)}=\prod_{\substack{r\in\mathcal P\\r\nmid E}}\frac{r-2}{r-1}.}
\]

**Proof / exact derivation:** Use PR-005-032 on \(W\) and PR-005-033–034. Factors with \(r\mid E\) contribute 1 to the ratio.

**Sources:** [S08](https://drive.google.com/file/d/1SWLtT57-C2x68P_Ea3hiEyisezmVAS-Y/view).

### PR-005-036 — Finite-map merge credit

**Classification:** Universal finite-set identity  
**Scope / hypotheses:** Finite map \(f:D	o V\) into finite \(V\), with \(D\subseteq V\)

**Statement:** Define \(\operatorname{mergeCredit}=|D|-|f(D)|\). Then
\[
\boxed{\operatorname{mergeCredit}=\sum_{v\in f(D)}(|f^{-1}(v)|-1).}
\]

**Proof / exact derivation:** Partition \(D\) into disjoint fibers of \(f\), giving \(|D|=\sum_{v\in f(D)}|f^{-1}(v)|\), while \(|f(D)|\) is the number of nonempty fibers.

**Sources:** [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view).

### PR-005-037 — Functional-forest roots and terminal sinks

**Classification:** Universal finite-set identity  
**Scope / hypotheses:** Finite directed functional graph with vertex set \(V\), edge domain \(D\subseteq V\), map \(f:D	o V\)

**Statement:** Call vertices outside \(f(D)\) roots and vertices outside \(D\) terminal sinks. Then
\[
\boxed{|\mathrm{roots}|=|\mathrm{sinks}|+\operatorname{mergeCredit}.}
\]

**Proof / exact derivation:** \(|\mathrm{roots}|=|V|-|f(D)|\) and \(|\mathrm{sinks}|=|V|-|D|\). Subtraction yields the identity.

**Sources:** [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view), [S11](https://drive.google.com/file/d/17KKoYnIDNL81vDp95m78-tR2jfmMGfUW/view).

### PR-005-038 — Local basin merge and owner credit

**Classification:** Universal finite arithmetic identities  
**Scope / hypotheses:** A rooted finite strict functional basin with \(b\ge1\) roots and terminal composite with \(m\ge1\) distinct active prime owners

**Statement:** The two counts are
\[
\boxed{\mathrm{basinMergeCredit}=b-1,\qquad\mathrm{terminalOwnerOverlap}=m-1.}
\]
The capacity comparison \(\mathrm{basinMergeCredit}\le\mathrm{terminalOwnerOverlap}\) is equivalent to \(b\le m\).

**Proof / exact derivation:** A connected rooted basin has \(b\) incoming branches and \(b-1\) branch merges. A terminal with \(m\) distinct active owners has one selected owner and \(m-1\) additional owners. Subtract 1 from both sides of the comparison.

**Sources:** [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view), [S11](https://drive.google.com/file/d/17KKoYnIDNL81vDp95m78-tR2jfmMGfUW/view).

### PR-005-039 — Verified finite global translation census

**Classification:** Source-reported finite exact audit  
**Scope / hypotheses:** The fixed-target prime-source translation census at \(M=5{,}000{,}000\)

**Statement:** The source records
\[
\boxed{119{,}024\text{ non-prime-power edges}\quad\text{and}\quad119{,}024\text{ distinct translated targets}.}
\]
All recorded identity checks agreed with the target arithmetic.

**Proof / exact derivation:** The census groups edges by \(T=P+S\) at the stated fixed target. PR-005-007 supplies the corresponding general injection theorem.

**Sources:** [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view), [S03](https://drive.google.com/file/d/1AMnU3qzxWG6KOF7E7usPyvjkn8kxuory/view).

### PR-005-040 — Verified finite prime-birth gap partition

**Classification:** Source-reported finite exact audit  
**Scope / hypotheses:** The corrected forward-birth adjacency audit

**Statement:** The \(348{,}511\) adjacent edges partition by the size of the gap-dependent candidate set:
\[
\boxed{148{,}303+196{,}263+3{,}945=348{,}511.}
\]
The three populations have, respectively, zero, one and two candidate owner primes. The rerun reports agreement in every forced-change and arithmetic-identity check.

**Proof / exact derivation:** The edge categories are disjoint by the integer cardinality of \(\mathcal R(E,g)\). The three recorded counts sum to the recorded total.

**Sources:** [S06](https://drive.google.com/file/d/1Wx2imBX28LCBPcb0MxbaAN7tfB47G_vM/view), [S07](https://drive.google.com/file/d/1Aqj8nGUdeyou13jj6v6ACgF1oAGqckA5/view).

### PR-005-041 — Verified finite internal continuation owner split

**Classification:** Source-reported finite exact audit  
**Scope / hypotheses:** The canonical owner-persistence audit over the reported fixed-target graph

**Statement:** Among \(35{,}007\) internal M1 continuation edges, the source reports
\[
\boxed{5{,}705\text{ same-owner}+29{,}302\text{ changed-owner}=35{,}007.}
\]
All \(29{,}302\) changed-owner records satisfied the displacement criterion.

**Proof / exact derivation:** The two owner-status classes partition the audited internal M1 continuation edges. PR-005-017 gives the exact local distinction.

**Sources:** [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view).

### PR-005-042 — Verified finite canonical-map forest census

**Classification:** Source-reported finite exact audit  
**Scope / hypotheses:** The fixed-target canonical-map audit

**Statement:** The source records
\[
|D|=119{,}024,\quad |f(D)|=101{,}585,\quad |\mathrm{roots}|=89{,}542,\quad |\mathrm{sinks}|=72{,}103.
\]
The exact checks are
\[
\boxed{119{,}024-101{,}585=17{,}439},\qquad
\boxed{72{,}103+17{,}439=89{,}542}.
\]

**Proof / exact derivation:** Both identities are direct integer evaluations of PR-005-036–037.

**Sources:** [S10](https://drive.google.com/file/d/1_05ZNU_GyhLEDsXwKuhGxmFguuL2sXci/view), [S11](https://drive.google.com/file/d/17KKoYnIDNL81vDp95m78-tR2jfmMGfUW/view).

### PR-005-043 — Verified finite distinct terminal-overlap census

**Classification:** Source-reported finite exact audit  
**Scope / hypotheses:** The deduplicated terminal-composite population in the canonical forest audit

**Statement:** The source records
\[
\boxed{82{,}968\text{ overlap units at MULTI sinks}+17{,}283\text{ at BOUNDARY_COMPOSITE sinks}=100{,}251.}
\]

**Proof / exact derivation:** The terminal sink categories partition the credited unique-terminal population in the reported audit.

**Sources:** [S11](https://drive.google.com/file/d/17KKoYnIDNL81vDp95m78-tR2jfmMGfUW/view).

### PR-005-044 — Verified finite basin capacity exceedance census

**Classification:** Source-reported finite exact audit  
**Scope / hypotheses:** The tested canonical terminal basins

**Statement:** The basin audit records \(1{,}976\) basin instances satisfying
\[
\boxed{b>m}
\]
and \(293\) instances satisfying
\[
\boxed{b-1>(m-1)+\mathrm{ownerEliminationsInBasin}.}
\]
Of the second population, \(254\) are BOUNDARY_COMPOSITE and \(39\) are MULTI.

**Proof / exact derivation:** The measured inequalities classify the finite basin instances. The category counts reconcile as \(254+39=293\).

**Sources:** [S11](https://drive.google.com/file/d/17KKoYnIDNL81vDp95m78-tR2jfmMGfUW/view), [S12](https://drive.google.com/file/d/1GX_1YcIPpd7pM3DQR2kfUJ-B4hAgaLgb/view).

### PR-005-045 — Canonical two-direction edge classification

**Classification:** Universal arithmetic theorem  
**Scope / hypotheses:** Canonicalized prime-source bridge with \(P+S=H+q_0\)

**Statement:** Every bridge supplies two ordered prime-source outputs:
\[
\boxed{q_0\le P\le H.}
\]
At a fixed point of the upward map \(H=P\), one has \(q_0=S\); at a fixed point of the downward map \(q_0=P\), one has \(H=S\).

**Proof / exact derivation:** Combine PR-005-018 with PR-005-010 and PR-005-019.

**Sources:** [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view), [S12](https://drive.google.com/file/d/1GX_1YcIPpd7pM3DQR2kfUJ-B4hAgaLgb/view).

### PR-005-046 — Distinct original sources in a single canonical anchor fiber

**Classification:** Universal arithmetic injection  
**Scope / hypotheses:** Fixed canonical larger partner \(H\) across distinct bridge edges of a fixed even \(E\)

**Statement:** Distinct bridge edges landing at the same \(H\) have distinct \(q_0\) values whenever their translated targets \(T\) are distinct:
\[
\boxed{T_i=H+q_{0,i},\ T_1\ne T_2\implies q_{0,1}\ne q_{0,2}.}
\]

**Proof / exact derivation:** Subtract the common anchor \(H\) from both translated target identities; use injectivity PR-005-007 to identify distinct edge targets.

**Sources:** [S02](https://drive.google.com/file/d/1XPkywZsLciL4bpcpsh-2nI7-ghdWHitn/view), [S04](https://drive.google.com/file/d/1iAF8JNXp2UZwbJ3VhkxeT63_jFAGCrxJ/view).

---

## Batch register

**Assigned LedgerLog files reviewed:** 12 Markdown files.  
**Exact mathematical records produced:** 46, numbered PR-005-001 through PR-005-046.  
**Result families:** M1 factorization and terminal placement; prime-anchor translation and injection; canonical extremal maps; linked return and owner persistence; forward prime births and reflected congruence; totient/CRT prime-source capacity; finite functional graph and owner accounting; exact source-reported finite populations.

Each result states its domain and hypotheses. Finite audit populations retain their recorded target and categorical boundaries. Universal derivations are supplied algebraically. Lean-target terminology from the source documents is retained as provenance within the referenced original files; the entries above are classified by the mathematical evidence recorded here.
