# Batch 010 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / ProjectReview  
**Batch:** 010 of 057  
**Source dates:** 2026-09-21–2026-09-22  
**Source population:** 12 assigned LedgerLog files: 10 Markdown and 2 JSON; 144,330 bytes in the source manifest  
**Record standard:** Affirmative mathematical statements, explicit variable domains, exact proof derivations, and source-reported Lean or finite-run evidence with the named checkpoint.

## 1. Source register

| ID | Exact source | Format |
|---|---|---|
| S01 | [5UP_5iBER_Architecture_and_Research_Checkpoint_2026-09-21_v2.md](https://drive.google.com/file/d/1hTS8ovOEsyHKEOtL7GtZ31SfRIOLvPwo/view) | MD |
| S02 | [5UP_5iBER_Architecture_and_Research_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1FYJ5M_lI2sexS1sa7w5Wb2Bk82zLW6o6/view) | MD |
| S03 | [5UP_5iBER_Ledger_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1xMbjix0zgQ-Uf5Ip1lwPG7Q0WsHQ_Dv9/view) | MD |
| S04 | [5UP_FiberSpace_Lean_Checkpoint_2026-09-22_Bonferroni.md](https://drive.google.com/file/d/1EEyLLc-Fi2qnlTtdKpG1qqKb0oTXlchK/view) | MD |
| S05 | [5UP_JointOwner_Theorem_Checkpoint_2026-09-22.md](https://drive.google.com/file/d/17h4aP5Rglr5juHHK2HHWEszX1gXV45d4/view) | MD |
| S06 | [5UP_V4_DetectionOwnerBridge_Compiled_Idea_2026-09-22.json](https://drive.google.com/file/d/1AEpRBd8OKLKN0ThDS-beGKMy_NqEhaUP/view) | JSON |
| S07 | [5UP_V4_DetectionOwnerBridge_Compiled_Checkpoint_2026-09-22.md](https://drive.google.com/file/d/1JgyjzvNgTT1CHJk6aQRPn2TuJbT2W6V3/view) | MD |
| S08 | [5UP_GateG_NuggetB_Compiled_NuggetC_Started_2026-09-22.md](https://drive.google.com/file/d/1PjxvuM1vdIhXteTAQLRIKsKyYr1ZazDd/view) | MD |
| S09 | [5UP_AntiShield_Countercase_Signature_Idea_2026-09-22.json](https://drive.google.com/file/d/15LKccdSDDU2qdJZhwx7AxOf_fCN8CDG7/view) | JSON |
| S10 | [5UP_AntiShield_Countercase_Signature_Idea_2026-09-22.md](https://drive.google.com/file/d/1E4fduKu4uQ8BWyc-Fls1bmVgM8v39hfw/view) | MD |
| S11 | [5UP_GateG_V4_NuggetB_Checkpoint_2026-09-22.md](https://drive.google.com/file/d/1qb1RXUt4qWqVOCLUJOYD9f8u2o3l0GV4/view) | MD |
| S12 | [5UP_Complementary_OwnerCofactor_Lean_Outline_2026-09-22.md](https://drive.google.com/file/d/1mc4FH89AygGxjcI8MwSyZEw8VnT-hGg_/view) | MD |

## 2. Variable dictionaries and mathematical populations

### 2.1 Physical midpoint, proper stages, and first ownership

| Symbol | Exact definition / domain |
|---|---|
| \(E=2M\) | Even target, with integer midpoint \(M\ge2\) |
| \(R\) | Nonnegative **physical radius**, with endpoints \(x=M-R\), \(y=M+R\); the stage-2 parity-valid domain uses \(0\le R\le M-2\) and odd endpoints |
| \(\Omega_M\) | Parity-valid physical candidate set of radii, \(\{R:0\le R\le M-2,\ M-R\text{ odd}\}\) |
| \(p\) | Odd **physical prime stage** (distinct from any OMC source prime) |
| \(B_p(M)\) | Proper physical paired-obstruction set: radii for which \(p\mid x\) with \(p<x\), or \(p\mid y\) with \(p<y\) |
| \(\mathcal U_{<p},\mathcal U_{\le p}\) | Unions of earlier and through-stage proper physical obstruction sets |
| \(U_{<p},U_{\le p}\) | Cardinalities of those respective unions |
| \(C_{p^-}=S_p\) | Cardinality of physical survivors just before stage \(p\) |
| \(N_p\) | Cardinality of genuinely new proper first-owner hits at stage \(p\) |
| \(\nu_p\) | Cardinality of raw paired forbidden residue classes \(\{M,-M\}\pmod p\); for odd \(p\), 1 if \(p\mid E\), 2 otherwise |
| \(\delta_p\) | Integer stage discrepancy \(pN_p-\nu_p C_{p^-}\) |
| \(\mathcal R_p\) | Rational Active Owner Residual \(\delta_p/p\) |
| \(A_{\mathrm{phys}}(M)\) | `physicalIdealMass M` in the FiberSpace telescope |
| \(D_{\mathrm{phys}}(M)\) | `physicalSignedDiscrepancy M` in the FiberSpace telescope |
| \(G_{\mathrm{phys}}(M)\) | `goldbachSet M`, the physical prime-pair survivor set |

### 2.2 OMC source-prime complement, signature, and owner-cofactor

| Symbol | Exact definition / domain |
|---|---|
| \(s\) | OMC **prime source** with \(2\le s\le M\) in the canonical set or odd prime \(3\le s<M\) in the strict set |
| \(c=E-s\) | Reflected OMC complement, \(c\ge2\) |
| \(\mathcal P_E\) | Canonical set \(\{s\text{ prime}:2\le s\le M\}\) |
| \(\mathcal P_E^{<}\) | Strict odd-prime source set \(\{s\text{ odd prime}:3\le s<M\}\) |
| \(O_E(s)\) | Certified complement owner set \(\{r\text{ prime}:r^2\le c,\ r\mid c\}\) |
| \(K_E,U_E,G_E,D_E\) | Cardinalities of strict prime-source set, composite complements, prime complements, and prime-midpoint diagonal indicator, respectively |
| \(r\) | Complement owner prime in the OMC namespace; distinct from a physical prime stage label unless a shared relation is explicitly declared |
| \(\lambda_E(s)\) | Least proper collision index \(\min\{d:2\le d\le\lfloor\sqrt c\rfloor,\ E\equiv s\pmod d\}\), defined for composite \(c\) |
| \(Q_d(n),R_d(n)\) | Full modular signature quotient \(\lfloor n/d\rfloor\) and residue \(n\bmod d\), with modulus \(d\ge2\) |
| \(p_{\mathrm{lo}},p_{\mathrm{hi}}\) | Distinct endpoint **first-owner primes**, when endpoints are composite; they label a joint owner cell |
| \(z,w\) | Positive owner cofactors with \(x=p_{\mathrm{lo}}z\), \(y=p_{\mathrm{hi}}w\); prime endpoint case has cofactor 1 |

### 2.3 Partition / 5iBER / Bonferroni

| Symbol | Exact definition / domain |
|---|---|
| \(q\) | Odd **prime denominator** or CRT modulus in the Partition namespace |
| \(k\) | Integer rational-fracture numerator, \(1\le k\le(q-1)/2\) |
| \(\rho=k/q\) | Partition fracture; anchor displacement \(R^*_{q,k}=2kM/q\), a rational number |
| \(A^-_{q,k},A^+_{q,k}\) | Reflected floor anchors \(\lfloor(q-2k)M/q\rfloor\), \(\lfloor(q+2k)M/q\rfloor\) |
| \(K_{\min}(E,\rho)\) | Minimum exact witness-to-left-anchor distance over an explicitly populated Goldbach witness set |
| \(X,\{A_i\}_{i\in I}\) | Finite common carrier and family of subsets for Bonferroni counting; this \(A_i\) is a set, independent of physical ideal mass \(A_{\mathrm{phys}}\) |
| \(m(x)\) | Number of owner/event sets \(A_i\) containing \(x\in X\) |
| \(I_j\) | Sum of \(j\)-fold intersection cardinalities \(\sum_{J\subseteq I,\,|J|=j}|\cap_{i\in J}A_i|\) |
| \(T_t\) | Inclusion–exclusion truncation \(\sum_{j=1}^t(-1)^{j+1}I_j\) |
| \(I_\alpha,S_\alpha,P_\alpha\) | Typed procession index space, state space, and function \(P_\alpha:I_\alpha\to S_\alpha\) |
| \(B_C,\pi_\alpha\) | Common base of a configuration and its typed projection \(B_C\to I_\alpha\) |
| \(\operatorname{Ker}_p\) | Kernel of reduction from an additive CRT product group to \(\mathbb Z/p\mathbb Z\) |

### 2.4 V4 integer-stage detection

For \(n\in\mathbb N\), put \(D_n=\{d\in\mathbb N:2\le d\le\lfloor\sqrt n\rfloor\}\) and \(Z_n=\{d\in D_n:d\mid n\}\). Define \(\operatorname{unitYV4}(n)=\min Z_n\) when \(Z_n\) is populated, and \(n\) otherwise. Define \(\operatorname{squareYV4}(n)=\max Z_n\) when populated, and 1 otherwise. These are **integer-stage constructions**; primes are derived from first ownership. Their \(n,d\) variables are independent of the physical \(M,p\) namespace.

---

## 3. General arithmetic and relational structures

### PR-010-001 — Typed procession and common-base reconstruction

**Classification:** Universal exact typed construction.  **Statement.** Given maps \(P_\alpha:I_\alpha\to S_\alpha\), a configuration index set \(B_C\), and projections \(\pi_\alpha:B_C\to I_\alpha\), the signature \(\Sigma_C(b)=(P_\alpha(\pi_\alpha(b)))_{\alpha\in C}\) has each original state as its corresponding coordinate.  **Proof.** Componentwise function composition and product projection.  **Scope:** All typed configurations with the declared maps.  **Sources:** S01 §3–4; S02 §3–4.

### PR-010-002 — Tagged disjoint state-family partition

**Classification:** Universal exact set construction.  **Statement.** The tagged union \(\mathscr B=\bigsqcup_\alpha\{(x,P_\alpha(x)):x\in I_\alpha\}\) partitions by the unique source tag \(\alpha\). The projection onto a tag recovers exactly that procession graph.  **Proof.** The disjoint-union constructor retains the label in each element.  **Scope:** Every family of indexed typed maps.  **Sources:** S01 §4; S02 §4.

### PR-010-003 — Typed relation predicate

**Classification:** Universal exact construction.  **Statement.** For a declared typed domain \(D_\lambda\), a relation \(R_\lambda:D_\lambda\to\mathrm{Prop}\) is a well-defined proposition for each admissible tuple. Products, subtypes, and dependent sums provide typed relation domains.  **Proof.** Function-to-propositions semantics.  **Scope:** Every typed 5iBER relation signature.  **Source:** S01 §4.1.1.

### PR-010-004 — Scale shell representation

**Classification:** Universal exact arithmetic.  **Statement.** For every integer \(n\ge1\), let \(j=\lfloor\log_2n\rfloor\). Then \(n=2^j+(n-2^j)\) and \(0\le n-2^j<2^j\).  **Proof.** The defining inequalities for the dyadic shell are \(2^j\le n<2^{j+1}\).  **Scope:** All positive integers.  **Sources:** S01 §3.1, §7.1; S02 §3.1.

### PR-010-005 — Totient ratio and power-of-two example

**Classification:** Universal exact arithmetic.  **Statement.** For \(n\ge2\), \(n/\varphi(n)=\prod_{r\mid n,\ r\mathrm{\ prime}}r/(r-1)\). For \(n=2^a\), \(a\ge1\), the exact ratio is \(2^a/\varphi(2^a)=2\).  **Proof.** Euler's product formula.  **Scope:** Positive integers \(n\ge2\), and the stated dyadic subfamily.  **Sources:** S01 §3, §7.1; S02 §3.

## 4. Partition prime-denominator identities

### PR-010-006 — Reflected rational-anchor sum

**Classification:** Universal exact rational identity.  **Statement.** For even \(E=2M\), odd prime \(q\), and \(1\le k\le(q-1)/2\), set \(\rho=k/q\), \(M_1=(1/2-\rho)E\), \(M_2=(1/2+\rho)E\). Then \(M_1=M-2kM/q\), \(M_2=M+2kM/q\), and \(M_1+M_2=E\).  **Proof.** Substitute \(E=2M\) and add the symmetric terms.  **Scope:** Every such target and rational fracture.  **Sources:** S03 §2.1; S01 §7.3.

### PR-010-007 — Prime-denominator phase bijection modulo sign

**Classification:** Universal exact finite-group bijection.  **Statement.** Let \(q\) be an odd prime with \(q\nmid M\). The map \(k\mapsto\{2kM,-2kM\}\pmod q\), for \(1\le k\le(q-1)/2\), bijects with the \((q-1)/2\) nonzero residue pairs under sign.  **Proof.** Multiplication by \(2M\) permutes nonzero residues modulo \(q\), and exactly one of \(k,-k\) belongs to the chosen half-range.  **Scope:** Every odd prime \(q\) coprime to \(M\).  **Sources:** S03 §2.2; S01 §7; S02 §7.

### PR-010-008 — Outermost fracture is a paired ray phase

**Classification:** Universal exact congruence.  **Statement.** If \(q\) is an odd prime and \(k=(q-1)/2\), then \(2kM\equiv-M\pmod q\). The fractures \(2/5,3/7,5/11,6/13\) instantiate the formula.  **Proof.** \(2k=q-1\equiv-1\pmod q\).  **Scope:** All odd prime denominators and integer midpoints.  **Sources:** S03 §2.2; S01 §7.

### PR-010-009 — Prime-denominator collision equivalence

**Classification:** Universal exact divisibility.  **Statement.** For prime \(q\) odd and \(1\le k\le(q-1)/2\), \(q\mid2kM\iff q\mid2M\iff q\mid M\).  **Proof.** \(k\) and 2 are units modulo odd prime \(q\).  **Scope:** Every legal half-family index.  **Source-reported formal evidence:** `PrimeDenominatorPairedPhase.lean`, successful 8,951-job build as of S03 §1–2.

### PR-010-010 — Exact one-cell Partition anchor defect

**Classification:** Universal exact floor-function identity; source-reported Lean acceptance.  **Statement.** For odd prime \(q\) and \(1\le k\le(q-1)/2\), define \(A^-_{q,k}=\lfloor(q-2k)M/q\rfloor\), \(A^+_{q,k}=\lfloor(q+2k)M/q\rfloor\). Then
\[
\boxed{A^-_{q,k}+A^+_{q,k}=\begin{cases}2M,&q\mid M,\\2M-1,&q\nmid M.\end{cases}}
\]
Equivalently, with \(\nu_q=1\) when \(q\mid M\), and \(\nu_q=2\) otherwise, \(2M-A^-_{q,k}-A^+_{q,k}=\nu_q-1\).  **Proof.** Write the two rational expressions as \(M\pm 2kM/q\), use \(\lfloor a\rfloor+\lfloor-a\rfloor=0\) for integral \(a\) and \(-1\) for nonintegral \(a\), and apply PR-010-009.  **Scope:** Every integer midpoint and legal prime denominator.  **Formal evidence:** S03 reports `PartitionAnchorCollision.lean` compiled with 8,965 jobs, with standard axiom dependencies.

### PR-010-011 — Partition witness-to-radius distance

**Classification:** Universal exact rational identity.  **Statement.** Let \(E=2M\), \(s+t=E\), \(R=M-s\), and \(M_1=M-2kM/q\). Then \(|s-M_1|=|R-2kM/q|\).  **Proof.** \(s-M_1=(M-R)-(M-2kM/q)=2kM/q-R\); take absolute values in \(\mathbb Q\).  **Scope:** All admissible rational anchors and endpoint pairs.  **Sources:** S03 §4; S01 §7.3.

### PR-010-012 — Conditional midpoint witness-distance bound

**Classification:** Universal conditional arithmetic theorem.  **Statement.** Suppose \(E=2M\) and \(M-h,M+h\) are both prime for an integer \(0\le h\le M-2\). Then the midpoint-fracture witness-distance minimum satisfies \(K_{\min}(E,0)\le h\).  **Proof.** The pair \(M-h,M+h\) belongs to the minimum's eligible set and has lower-source distance \(h\) from its midpoint anchor \(M\).  **Scope:** Every target carrying the stated witness.  **Sources:** S01 §7.3; S02 §7.3.

## 5. OMC and Anti-Shield exact complementary arithmetic

### PR-010-013 — Canonical OMC complement-owner equivalence

**Classification:** Universal exact primality theorem.  **Statement.** For even \(E\ge4\) and canonical prime source \(2\le s\le E/2\), put \(c=E-s\ge2\). Then \(O_E(s)=\varnothing\iff c\) is prime and \(O_E(s)\ne\varnothing\iff c\) is composite.  **Proof.** Every composite \(c\) has a prime divisor at most \(\sqrt c\), while each prime \(c\) has its only prime divisor at \(c>\sqrt c\).  **Scope:** All even targets and canonical prime sources.  **Sources:** S01 §5; S09–S10 §2.

### PR-010-014 — OMC modular owner relation

**Classification:** Universal exact congruence.  **Statement.** For prime \(r\) and \(c=E-s\), \(r\in O_E(s)\iff r^2\le c\ \land\ s\equiv E\pmod r\).  **Proof.** \(r\mid(E-s)\iff E\equiv s\pmod r\), together with the owner square-bound definition.  **Scope:** Every eligible source and prime owner.  **Sources:** S01 §4.2, §5; S09–S10 §3.

### PR-010-015 — Strict source-prime count conservation

**Classification:** Universal exact finite-set identity.  **Statement.** For even \(E=2M\ge10\), let \(K_E\) be the number of strict odd prime sources \(3\le s<M\); let \(U_E\) count sources with composite complements and \(G_E\) count sources with prime complements. Then \(K_E=U_E+G_E\), and the number of unordered odd-prime pairs equals \(D_E+G_E\), where \(D_E=1\) precisely when \(M\) is prime.  **Proof.** Prime/composite complements partition strict sources; the equal-prime case is the midpoint pair.  **Scope:** All even \(E\ge10\).  **Sources:** S01 §5.1; S09–S10 §2.

### PR-010-016 — Exact saturated-countercase equivalence

**Classification:** Universal exact logical characterization.  **Statement.** Let \(\mathcal A(E)=\{s\in\mathcal P_E:O_E(s)\ne\varnothing\}\). Then \(\mathcal A(E)=\mathcal P_E\iff\forall s\in\mathcal P_E,\ E-s\) is composite. For even \(E\ge10\), this condition is equivalent to \(D_E=0\ \land\ U_E=K_E\) in the strict odd-prime convention.  **Proof.** Apply PR-010-013 to every canonical source; split the canonical population into strict odd sources, diagonal, and the even-prime source, whose complement is even composite for \(E\ge6\).  **Scope:** Canonical even \(E\ge4\); strict equivalence for \(E\ge10\).  **Sources:** S09–S10 §2.

### PR-010-017 — Source-side total ownership operator

**Classification:** Universal exact conditional map.  **Statement.** For even \(E\ge10\), if every strict prime source \(s\) has a composite complement, the assignment \(T_E(s)=\operatorname{LPF}(E-s)\) is a total function from the strict odd-prime source set to itself.  **Proof.** \(E-s\) is odd and composite, so its least prime factor is odd prime and at most \(\sqrt{E-s}\le\sqrt{E-3}<E/2=M\).  **Scope:** Every even target satisfying the displayed universal composite-complement premise.  **Sources:** S09–S10 §5.

### PR-010-018 — Exact two-cycle in the source owner map

**Classification:** Finite direct arithmetic.  **Statement.** At \(E=68\), \(T_{68}(3)=5\) and \(T_{68}(5)=3\), so \(3\leftrightarrow5\) is a cycle in the owner map on these two sources.  **Proof.** \(68-3=65=5\cdot13\); \(68-5=63=3^2\cdot7\).  **Scope:** The indicated two sources for target \(68\).  **Sources:** S09–S10 §5.

### PR-010-019 — Certified first modular collision equals LPF

**Classification:** Universal exact arithmetic.  **Statement.** If \(c=E-s\ge4\) is composite, define \(\lambda_E(s)=\min\{d:2\le d\le\lfloor\sqrt c\rfloor,\ E\equiv s\pmod d\}\). Then \(\lambda_E(s)=\operatorname{LPF}(c)\).  **Proof.** The congruence is equivalent to \(d\mid c\). The least divisor \(d\ge2\) of a composite integer is prime and at most its square root.  **Scope:** All composite reflected complements.  **Sources:** S09–S10 §3; S06–S07.

### PR-010-020 — Complement owner/cofactor arithmetic

**Classification:** Universal exact factorization theorem.  **Statement.** If \(c=E-s\) is composite and \(r=\operatorname{LPF}(c)\), then \(c=rz\) with integer \(z\ge r\); every prime factor of \(z\) is at least \(r\).  **Proof.** Every prime factor of \(c\) is at least its least prime factor \(r\), and \(r^2\le c\) gives \(z=c/r\ge r\).  **Scope:** Every composite complement.  **Sources:** S09–S10 §5; S12.

### PR-010-021 — Coalesced owner capacity on prime sources

**Classification:** Universal exact divisibility.  **Statement.** Let \(r\) be prime with \(r\mid E\), and let \(s\) be a prime source. Then \(r\mid(E-s)\iff s=r\). Two distinct primes dividing \(E\) have disjoint sets of prime sources obstructed by those respective primes.  **Proof.** \(r\mid(E-s)\iff r\mid s\), and a prime \(s\) has prime divisor \(r\) precisely when \(s=r\).  **Scope:** Every even target and target-dividing prime modulus.  **Sources:** S09–S10 §4–5.

### PR-010-022 — Forward shadow and fixed-target slice

**Classification:** Universal exact modular relation.  **Statement.** Let \(s,r\) be odd primes, \(E\) even, \(E>2s\), and \((E-s)/r\ge3\). Then \(r\mid(E-s)\iff E\equiv s+r\pmod{2r}\iff s\equiv E\pmod r\).  **Proof.** Since \(E-s\) and \(r\) are odd, divisibility means \(E-s\) is an odd multiple of \(r\), hence residue \(r\) modulo \(2r\).  **Scope:** The stated proper, odd source/complement domain.  **Sources:** S09–S10 §5.

### PR-010-023 — Primorial target offset phase

**Classification:** Universal exact congruence.  **Statement.** For primorial \(P\), integers \(m,\Delta\), target \(E=mP+\Delta\), and any prime \(r\mid P\), \(E-s\equiv\Delta-s\pmod r\). At \(\Delta=0\), \(E-s\equiv-s\pmod r\).  **Proof.** Reduce \(mP+\Delta-s\) modulo \(r\).  **Scope:** Every primorial-multiple target and dividing prime.  **Sources:** S09–S10 §6.

### PR-010-024 — Factorial bracket reflection

**Classification:** Universal exact arithmetic.  **Statement.** For integer \(k\ge1\), if \(k!<A<(k+1)!\), define \(x=A-k!\), \(y=(k+1)!-A\). Then \(x+y=k\,k!\). For any target \(E\) with the bracket \(L=k!\), \(U=(k+1)!\), and \(E=L+x_E=U-y_E\), its complement satisfies \(E-s=L+(x_E-s)=U-(y_E+s)\).  **Proof.** Expand \((k+1)!-k!=k\,k!\) and substitute the two bracket expressions.  **Scope:** Any integer within its stated factorial bracket.  **Sources:** S09–S10 §6.

## 6. Full modular signature arithmetic

### PR-010-025 — Full modular quotient/residue reconstruction

**Classification:** Universal exact Euclidean identity.  **Statement.** For integers \(n\ge0\) and \(d\ge2\), \(n=dQ_d(n)+R_d(n)\), with \(Q_d(n)=\lfloor n/d\rfloor\) and \(0\le R_d(n)<d\).  **Proof.** Euclidean division.  **Scope:** Every shared modulus and nonnegative integer.  **Sources:** S09–S10 §3.

### PR-010-026 — Quotient carry under addition

**Classification:** Universal exact Euclidean identity.  **Statement.** For \(a,b\ge0\) and \(d\ge2\), \(Q_d(a+b)=Q_d(a)+Q_d(b)+\lfloor(R_d(a)+R_d(b))/d\rfloor\), and \(R_d(a+b)=(R_d(a)+R_d(b))\bmod d\).  **Proof.** Add the two Euclidean representations and normalize the remainder.  **Scope:** All nonnegative summands and common moduli.  **Sources:** S09–S10 §3.

### PR-010-027 — Quotient borrow under complementary subtraction

**Classification:** Universal exact Euclidean identity.  **Statement.** For \(E\ge a\ge0\) and \(d\ge2\), \(Q_d(E-a)=Q_d(E)-Q_d(a)-\mathbf1_{R_d(E)<R_d(a)}\) and \(R_d(E-a)=(R_d(E)-R_d(a))\bmod d\).  **Proof.** Subtract the two quotient/remainder expansions; subtract one extra multiple of \(d\) precisely when residue borrowing occurs.  **Scope:** All nonnegative complementary differences and shared moduli.  **Sources:** S09–S10 §3.

### PR-010-028 — Full modular multiplication quotient

**Classification:** Universal exact arithmetic.  **Statement.** For \(a,b\ge0\), \(d\ge2\), write \(a=dq_a+r_a\), \(b=dq_b+r_b\) with \(0\le r_a,r_b<d\). Then \(R_d(ab)=(r_ar_b)\bmod d\) and \(Q_d(ab)=d q_aq_b+q_ar_b+q_br_a+\lfloor r_ar_b/d\rfloor\).  **Proof.** Expand \((dq_a+r_a)(dq_b+r_b)\) and divide by \(d\).  **Scope:** All nonnegative integers and moduli.  **Sources:** S09–S10 §3.

### PR-010-029 — Terminal modular self-entry and proper zero certificate

**Classification:** Universal exact primality criterion.  **Statement.** For every integer \(n\ge2\), the terminal modular entry is \((Q_n(n),R_n(n))=(1,0)\). A prime \(n\) has zero proper-divisor entries in the range \(2\le d<n\); a composite \(n\) has at least one such entry, including one at \(d\le\sqrt n\).  **Proof.** Prime divisors and the least-prime-factor square-root bound.  **Scope:** Every integer \(n\ge2\).  **Sources:** S09–S10 §3.

### PR-010-030 — Parity-carry correspondence for odd endpoints

**Classification:** Universal exact arithmetic.  **Statement.** If \(E=2M\) and odd endpoints \(x=2u+1\), \(y=2v+1\) satisfy \(x+y=E\), then \(u+v=M-1\).  **Proof.** \(2(u+v+1)=2M\).  **Scope:** Every odd-odd decomposition of an even target.  **Sources:** S09–S10 §4.

## 7. Physical paired obstructions, owner union, and Lean telescope

### PR-010-031 — Physical candidate parity cardinality

**Classification:** Universal exact finite-set identity; source-reported Lean foundation.  **Statement.** For \(M\ge2\), the parity-valid midpoint radius set \(\Omega_M=\{R\in\mathbb Z:0\le R\le M-2,\ R\not\equiv M\pmod2\}\) has cardinality \(\lfloor(M-1)/2\rfloor\).  **Proof.** Count alternating parity residues in the consecutive interval \([0,M-2]\).  **Scope:** Every integer midpoint \(M\ge2\).  **Sources:** S03 §3; S04 §3; `LPFMidpointParitySpace` reported compiled in S01–S04.

### PR-010-032 — Local paired-ray coalescence

**Classification:** Universal exact modular identity.  **Statement.** For odd prime \(p\), the raw paired radius obstruction consists of \(R\equiv M\pmod p\) and \(R\equiv-M\pmod p\). The local count is \(\nu_p=1\) exactly when \(p\mid M\), and 2 otherwise.  **Proof.** The residue classes coincide exactly when \(p\mid2M\), equivalent to \(p\mid M\) since \(p\) is odd.  **Scope:** Every odd prime modulus and midpoint.  **Sources:** S03 §7; S04 §3–4.

### PR-010-033 — Physical first-owner set identity

**Classification:** Universal exact finite-set theorem; source-reported formal bridge.  **Statement.** On the parity-valid physical set, for each odd active stage \(p\), \(F_p=B_p\setminus\bigcup_{q<p}B_q\) is the set of genuinely new proper physical hits at \(p\). Its cardinality is \(N_p=|F_p|\).  **Proof.** First ownership means membership at \(p\) together with prior-stage survival.  **Scope:** Every properly defined physical odd-stage family.  **Formal evidence:** `PairedFirstOwnerBridge.lean`, reported accepted in S04 §3; S03 §5 contains the earlier proposed statement.

### PR-010-034 — Cumulative physical owner conservation

**Classification:** Universal exact finite-set theorem; source-reported Lean acceptance.  **Statement.** For ordered odd prime stages, \(U_{\le p}=U_{<p}+N_p\).  **Proof.** The through-stage union decomposes as the disjoint union of its prior-owner union and the new first-owner set.  **Scope:** Every finite physical candidate universe and ordered proper-owner stages.  **Formal evidence:** `LPFPhysicalOwnerUnion.lean`, reported compiled by S04 §3.

### PR-010-035 — Before-stage survivor / union partition

**Classification:** Universal exact finite-set identity; source-reported Lean checkpoint.  **Statement.** If \(C_{p^-}\) counts surviving candidates in \(\Omega_M\) before odd stage \(p\), then \(C_{p^-}+U_{<p}=|\Omega_M|\).  **Proof.** Pre-stage survivors are the complement of the prior obstruction union inside \(\Omega_M\).  **Scope:** Every physical stage on the common parity-valid candidate universe.  **Sources:** S03 §5–6; S04 §3; earlier `LPFPhysicalOwnerUnion` acceptance summarized in S01.

### PR-010-036 — Signed physical stage recurrence

**Classification:** Universal exact arithmetic of the stage ledger; source-reported Lean acceptance.  **Statement.** Define \(\delta_p=pN_p-\nu_p C_{p^-}\). With after-stage survivors \(C_{p^+}=C_{p^-}-N_p\), one has
\[
\boxed{pC_{p^+}=(p-\nu_p)C_{p^-}-\delta_p},\qquad
\boxed{\mathcal R_p=N_p-\frac{\nu_p}{p}C_{p^-}=\frac{\delta_p}{p}}.
\]
**Proof.** Substitute the definitions and expand.  **Scope:** Every prime stage on its exact physical survivor population.  **Sources:** S04 §3; S01 §6.

### PR-010-037 — Physical Goldbach telescope

**Classification:** Source-reported formal exact theorem.  **Statement.** With `physicalIdealMass` \(A_{\mathrm{phys}}(M)\), `physicalSignedDiscrepancy` \(D_{\mathrm{phys}}(M)\), and physical Goldbach-pair set \(G_{\mathrm{phys}}(M)\), the FiberSpace theorem states
\[
\boxed{|G_{\mathrm{phys}}(M)|=A_{\mathrm{phys}}(M)-D_{\mathrm{phys}}(M)},\qquad
\boxed{|G_{\mathrm{phys}}(M)|>0\iff D_{\mathrm{phys}}(M)<A_{\mathrm{phys}}(M)}.
\]
**Proof:** The source reports the accepted exact physical telescope and finite signed-stage recurrence.  **Scope:** The target and physical candidate domains of `LPFPhysicalDiscrepancy.lean`.  **Sources:** S04 §3; S03 §3; S01 §6.

### PR-010-038 — Coincident divisors of complementary endpoints divide the target

**Classification:** Universal exact arithmetic.  **Statement.** If \(x+y=E\) and positive integer \(d\) divides both \(x\) and \(y\), then \(d\mid E\).  **Proof.** A common divisor divides the sum of its multiples.  **Scope:** Every integer complementary pair.  **Sources:** S08, S11–S12.

### PR-010-039 — Owner/cofactor complementary residue match

**Classification:** Universal exact arithmetic.  **Statement.** If \(x=p_{\mathrm{lo}}z\), \(y=E-p_{\mathrm{lo}}z\ge0\), and positive integer \(q\), then \(q\mid y\iff E\equiv p_{\mathrm{lo}}z\pmod q\).  **Proof.** Divisibility of the difference is a residue equality.  **Scope:** Every bounded complementary owner/cofactor pair.  **Sources:** S08, S11–S12.

### PR-010-040 — Distinct-prime owner transfer to the cofactor

**Classification:** Universal exact Euclid-lemma equivalence.  **Statement.** For distinct primes \(q\ne p_{\mathrm{lo}}\), \(q\mid p_{\mathrm{lo}}z\iff q\mid z\).  **Proof.** Euclid's lemma and \(q\nmid p_{\mathrm{lo}}\).  **Scope:** All positive owner/cofactor products.  **Sources:** S08, S11–S12.

### PR-010-041 — Shared target-owner cross restriction

**Classification:** Universal exact conditional divisibility.  **Statement.** If prime \(p_{\mathrm{lo}}\mid x\), \(x+y=E\), and \(p_{\mathrm{lo}}\mid E\), then \(p_{\mathrm{lo}}\mid y\). If \(p_{\mathrm{lo}}\mid x\) and \(p_{\mathrm{lo}}\mid y\), then \(p_{\mathrm{lo}}\mid E\).  **Proof.** Subtract \(x\) from \(E\), or add both divisible endpoints.  **Scope:** All paired owner/cofactor factorizations.  **Sources:** S08, S11–S12.

### PR-010-042 — Endpoint reflection involution

**Classification:** Universal exact finite-set bijection.  **Statement.** For fixed \(E\ge0\), the map \(f_E(x)=E-x\) on integers \(0\le x\le E\) satisfies \(f_E(f_E(x))=x\), and maps a lower endpoint \(x\le E/2\) to its upper endpoint \(y\ge E/2\).  **Proof.** \(E-(E-x)=x\), and inequality reversal under complement.  **Scope:** The stated bounded integer interval.  **Sources:** S05; S08; S12 Nugget C.

### PR-010-043 — Canonical first-owner uniqueness and disjoint endpoint cells

**Classification:** Universal exact arithmetic/set partition.  **Statement.** Every integer \(x\ge2\) has a unique least prime factor. For composite lower endpoints \(x=pz\) with \(p=\operatorname{LPF}(x)\), the sets \(\{x:\operatorname{LPF}(x)=p\}\) indexed by distinct primes \(p\) are pairwise disjoint; mapping \(x\mapsto R=M-x\) preserves this disjointness in its bounded lower-endpoint domain.  **Proof.** Prime-factor uniqueness and injectivity of subtraction from the fixed midpoint.  **Scope:** Every admissible lower endpoint \(3\le x\le M\) with the parity convention.  **Sources:** S05, S11–S12.

### PR-010-044 — Joint owner/cofactor pair identity

**Classification:** Universal conditional exact factorization.  **Statement.** For an actual complementary pair \(x+y=2M\) with first owners \(p=\operatorname{LPF}(x)\), \(q=\operatorname{LPF}(y)\) and cofactors \(z=x/p\), \(w=y/q\),
\[
\boxed{pz+qw=2M}.
\]
Each endpoint is prime exactly when its cofactor equals 1; thus a prime/prime pair has \(z=w=1\).  **Proof.** Substitute the two factorizations. An integer \(n\ge2\) is prime exactly when \(n/\operatorname{LPF}(n)=1\).  **Scope:** All positive complementary endpoints \(x,y\ge2\).  **Sources:** S05; S12.

## 8. CRT intersection geometry and finite Bonferroni

### PR-010-045 — Two-prime signed CRT intersection classes

**Classification:** Universal exact CRT classification; source-reported Lean acceptance.  **Statement.** For distinct odd primes \(p,q\), the simultaneous paired raw obstruction of radius \(R\) is the union of the four systems \(R\equiv\epsilon_p M\pmod p\), \(R\equiv\epsilon_qM\pmod q\), where each sign is \(+1\) or \(-1\). Each sign system has exactly one residue class modulo \(pq\).  **Proof.** Each congruence system has coprime moduli, so CRT gives a unique solution modulo \(pq\).  **Scope:** Every distinct odd-prime stage pair; shared/collided classes are counted through set union.  **Formal evidence:** `LPFCRTCosetIntersections.lean`, 8,994-job successful local build reported in S04 §4.

### PR-010-046 — Signed owner cosets in the additive CRT group

**Classification:** Universal exact group/coset identity.  **Statement.** Let \(P\) be a squarefree product of odd primes, \(G=\mathbb Z/P\mathbb Z\) additively, \(\pi_p:G\to\mathbb Z/p\mathbb Z\) the reduction map, and \(\operatorname{Ker}_p=\ker\pi_p\). The raw paired obstruction at stage \(p\mid P\) equals the union of cosets \((M+\operatorname{Ker}_p)\cup(-M+\operatorname{Ker}_p)\).  **Proof.** Every fiber of a group homomorphism over residue \(a\) is an affine coset of its kernel.  **Scope:** Every finite squarefree odd-prime CRT modulus.  **Sources:** S03 §7; S04 §3–4; S01 §6.

### PR-010-047 — Kernel coincidence and sign orbit

**Classification:** Universal exact congruence/group identity.  **Statement.** For \(p\mid P\), \(M+\operatorname{Ker}_p=-M+\operatorname{Ker}_p\iff p\mid2M\); for odd \(p\), this is equivalent to \(p\mid M\). The orbit \(\{M,-M\}\) modulo \(p\) has cardinality \(\nu_p\).  **Proof.** Two cosets coincide exactly when their difference \(2M\) belongs to the kernel.  **Scope:** Every odd prime stage.  **Sources:** S03 §7; S04 §3.

### PR-010-048 — Higher signed CRT cell cardinality

**Classification:** Universal exact finite CRT theorem.  **Statement.** For a squarefree modulus \(P=\prod_{p\in S}p\), nonempty \(J\subseteq S\), and signs \(\epsilon:J\to\{\pm1\}\), the set \(\{R\bmod P:R\equiv\epsilon(p)M\pmod p\ \forall p\in J\}\) is one affine coset of \(\bigcap_{p\in J}\operatorname{Ker}_p\) and has cardinality \(P/\prod_{p\in J}p\).  **Proof.** CRT fixes one coordinate for each \(p\in J\) and permits any residue at the other primes.  **Scope:** All finite distinct odd-prime families and sign choices.  **Sources:** S01 §6; S03 §7; S04 §4.

### PR-010-049 — Pointwise fourth- and fifth-order Bonferroni weights

**Classification:** Universal exact binomial identity; source-reported Lean acceptance.  **Statement.** For integer owner multiplicity \(m\ge1\),
\[
\sum_{j=1}^{4}(-1)^{j+1}\binom mj=1-\binom{m-1}{4},\quad
\sum_{j=1}^{5}(-1)^{j+1}\binom mj=1+\binom{m-1}{5}.
\]
The corresponding weights satisfy \(T_4(m)\le1\le T_5(m)\); for \(m=0\), both weights and the obstruction indicator are 0.  **Proof.** Alternating Pascal/binomial partial-sum identity, with nonnegative binomial coefficients.  **Scope:** Every nonnegative integer multiplicity.  **Formal evidence:** `LPFFiniteBonferroni.lean`, source-reported 8,995-job successful build in S04 §5.

### PR-010-050 — Finite-family intersection moment identity

**Classification:** Universal exact double-counting theorem; source-reported Lean acceptance.  **Statement.** On finite carrier \(X\) and finite event family \((A_i)_{i\in I}\), with \(m(x)=|\{i:x\in A_i\}|\), for every \(j\ge1\),
\[
\boxed{\sum_{x\in X}\binom{m(x)}j=\sum_{\substack{J\subseteq I\\|J|=j}}\left|\bigcap_{i\in J}A_i\right|=I_j.}
\]
**Proof.** Both sides count pairs \((x,J)\) with \(x\in X\), \(J\subseteq\{i:x\in A_i\}\), \(|J|=j\).  **Scope:** Every finite candidate carrier and indexed set family.  **Formal evidence:** `LPFBonferroniIntersectionSums.lean`, source-reported 8,996-job successful build in S04 §6.

### PR-010-051 — Finite-set Bonferroni union enclosure

**Classification:** Universal exact finite combinatorial theorem; source-reported Lean acceptance.  **Statement.** With \(I_j\) defined in PR-010-050,
\[
\boxed{I_1-I_2+I_3-I_4\le\left|\bigcup_{i\in I}A_i\right|\le I_1-I_2+I_3-I_4+I_5.}
\]
**Proof.** Sum PR-010-049 pointwise over \(X\); use PR-010-050 to convert multiplicity moments into intersection cardinalities.  **Scope:** Every finite set family on a common carrier, with arithmetic interpreted over \(\mathbb Z\) for alternating sums.  **Formal evidence:** S04 §5–6, focused modules 8,995 and 8,996 jobs.

### PR-010-052 — Physical first-owner bound from Bonferroni envelopes

**Classification:** Universal exact conditional finite-set inequality.  **Statement.** On the exact physical proper-owner carrier, define \(T_{4,<p}\) from events with stage \(q<p\), and \(T_{5,\le p}\) from events with stage \(q\le p\). Then
\[
\boxed{N_p+T_{4,<p}\le T_{5,\le p}}.
\]
Equivalently, in integer arithmetic, \(N_p\le T_{5,\le p}-T_{4,<p}\), and
\[
\boxed{\delta_p\le p(T_{5,\le p}-T_{4,<p})-\nu_p C_{p^-}}.
\]
**Proof.** Combine \(U_{\le p}=U_{<p}+N_p\) with the lower envelope \(T_{4,<p}\le U_{<p}\) and upper envelope \(U_{\le p}\le T_{5,\le p}\). Multiply by \(p>0\) and subtract \(\nu_pC_{p^-}\).  **Scope:** Every finite physical common carrier with complete event definitions and first-owner union identity.  **Sources:** S03 §6; S04 §7 (physical specialization prepared as `LPFPhysicalBonferroni.lean`).

### PR-010-053 — Raw-to-strict intersection containment

**Classification:** Universal exact set-theoretic implication.  **Statement.** If \(B_p^{\mathrm{strict}}\subseteq B_p^{\mathrm{affine}}\) for every stage \(p\) on a common finite carrier, then for any finite stage set \(J\), \(\bigcap_{p\in J}B_p^{\mathrm{strict}}\subseteq\bigcap_{p\in J}B_p^{\mathrm{affine}}\). In particular, their sums over all \(j\)-subsets satisfy \(I_j^{\mathrm{strict}}\le I_j^{\mathrm{affine}}\).  **Proof.** Membership in every strict event implies membership in every corresponding affine envelope event; take finite cardinalities and sums.  **Scope:** Every finite pair of indexed event families with individual-stage containment.  **Sources:** S04 §3, §7.

## 9. V4 prime-free detection and source-reported formal receipts

### PR-010-054 — Integer-stage zero detection and least divisor

**Classification:** Universal exact arithmetic.  **Statement.** For integer \(n\ge4\) composite, the detection-zero set \(Z_n=\{d:2\le d\le\lfloor\sqrt n\rfloor,\ d\mid n\}\) is populated and \(\min Z_n=\operatorname{LPF}(n)\).  **Proof.** The least prime factor divides \(n\) and is at most \(\sqrt n\); every positive divisor \(d\ge2\) has a prime divisor at most \(d\), so the least positive detection divisor equals LPF.  **Scope:** Every composite integer \(n\ge4\).  **Sources:** S06–S07.

### PR-010-055 — V4 first-owner detection equivalence

**Classification:** Universal exact conditional arithmetic; source-reported successful Lean target.  **Statement.** For \(n\ge2\), integer \(2\le d\le\lfloor\sqrt n\rfloor\), with `firstOwnerAt(n,d)` meaning \(d\mid n\) and every integer \(2\le j<d\) satisfies \(n\bmod j>0\),
\[
\boxed{\operatorname{firstOwnerAt}(n,d)\iff Z_n\ne\varnothing\ \land\ \operatorname{unitYV4}(n)=d.}
\]
**Proof.** The first dividing integer in the detection prefix is the minimum of \(Z_n\).  **Scope:** Every integer stage inside the square-root detection horizon.  **Evidence:** S06–S07 list `firstOwnerAt_iff_unitYV4`; local `V4DetectionOwnerBridge.lean` target reported successful at 8,954 jobs.

### PR-010-056 — Prime case and the V4 Unit fallback

**Classification:** Universal exact arithmetic.  **Statement.** For every prime \(n\ge2\), \(Z_n=\varnothing\) and the defined fallback gives \(\operatorname{unitYV4}(n)=n=\operatorname{LPF}(n)\). For composite \(n\ge4\), PR-010-054 gives \(\operatorname{unitYV4}(n)=\operatorname{LPF}(n)\). Thus \(\operatorname{unitYV4}(n)=\operatorname{LPF}(n)\) for all integers \(n\ge2\).  **Proof.** Prime/composite dichotomy and the definition of the fallback.  **Scope:** Every integer \(n\ge2\).  **Sources:** S06–S07; the sources designate the separate compatibility module as a subsequent Lean formalization unit.

### PR-010-057 — V4 Square coordinate as the greatest small divisor

**Classification:** Universal exact arithmetic.  **Statement.** For \(n\ge2\), let \(Y(n)=\max\{d:d\mid n,\ d\le\sqrt n\}\). Then \(\operatorname{squareYV4}(n)=Y(n)\), using the fallback 1 on prime inputs; furthermore \(Y(n)=\sqrt n\iff n\) is a perfect square.  **Proof.** For composite \(n\), detection zeros are precisely divisors in \([2,\sqrt n]\), and their maximum equals the largest divisor in \([1,\sqrt n]\). For prime \(n\), 1 is the only eligible divisor. Equality with the square root holds precisely for an integral square root dividing \(n\).  **Scope:** Every integer \(n\ge2\).  **Sources:** S06–S07.

### PR-010-058 — Source-reported compilation and axiom receipts, September 22

**Classification:** Exact bounded formal-build evidence as reported in LedgerLog.  **Statement.** The cited September 22 source reports provide these successful targeted build receipts: `V4DetectionOwnerBridge.lean` 8,954 jobs (S06–S07); `LPFCRTCosetIntersections.lean` 8,994 jobs, `LPFFiniteBonferroni.lean` 8,995 jobs, `LPFBonferroniIntersectionSums.lean` 8,996 jobs (S04); `UnitModularComplementaryDivisibility.lean` 9,031 jobs (S05, S08); and `UnitModularComplementaryOwnerMatching.lean` 9,032 jobs (S05). The GateG V4 full-build checkpoint reports 9,315 jobs (S11), and the V8_3 full-project checkpoint reports 9,313 jobs (S04). The named GateG owner theorems and the Nugget B/C receipts report accepted axiom dependencies `[propext, choice, Quot.sound]`.  **Scope:** These named checkpoints and local source snapshots, as reported on September 22.  **Sources:** S04–S08, S11–S12.

## 10. Finite experimental results

### PR-010-059 — Finite 19UP eight-fracture base/sidecar census

**Classification:** Source-reported finite exact run population.  **Statement.** The September 21 first completed integrated generator run enumerated even targets \(4\le E\le1{,}000{,}000\): 499,999 base-target rows; 8 prescribed fracture rows per base target; 3,999,992 Partition rows; 10/10 completed chunks of 50,000 even targets, and 0 reported Partition no-pair rows. The reported wall time was 177.51 seconds.  **Proof/verification.** The arithmetic total is \((1{,}000{,}000-4)/2+1=499{,}999\); multiplication by 8 gives 3,999,992. Source-reported completion log supplies the other run fields.  **Scope:** This exact eight-fracture generator configuration and target range.  **Source:** S01 §8.2; S02 §8.2.

### PR-010-060 — Finite selector-branch census and branch equality

**Classification:** Source-reported finite exact scan plus universal factorization identity.  **Statement.** In the even targets \(100\le E\le200\), the earlier selected-branch scan reports 51 targets; 10 YZ hits, 10 WV hits, 17 ST hits, 25 unique hits across the three selectors and 26 misses. If \(Y\) is a prime divisor of even \(E>4\), with \(Z=E-Y\), then \(Y,Z\) are both prime exactly when \(E=2Y\); likewise for prime divisor \(W\) and \(V=E-W\), \(W,V\) are prime exactly when \(E=2W\).  **Proof.** Write \(E=Yk\), \(k\ge2\). Then \(Z=Y(k-1)\); primality of \(Z\) forces \(k-1=1\), giving \(E=2Y\). The same argument holds for \(W\). Source scan supplies the finite counts.  **Scope:** Universal prime-divisor selector equivalence; finite observed census for the indicated 51 even targets.  **Source:** S01 §7.1–7.2.

### PR-010-061 — Exact rational fracture duplication

**Classification:** Universal exact rational arithmetic and source-specific configuration.  **Statement.** Fractures \(2/5\) and \(4/10\) denote equal rational anchors; for any even target \(E\), their left/right rational Partition anchor positions and witness-distance objective agree. The initial eight-fracture run retained both labels as separately indexed experimental rows.  **Proof.** Rational reduction gives \(4/10=2/5\), and the anchor formulas depend on the rational value.  **Scope:** Every even target; the source-reported eight-fracture configuration.  **Sources:** S01 §7.3, §8.2; S02 §8.

---

## 11. Result register and proof-source distinction

**Record IDs:** `PR-010-001` through `PR-010-061`, each with hypotheses, derivation, application domain, and assigned source IDs.  
**Universal exact arithmetic:** typed composition, Partition anchors, OMC ownership and saturation equivalence, modular signature carry/borrow/product, cofactor ownership, additive CRT cells, strict physical owner conservation, Bonferroni identities, V4 detection-to-LPF correspondence.  
**Conditional exact theorems:** witness-distance bounds, saturated-source owner map, matching OMC/physical and upper-envelope finite carriers, paired cofactor identities.  
**Source-reported formal receipts:** the specific successful local Lean module builds and displayed axiom dependencies in S03–S08 and S11.  
**Finite exact populations:** initial eight-fracture 19UP generator, 100–200 selector scan, specified September 22 build/checkpoint populations.

**Namespace commitments:** the physical stage \(p\), OMC source \(s\), OMC owner \(r\), Partition denominator \(q\), V4 integer detection stage \(d\), physical radius \(R\), and physical ideal mass \(A_{\mathrm{phys}}\) are separately typed. All physical and OMC cardinalities refer to their named carriers.
