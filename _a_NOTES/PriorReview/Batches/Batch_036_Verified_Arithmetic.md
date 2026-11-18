# Batch 036 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Assignment:** Batch 036, 2 Markdown sources, 79,866 catalogued source bytes  
**Record namespace:** `PR-036-*`  
**Compilation date:** 2026-10-13

## Source register

| Ref | Source | Catalogued bytes | Original directory |
|---|---|---:|---|
| S01 | [5UP_TrackA_v2_Research_Continuity_Checkpoint_2026-10-10.md](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view) | 35,375 | `CheckPoint-TrackA_v2-Oct10/` |
| S02 | [5UP_C4_API_Addition_and_Reference_2026-10-06.md](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view) | 44,491 | `checkpoint_2026-10-05/` |

## Evidence classes

**Universal exact arithmetic:** an identity derived for every admissible input. **Universal exact conditional theorem:** an implication under displayed hypotheses. **Exact mathematical definition:** a source-defined coordinate, set, or predicate. **Source-reported accepted Lean theorem:** an identified declaration in the source-reported accepted Fix2 kernel. **Exact finite arithmetic:** a concrete integer fixture. **Source-reported bounded formal validation:** specified accepted build, declaration, or check populations.

## Numbered mathematical records

### PR-036-001 — Physical parity-clipped radius carrier

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal P_M=\{R\in\mathbb N:0\le R\le M-3,\ R\bmod2\ne M\bmod2\}$, with target $E=2M$.

**Hypotheses:** M >= 3.

**Proof / exact derivation:** Select the inclusive nonnegative radius interval and the opposite-parity class.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-002 — Physical carrier cardinality

**Classification:** Universal exact arithmetic.

**Statement:** $|\mathcal P_M|=\lfloor(M-1)/2\rfloor$.

**Hypotheses:** M >= 3.

**Proof / exact derivation:** Enumerate every second integer in the interval 0 to M−3.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-003 — Physical ascending row-index bijection

**Classification:** Universal exact arithmetic.

**Statement:** $R_M(j)=((M+1)\bmod2)+2j$, $0\le j<\lfloor(M-1)/2\rfloor$.

**Hypotheses:** M >= 3; j an integer in the displayed range.

**Proof / exact derivation:** The first allowed radius has the opposite parity to M; subsequent radii advance by two.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-004 — Complementary reflected endpoints

**Classification:** Universal exact arithmetic.

**Statement:** $L=M-R$, $U=M+R$ and $L+U=2M$.

**Hypotheses:** Integer midpoint M >= 3; physical radius R in P_M.

**Proof / exact derivation:** Expand the endpoint sum.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-005 — Physical product parabola

**Classification:** Universal exact arithmetic.

**Statement:** $C=LU=(M-R)(M+R)=M^2-R^2$.

**Hypotheses:** Integer midpoint M >= 3; physical radius R in P_M.

**Proof / exact derivation:** Use the difference-of-squares factorization.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-006 — Physical odd endpoint bounds

**Classification:** Universal exact arithmetic.

**Statement:** $3\le L\le M\le U\le E-3$ and $L\equiv U\equiv1\pmod2$.

**Hypotheses:** Integer midpoint M >= 3; physical radius R in P_M.

**Proof / exact derivation:** Apply the radius bound and opposite-parity condition.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-007 — Diagonal admissibility

**Classification:** Universal exact conditional theorem.

**Statement:** $0\in\mathcal P_M\iff M\equiv1\pmod2$.

**Hypotheses:** M >= 3.

**Proof / exact derivation:** Substitute radius zero in the physical carrier definition.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-008 — Proper prime obstruction

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{ProperHit}(q,x)\iff \operatorname{Prime}(q)\land q\mid x\land q<x$.

**Hypotheses:** Integer endpoint x >= 3; prime candidate q.

**Proof / exact derivation:** Define a proper prime-factor strike with strict endpoint inequality.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-009 — Processed physical survivor partition

**Classification:** Universal exact conditional theorem.

**Statement:** $S_{M,z}=G_M\ \dot\cup\ \coprod_qO_{M,z,q}$ and $|S_{M,z}|=|G_M|+\sum_q|O_{M,z,q}|$.

**Hypotheses:** M >= 3; processed proper prime cutoff z; G_M final prime-pair radii; complete unique remaining first-owner slices O.

**Proof / exact derivation:** Use the unique earliest remaining proper obstruction on each nonwitness processed row; count the disjoint union.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-010 — Strict owner-mass criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $|G_M|>0\iff\sum_q|O_{M,z,q}|<|S_{M,z}|$.

**Hypotheses:** The complete disjoint survivor/owner partition of the preceding result.

**Proof / exact derivation:** Isolate witness cardinality in the exact finite count.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-011 — Product witness criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $\Omega(LU)=2\iff\operatorname{Prime}(L)\land\operatorname{Prime}(U)$.

**Hypotheses:** Integer physical endpoints L,U >= 3.

**Proof / exact derivation:** Use $\Omega(LU)=\Omega(L)+\Omega(U)$ and the exact one-prime-factor criterion.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §3.

### PR-036-012 — Primorial cofactor floor for distinct support

**Classification:** Universal exact conditional theorem.

**Statement:** $\omega(n)=K,\ P\mid n,\ P\ \mathrm{prime}\implies n/P\ge p_{K-1}^{\#}$ and $n\ge Pp_{K-1}^{\#}$.

**Hypotheses:** Integer n >= 2, K >= 2 distinct prime divisors, P a selected prime divisor.

**Proof / exact derivation:** After removing one occurrence of P, the other K−1 distinct primes remain; their product is at least the first (K−1)-prime primorial.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §7.

### PR-036-013 — Explicit distinct-support cofactor floors

**Classification:** Universal exact conditional theorem.

**Statement:** For $K=2,3,4,5$, respectively, $n/P\ge2,6,30,210$.

**Hypotheses:** The preceding distinct-support cofactor hypotheses.

**Proof / exact derivation:** Evaluate first-prime primorials $2$, $2\cdot3$, $2\cdot3\cdot5$, $2\cdot3\cdot5\cdot7$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §7.

### PR-036-014 — Selected-prime additive gap bound

**Classification:** Universal exact conditional theorem.

**Statement:** $n-P\ge P(p_{K-1}^{\#}-1)$.

**Hypotheses:** The preceding primorial floor hypotheses.

**Proof / exact derivation:** Subtract P from $n\ge Pp_{K-1}^{\#}$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §7.

### PR-036-015 — Squarefree three-prime ordered-LPF floor

**Classification:** Universal exact conditional theorem.

**Statement:** $n\ge P\operatorname{nextPrime}(P)\operatorname{nextPrime}(\operatorname{nextPrime}(P))$.

**Hypotheses:** Squarefree n with omega(n)=3 and P=LPF(n).

**Proof / exact derivation:** The two remaining distinct prime factors follow P in strictly ascending prime order.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §7.

### PR-036-016 — Prime-square cofactor identities

**Classification:** Universal exact conditional theorem.

**Statement:** $n=P^2\implies n/P=P$ and $n\ge2P$; for prime $P\ge5$, $n\ge4P$.

**Hypotheses:** Prime P and n=P².

**Proof / exact derivation:** Multiply the inequalities P>=2 and, respectively, P>=5 by P.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §7.

### PR-036-017 — Prime times squared-prime floor

**Classification:** Universal exact conditional theorem.

**Statement:** $n=Pq^2\implies n\ge4P$.

**Hypotheses:** Primes P,q.

**Proof / exact derivation:** Use q>=2 and q²>=4.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §7.

### PR-036-018 — Factorial–primorial channel decomposition

**Classification:** Universal exact conditional theorem.

**Statement:** $A=N!=\Gamma W$, $W=N^{\#}$, $r=a+tW$ with $0\le t<\Gamma$ and $\gcd(a,W)=1$.

**Hypotheses:** Positive index N, 0<=r<A, a the canonical reduced residue modulo W.

**Proof / exact derivation:** Use the integer quotient/remainder of r by W and $A/W=\Gamma$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.1.

### PR-036-019 — Higher-prime raw Wave strike phase

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(j\Gamma W+a+tW)\iff t\equiv-j\Gamma-aW^{-1}\pmod q$.

**Hypotheses:** Prime q>N, W=N#, and integers j,a,t.

**Proof / exact derivation:** Since gcd(q,W)=1, multiply the raw divisibility congruence by $W^{-1}$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.1.

### PR-036-020 — Fixed-target anchored endpoints

**Classification:** Universal exact arithmetic.

**Statement:** $L_j(r)=jA+r$, $U_j(r)=E-jA-r$, $K_j(r)=M-jA-r$; $L_j(r)+U_j(r)=E$.

**Hypotheses:** E=2M and arbitrary integer anchor A, index j and offset r.

**Proof / exact derivation:** Cancel the opposite signed anchor and offset terms.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.3.

### PR-036-021 — Reflected endpoint zero phases

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid L_j(r)\iff j\equiv-rA^{-1}\pmod q$; $q\mid U_j(r)\iff j\equiv(E-r)A^{-1}\pmod q$.

**Hypotheses:** Prime q with gcd(q,A)=1; fixed E,A,r.

**Proof / exact derivation:** Solve each linear congruence using the inverse of A modulo q.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.3.

### PR-036-022 — Reflected-phase coalescence

**Classification:** Universal exact conditional theorem.

**Statement:** $-rA^{-1}\equiv(E-r)A^{-1}\pmod q\iff q\mid E$.

**Hypotheses:** Prime q with gcd(q,A)=1.

**Proof / exact derivation:** Subtract the reflected phases; multiplication by invertible $A^{-1}$ preserves zero equivalence.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.3.

### PR-036-023 — Primorial-lift signed recurrence

**Classification:** Universal exact conditional theorem.

**Statement:** $\Delta_j=Q_jS_j-\mathcal L A_j$; $\Delta_j=(q_j-\nu_j)\Delta_{j-1}+Q_{j-1}\operatorname{localGain}_j$.

**Hypotheses:** Source-defined primorial-lift stage population S_j, products Q_j and A_j, reference length L, stage prime q_j, and coalescence branch ν_j in {1,2}.

**Proof / exact derivation:** Apply the source-defined stage updates and collect the discrepancy terms.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.4.

### PR-036-024 — Signed Flicker cardinality identity

**Classification:** Universal exact arithmetic.

**Statement:** $|G\prime|-|G|=|G\prime\setminus G|-|G\setminus G\prime|$, where $G\prime$ denotes the successor set.

**Hypotheses:** Finite G and G-prime indexed in one shared universe.

**Proof / exact derivation:** Partition both sets into intersection and exclusive differences and cancel the common intersection.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §5.4.

### PR-036-025 — Shared-frame paired-intersection sufficient condition

**Classification:** Universal exact conditional theorem.

**Statement:** $|L_F(T)|+|U_F(T)|>|J|\implies|L_F(T)\cap U_F(T)|>0$.

**Hypotheses:** Finite legal row frame J; two sets of prime endpoints L_F(T),U_F(T) contained in J for the same target T.

**Proof / exact derivation:** By inclusion–exclusion, $|A\cap B|=|A|+|B|-|A\cup B|$, and $|A\cup B|\le|J|$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §8 A4.

### PR-036-026 — Staged Track A v0.1.1 formal audit

**Classification:** Source-reported bounded formal validation.

**Statement:** The October 10 source records 10 accepted staged declaration reports for `TrackA_ExactPrefixOwnerLedger` v0.1.1.

**Hypotheses:** The source-reported v0.1.1 staged release under Lean 4.35.0-rc3.

**Proof / exact derivation:** Preserve the accepted report population and pinned release.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §4.1.

### PR-036-027 — Staged Track A v0.2.1 formal audit

**Classification:** Source-reported bounded formal validation.

**Statement:** The October 10 source records a 9,101-job dependency build, 10 base reports and 17 new accepted staged reports for the placed-prefix bridge v0.2.1.

**Hypotheses:** The source-reported v0.2.1 staged release under Lean 4.35.0-rc3.

**Proof / exact derivation:** Preserve the formal acceptance scope for physical window periods, remainder arcs and source rescues.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §4.1.

### PR-036-028 — Exact E=68 translated-phase fixture

**Classification:** Exact finite arithmetic.

**Statement:** At $E=68$ and translated phase $a=2$, the recorded translated-phase telescope equals $27/7$ and the physical Goldbach count equals $2$.

**Hypotheses:** The source-specified legacy translated-phase definition, E=68, a=2.

**Proof / exact derivation:** Record the cited direct finite evaluation of the two distinct functions.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S01](https://drive.google.com/file/d/1KyBK2znyorVfJEvMpFGNRqzpuBurFvBD/view), §4.3.

### PR-036-029 — Canonical signed quotient–remainder state

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{encode}_q(X)=(X\operatorname{ediv}q,X\bmod q)$, $\operatorname{decode}_q(Q,\rho)=qQ+\rho$, $\operatorname{Canonical}_q(Q,\rho)\iff0\le\rho<q$.

**Hypotheses:** Integer X,Q,rho,q; canonical bounds use q>0.

**Proof / exact derivation:** Exact C4 SignedQR definitions.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.1.

**Lean declaration(s):** `MURHPC.SignedQR.encode; decode; Canonical`.

### PR-036-030 — Signed QR reconstruction

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{decode}_q(\operatorname{encode}_q(X))=X$.

**Hypotheses:** Integers X,q.

**Proof / exact derivation:** Lean `decode_encode` via integer quotient/remainder reconstruction.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.decode_encode`.

### PR-036-031 — Canonical signed encoding

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies\operatorname{Canonical}_q(\operatorname{encode}_q(X))$.

**Hypotheses:** Integer X and modulus q>0.

**Proof / exact derivation:** Lean `encode_canonical`; positive-modulus remainder bounds.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.encode_canonical`.

### PR-036-032 — Canonical QR uniqueness

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{Canonical}_q(c)\land\operatorname{Canonical}_q(d)\land\operatorname{decode}_q(c)=\operatorname{decode}_q(d)\implies c=d$.

**Hypotheses:** Integer modulus q>0 and pairs c,d.

**Proof / exact derivation:** Lean `canonical_unique`; uniqueness of Euclidean quotient and remainder.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.canonical_unique`.

### PR-036-033 — Canonical encode–decode round trip

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{Canonical}_q(c)\implies\operatorname{encode}_q(\operatorname{decode}_q(c))=c$.

**Hypotheses:** Positive integer-valued q and canonical signed pair c.

**Proof / exact derivation:** Lean `encode_decode` from canonical uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.encode_decode`.

### PR-036-034 — Exact QR coordinate reconstruction criterion

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $X=qQ+\rho\land0\le\rho<q\implies\operatorname{encode}_q(X)=(Q,\rho)$.

**Hypotheses:** Integer q>0 and integers X,Q,rho.

**Proof / exact derivation:** Lean `encode_of_reconstruction` applies canonical uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.encode_of_reconstruction`.

### PR-036-035 — Signed QR encoding injectivity

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{encode}_q(X)=\operatorname{encode}_q(Y)\implies X=Y$.

**Hypotheses:** Integers q,X,Y.

**Proof / exact derivation:** Lean `encode_injective` followed by decode reconstruction.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.encode_injective`.

### PR-036-036 — Unique canonical signed state

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies\exists!c:\ \operatorname{Canonical}_q(c)\land\operatorname{decode}_q(c)=X$.

**Hypotheses:** Integer X, modulus q>0.

**Proof / exact derivation:** Lean `unique_coordinate` using encode existence and canonical uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §12.2.

**Lean declaration(s):** `MURHPC.SignedQR.unique_coordinate`.

### PR-036-037 — Signed carry normalization definition

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{normalize}_q(Q,r)=(Q+(r\operatorname{ediv}q),\ r\bmod q)$.

**Hypotheses:** Integer modulus q and integer pair (Q,r).

**Proof / exact derivation:** Define a carried QR pair by Euclidean division of its residual.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §13.

**Lean declaration(s):** `MURHPC.SignedQR.normalize`.

### PR-036-038 — Normalization preserves the decoded integer

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{decode}_q(\operatorname{normalize}_q(c))=\operatorname{decode}_q(c)$.

**Hypotheses:** Integers q and pair c.

**Proof / exact derivation:** Lean `normalize_decodes`, using $q(r\operatorname{ediv}q)+(rmod q)=r$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §13.

**Lean declaration(s):** `MURHPC.SignedQR.normalize_decodes`.

### PR-036-039 — Normalization canonicality

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies\operatorname{Canonical}_q(\operatorname{normalize}_q(c))$.

**Hypotheses:** Positive integer-valued q; integer pair c.

**Proof / exact derivation:** Lean `normalize_canonical`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §13.

**Lean declaration(s):** `MURHPC.SignedQR.normalize_canonical`.

### PR-036-040 — Canonicalization equals decode–encode

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies\operatorname{normalize}_q(c)=\operatorname{encode}_q(\operatorname{decode}_q(c))$.

**Hypotheses:** Integer q>0; integer pair c.

**Proof / exact derivation:** Lean `normalize_eq_encode` combines reconstruction with canonical uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §13.

**Lean declaration(s):** `MURHPC.SignedQR.normalize_eq_encode`.

### PR-036-041 — Canonical normalization fixed point

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{Canonical}_q(c)\implies\operatorname{normalize}_q(c)=c$.

**Hypotheses:** Integer q>0; canonical pair c.

**Proof / exact derivation:** Lean `normalize_fixed`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §13.

**Lean declaration(s):** `MURHPC.SignedQR.normalize_fixed`.

### PR-036-042 — Exact signed QR shift

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{encode}_q(X+qk)=((\operatorname{encode}_q(X)).1+k,(\operatorname{encode}_q(X)).2)$.

**Hypotheses:** Integer q>0, X,k integers.

**Proof / exact derivation:** Lean `encode_shift`, `quotient_shift`, `residual_shift`; direct quotient increment and residue preservation.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §14.

**Lean declaration(s):** `MURHPC.SignedQR.encode_shift; quotient_shift; residual_shift`.

### PR-036-043 — Signed zero-residual divisibility

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $(\operatorname{encode}_q(X)).2=0\iff q\mid X$.

**Hypotheses:** Integers X,q.

**Proof / exact derivation:** Lean `residual_zero_iff`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §14.

**Lean declaration(s):** `MURHPC.SignedQR.residual_zero_iff`.

### PR-036-044 — Signed zero-fiber cofactor reconstruction

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $(\operatorname{encode}_q(X)).2=0\implies X=q(\operatorname{encode}_q(X)).1$.

**Hypotheses:** Integers X,q, encoded zero residual.

**Proof / exact derivation:** Lean `zero_fiber_reconstruct` and decode reconstruction.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §14.

**Lean declaration(s):** `MURHPC.SignedQR.zero_fiber_reconstruct`.

### PR-036-045 — Signed addition reconstruction

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{decode}_q(\operatorname{add}_q(c,d))=\operatorname{decode}_q(c)+\operatorname{decode}_q(d)$.

**Hypotheses:** Integer q and signed QR pairs c,d.

**Proof / exact derivation:** Lean `add_decodes`: add represented integers and normalize carried remainder.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §15.

**Lean declaration(s):** `MURHPC.SignedQR.add; add_decodes`.

### PR-036-046 — Signed addition canonicality

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies\operatorname{Canonical}_q(\operatorname{add}_q(c,d))$.

**Hypotheses:** Integer q>0 and pairs c,d.

**Proof / exact derivation:** Lean `add_canonical`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §15.

**Lean declaration(s):** `MURHPC.SignedQR.add_canonical`.

### PR-036-047 — Signed addition of encoded operands

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{add}_q(\operatorname{encode}_q(X),\operatorname{encode}_q(Y))=\operatorname{encode}_q(X+Y)$.

**Hypotheses:** Integer q>0; signed X,Y.

**Proof / exact derivation:** Lean `add_encoded`; normalized addition and QR uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §15.

**Lean declaration(s):** `MURHPC.SignedQR.add_encoded`.

### PR-036-048 — Exact signed Wave coordinate

**Classification:** Exact mathematical definition.

**Statement:** $V(j,\Gamma,W,a,t)=j\Gamma W+a+tW$ and $\operatorname{coordinate}_q(j,\Gamma,W,a,t)=\operatorname{encode}_q(V)$.

**Hypotheses:** Integer q,j,Gamma,W,a,t.

**Proof / exact derivation:** Define Wave value, quotient and residual projections, and base $B=V(j,\Gamma,W,a,0)$.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §§4.2,16.

**Lean declaration(s):** `MURHPC.ShearWave.coordinate; quotient; residual; base`.

### PR-036-049 — Wave QR reconstruction

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $V(j,\Gamma,W,a,t)=q\operatorname{quotient}_q+\operatorname{residual}_q$.

**Hypotheses:** Integer q and Wave parameters.

**Proof / exact derivation:** Lean `reconstruct` uses SignedQR decode–encode.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §17.

**Lean declaration(s):** `MURHPC.ShearWave.reconstruct`.

### PR-036-050 — Wave canonical residual bounds

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies0\le\operatorname{residual}_q<q$.

**Hypotheses:** Integer modulus q>0 and Wave parameters.

**Proof / exact derivation:** Lean `canonical`, inherited from canonical signed encoding.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §17.

**Lean declaration(s):** `MURHPC.ShearWave.canonical`.

### PR-036-051 — Wave residual Ray coordinate

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{coordinate}_q(j,\Gamma,W,a,t+kq)=(Q+kW,\rho)$ for $(Q,\rho)=\operatorname{coordinate}_q(j,\Gamma,W,a,t)$.

**Hypotheses:** Integer q>0 and arbitrary integers j,Gamma,W,a,t,k.

**Proof / exact derivation:** Lean `coordinate_ray`, `quotient_ray`, `residual_ray`; the Wave value increases by kqW.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §18.

**Lean declaration(s):** `MURHPC.ShearWave.coordinate_ray; quotient_ray; residual_ray`.

### PR-036-052 — Bézout inverse Wave phase

**Classification:** Exact mathematical definition.

**Statement:** $Wu+qv=1$, $B=j\Gamma W+a$, $t_0=(u(\rho-B))\bmod q$.

**Hypotheses:** Integer q,W,u,v,j,Gamma,a,rho with displayed Bézout certificate.

**Proof / exact derivation:** C4 `inversePhase` calculates the canonical phase corresponding to desired residue rho.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §§5,16.

**Lean declaration(s):** `MURHPC.ShearWave.inversePhase`.

### PR-036-053 — Bézout inverse Wave quotient

**Classification:** Exact mathematical definition.

**Statement:** $Q_0=-v(\rho-B)-W\bigl(u(\rho-B)\operatorname{ediv}q\bigr)$.

**Hypotheses:** Bézout certified parameters as in the preceding definition.

**Proof / exact derivation:** C4 `inverseQuotient` reconstructs the signed quotient.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §§5,16.

**Lean declaration(s):** `MURHPC.ShearWave.inverseQuotient`.

### PR-036-054 — Inverse phase canonical bounds

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q>0\implies0\le t_0<q$.

**Hypotheses:** Integer q>0 and inverse-phase parameters.

**Proof / exact derivation:** Lean `inversePhase_bounds`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.inversePhase_bounds`.

### PR-036-055 — Inverse Wave full reconstruction

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $Wu+qv=1\implies V(j,\Gamma,W,a,t_0)=qQ_0+\rho$.

**Hypotheses:** Integers q,W,u,v and Wave parameters with stated Bézout equality.

**Proof / exact derivation:** Lean `inverse_reconstruct`, substituting the inverse phase and quotient formulas.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.inverse_reconstruct`.

### PR-036-056 — Full canonical inverse coordinate

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{coordinate}_q(j,\Gamma,W,a,t_0)=(Q_0,\rho)$.

**Hypotheses:** q>0, Wu+qv=1, 0<=rho<q.

**Proof / exact derivation:** Lean `inverse_coordinate`: reconstruction plus canonical uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.inverse_coordinate`.

### PR-036-057 — Residual-to-phase equivalence

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{residual}_q(j,\Gamma,W,a,t)=\rho\iff t\bmod q=t_0$.

**Hypotheses:** q>0; Wu+qv=1; 0<=rho<q.

**Proof / exact derivation:** Lean `residual_iff_phase`, inverting W via the Bézout coefficient.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.residual_iff_phase`.

### PR-036-058 — Complete affine residual fiber

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{residual}_q(j,\Gamma,W,a,t)=\rho\iff\exists k\in\mathbb Z,\ t=t_0+kq$.

**Hypotheses:** q>0; Wu+qv=1; 0<=rho<q.

**Proof / exact derivation:** Lean `residual_fiber_iff`, using exact congruence class characterization.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.residual_fiber_iff`.

### PR-036-059 — Unique canonical phase

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\exists!t\in\mathbb Z:\ (0\le t<q)\land\operatorname{residual}_q(j,\Gamma,W,a,t)=\rho$.

**Hypotheses:** q>0; Wu+qv=1; 0<=rho<q.

**Proof / exact derivation:** Lean `phase_unique` from the canonical inverse phase and congruence uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.phase_unique`.

### PR-036-060 — Inverse Ray full coordinate

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{coordinate}_q(j,\Gamma,W,a,t_0+kq)=(Q_0+kW,\rho)$.

**Hypotheses:** q>0; Wu+qv=1; 0<=rho<q; integer k.

**Proof / exact derivation:** Lean `inverse_ray_coordinate` combines inverse-coordinate and Ray theorems.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §19.

**Lean declaration(s):** `MURHPC.ShearWave.inverse_ray_coordinate`.

### PR-036-061 — Wave residual-zero divisibility equivalence

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{residual}_q(j,\Gamma,W,a,t)=0\iff q\mid V(j,\Gamma,W,a,t)$.

**Hypotheses:** Integer Wave parameters and modulus q.

**Proof / exact derivation:** Lean `zero_residual_iff`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §20.

**Lean declaration(s):** `MURHPC.ShearWave.zero_residual_iff`.

### PR-036-062 — Wave zero-fiber cofactor

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{residual}_q=0\implies V=q\operatorname{quotient}_q$.

**Hypotheses:** Signed Wave state with zero residual.

**Proof / exact derivation:** Lean `zero_fiber_cofactor`, using exact Wave reconstruction.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §20.

**Lean declaration(s):** `MURHPC.ShearWave.zero_fiber_cofactor`.

### PR-036-063 — Wave zero-fiber phase

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $q\mid V(j,\Gamma,W,a,t)\iff t\bmod q=\operatorname{inversePhase}(q,u,j,\Gamma,W,a,0)$.

**Hypotheses:** q>0 and Wu+qv=1.

**Proof / exact derivation:** Lean `zero_fiber_phase`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §20.

**Lean declaration(s):** `MURHPC.ShearWave.zero_fiber_phase`.

### PR-036-064 — Segment Shear invariance

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $V(j+h,\Gamma,W,a,t-h\Gamma)=V(j,\Gamma,W,a,t)$ and $\operatorname{coordinate}_q(j+h,\Gamma,W,a,t-h\Gamma)=\operatorname{coordinate}_q(j,\Gamma,W,a,t)$.

**Hypotheses:** Arbitrary integers q,j,Gamma,W,a,t,h.

**Proof / exact derivation:** The transformed Wave value cancels hGammaW; Lean `segment_transport` transports the full signed QR coordinate.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §21.

**Lean declaration(s):** `MURHPC.ShearWave.segment_transport`.

### PR-036-065 — Inverse phase segment Shear

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $t_0(j+h)=(t_0(j)-h\Gamma)\bmod q$.

**Hypotheses:** q>0; Wu+qv=1; 0<=rho<q; integer segment shift h.

**Proof / exact derivation:** Lean `inverse_segment_transport`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §21.

**Lean declaration(s):** `MURHPC.ShearWave.inverse_segment_transport`.

### PR-036-066 — Natural Signature signed lift

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{liftSignature}(Q,\rho)=((Q:\mathbb Z),(\rho:\mathbb Z))$.

**Hypotheses:** Natural-number quotient/remainder Signature.

**Proof / exact derivation:** C4 `liftSignature` casts both components to integers.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §22.

**Lean declaration(s):** `MURHPC.ShearBridge.liftSignature`.

### PR-036-067 — Signed lift preserves natural decoding

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{SignedQR.decode}_{q}(\operatorname{liftSignature}(c))=(\operatorname{decodeSignature}_q(c):\mathbb Z)$.

**Hypotheses:** Natural modulus q, natural Signature c.

**Proof / exact derivation:** Lean `lift_decodes`, by distributive compatibility of natural-to-integer casting.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §22.

**Lean declaration(s):** `MURHPC.ShearBridge.lift_decodes`.

### PR-036-068 — Natural canonical Signature lifts canonically

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{CanonicalSignature}_q(c)\implies\operatorname{SignedQR.Canonical}_q(\operatorname{liftSignature}(c))$.

**Hypotheses:** Natural modulus q and canonical natural Signature c.

**Proof / exact derivation:** Lean `lift_canonical` preserves nonnegative residual bounds.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §22.

**Lean declaration(s):** `MURHPC.ShearBridge.lift_canonical`.

### PR-036-069 — Natural and signed encoding equivalence

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{SignedQR.encode}_{q}(N)=\operatorname{liftSignature}(\operatorname{encodeSignature}_q(N))$.

**Hypotheses:** Natural q>0 and N natural.

**Proof / exact derivation:** Lean `natural_encode`, matching natural and integer QR components.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §22.

**Lean declaration(s):** `MURHPC.ShearBridge.natural_encode`.

### PR-036-070 — Canonical natural lift round trip

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{SignedQR.encode}_{q}(\operatorname{decodeSignature}_q(c))=\operatorname{liftSignature}(c)$.

**Hypotheses:** Natural q>0, canonical natural Signature c.

**Proof / exact derivation:** Lean `canonical_lift_roundtrip`, using SignedQR canonical uniqueness.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §22.

**Lean declaration(s):** `MURHPC.ShearBridge.canonical_lift_roundtrip`.

### PR-036-071 — Natural and signed addition compatibility

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{liftSignature}(\operatorname{signatureAdd}_q(\operatorname{encodeSignature}_q(X),\operatorname{encodeSignature}_q(Y)))=\operatorname{SignedQR.add}_q(\operatorname{encode}_q(X),\operatorname{encode}_q(Y))$.

**Hypotheses:** Natural q>0 and X,Y natural.

**Proof / exact derivation:** Lean `natural_add`, matching the decoded sum and canonical signature.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §23.

**Lean declaration(s):** `MURHPC.ShearBridge.natural_add`.

### PR-036-072 — Natural and signed multiplication compatibility

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{liftSignature}(\operatorname{signatureMul}_q(\operatorname{encodeSignature}_q(X),\operatorname{encodeSignature}_q(Y)))=\operatorname{SignedQR.encode}_q(XY)$.

**Hypotheses:** Natural q>0 and X,Y natural.

**Proof / exact derivation:** Lean `natural_mul`, natural multiplication and signed canonical encoding.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §23.

**Lean declaration(s):** `MURHPC.ShearBridge.natural_mul`.

### PR-036-073 — Natural and signed rebase compatibility

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{liftSignature}(\operatorname{signatureRebase}_{s,t}(c))=\operatorname{SignedQR.encode}_{t}(\operatorname{SignedQR.decode}_{s}(\operatorname{liftSignature}(c)))$.

**Hypotheses:** Natural source s, target t>0 and natural Signature c.

**Proof / exact derivation:** Lean `natural_rebase`, preserving the represented integer across target moduli.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §23.

**Lean declaration(s):** `MURHPC.ShearBridge.natural_rebase`.

### PR-036-074 — Natural and signed Wave compatibility

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $V(j,\Gamma,W,a,t)=N\implies\operatorname{ShearWave.coordinate}_q(j,\Gamma,W,a,t)=\operatorname{liftSignature}(\operatorname{encodeSignature}_q(N))$.

**Hypotheses:** Natural q>0, natural N, signed Wave value equal to N.

**Proof / exact derivation:** Lean `natural_wave`, specializing the canonical signed encoding of the Wave integer.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §23.

**Lean declaration(s):** `MURHPC.ShearBridge.natural_wave`.

### PR-036-075 — Coprime Wave phase from natural Bézout

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{coprimePhase}(q,W,j,\Gamma,a,\rho)=\operatorname{inversePhase}(q,u,j,\Gamma,W,a,\rho)$ for the C2a Bézout coefficient $u=\operatorname{bezoutLeft}(W,q)$.

**Hypotheses:** Natural q,W with gcd(W,q)=1.

**Proof / exact derivation:** C4 `coprimePhase` builds the inverse via the existing natural Bézout interface.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §24.

**Lean declaration(s):** `MURHPC.ShearBridge.coprimePhase`.

### PR-036-076 — Coprime natural phase equivalence

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\operatorname{ShearWave.residual}_{q}(j,\Gamma,W,a,t)=\rho\iff t\bmod q=\operatorname{coprimePhase}(q,W,j,\Gamma,a,\rho)$.

**Hypotheses:** Natural q>0; gcd(W,q)=1; canonical 0<=rho<q.

**Proof / exact derivation:** Lean `coprime_phase_exact` transports the signed inverse-phase theorem through the C2a Bézout certificate.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §24.

**Lean declaration(s):** `MURHPC.ShearBridge.coprime_phase_exact`.

### PR-036-077 — Unique coprime natural phase

**Classification:** Source-reported accepted Lean theorem.

**Statement:** $\exists!t\in\mathbb Z:\ 0\le t<q\land\operatorname{ShearWave.residual}_{q}(j,\Gamma,W,a,t)=\rho$.

**Hypotheses:** Natural q>0; gcd(W,q)=1; canonical 0<=rho<q.

**Proof / exact derivation:** Lean `coprime_phase_unique`.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §24.

**Lean declaration(s):** `MURHPC.ShearBridge.coprime_phase_unique`.

### PR-036-078 — Signed example arithmetic fixtures

**Classification:** Exact finite arithmetic.

**Statement:** $\operatorname{encode}_{5}(-1)=(-1,4)$; $\operatorname{encode}_{5}(-15)=(-3,0)$; $\operatorname{normalize}_{5}(2,-7)=(0,3)$.

**Hypotheses:** The three indicated integer/modulus inputs.

**Proof / exact derivation:** Evaluate integer Euclidean division and residual normalization; all are named accepted example checks.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §26.

**Lean declaration(s):** `MURHPC.ShearExamples.signed_negative; signed_negative_multiple; negative_residual_normalization`.

### PR-036-079 — C4 accepted declaration census

**Classification:** Source-reported bounded formal validation.

**Statement:** C4 Fix2 acceptance enumerates 24 SignedQR, 23 ShearWave, 12 ShearBridge and 14 ShearExamples declarations, totaling 73, including 59 production-core declarations.

**Hypotheses:** Accepted C4 1.0.0-Fix2 checkpoint.

**Proof / exact derivation:** Sum 24+23+12+14=73; 24+23+12=59.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §25.

### PR-036-080 — C4 preparation finite check census

**Classification:** Source-reported bounded formal validation.

**Statement:** The preparation gate records 45 guard tests and 521,439 exact finite arithmetic comparisons.

**Hypotheses:** The C4 preparation run described in the reference.

**Proof / exact derivation:** Preserve the enumerated test/check populations.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §29.

### PR-036-081 — Accepted C4 formal and integration audit

**Classification:** Source-reported bounded formal validation.

**Statement:** The Fix2 acceptance reports 6 compiled modules, 1,686 combined theorem reports, 782 API/foundation reports, 2,970 Shear checks, 2,426 query checks, 3,060 owner checks, 319 API checks, and 19 stages with exit status zero.

**Hypotheses:** C4 1.0.0-Fix2 acceptance, dated 2026-10-07 UTC; pinned Lean 4.35.0-rc3.

**Proof / exact derivation:** Preserve the final acceptance checkpoint and separate check populations.

**Scope:** Every instance satisfying the stated hypotheses, within the source-defined domain.

**Source:** [S02](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view), §§29–32.

## Source and result custody

- **Assigned source coverage:** 2 of 2 manifest sources.
- **Numbered records:** 81.
- **Evidence count:**
  - Exact mathematical definition: 9.
  - Universal exact arithmetic: 7.
  - Universal exact conditional theorem: 16.
  - Source-reported bounded formal validation: 5.
  - Exact finite arithmetic: 2.
  - Source-reported accepted Lean theorem: 42.
- **Formal source checkpoint:** Track A v0.1.1/v0.2.1 staged acceptance dated October 10, and C4 1.0.0-Fix2 accepted on October 7 UTC.
- **Next manifest batch:** 037 — `5UP_Bibliographical_Reference_and_Source_Guide_2026-10-05.pdf`.
