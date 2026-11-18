# Batch 046 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 046  
**Source files:** 1 PDF  
**Catalogued source size:** 365,248 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-046-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_ForReview_Lessons_Canonical_Definitions_Reference_2026-10-05.pdf](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view) | `checkpoint_2026-10-05/` | 365,248 | 16 |

## Evidence classes

- **Exact mathematical definition:** canonical arithmetic coordinates, sets, predicates, states, and typed conventions explicitly presented in the PDF.
- **Universal exact arithmetic:** exact algebraic, Euclidean-division, and reconstruction identities under their listed hypotheses.
- **Universal exact conditional theorem:** deductions from the source's exact definitions, with applicable universes, factor cutoffs, and modulus hypotheses stated explicitly.
- **Source-reported formal/finite validation:** reserved for named computational audits or Lean acceptances carrying corresponding scope in the assigned PDF.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 52 |
| Universal exact arithmetic | 10 |
| Universal exact conditional theorem | 44 |
| **Total** | **106** |

## Numbered mathematical records

### Canonical paired notation and typed arithmetic states

#### PR-046-001 — Even-target midpoint frame

**Classification:** Exact mathematical definition.

**Statement:** $E=2M$ names the even target $E$ and midpoint $M=E/2$.

**Hypotheses / audit scope:** $E$ is an even integer and $M=E/2$.

**Derivation / source evidence:** The source locks these symbols for MUR and Goldbach geometry.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4.

#### PR-046-002 — Reflected endpoint coordinates

**Classification:** Exact mathematical definition.

**Statement:** $L_R=M-R$ and $U_R=M+R$ are the reflected endpoints at midpoint radius $R$.

**Hypotheses / audit scope:** $M,R$ are integers; any physical search also states the endpoint bounds.

**Derivation / source evidence:** The source defines its paired physical coordinates using a single radius.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4, 8.

#### PR-046-003 — Midpoint sum identity

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=E$.

**Hypotheses / audit scope:** $E=2M$ and $L_R=M-R$, $U_R=M+R$.

**Derivation / source evidence:** $(M-R)+(M+R)=2M=E$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4.

#### PR-046-004 — Full endpoint separation

**Classification:** Exact mathematical definition.

**Statement:** $G:=U_R-L_R$ is the full pair separation, whereas $R$ is the midpoint radius.

**Hypotheses / audit scope:** $L_R,U_R$ are the source-defined paired endpoints.

**Derivation / source evidence:** The canonical notation lock distinguishes the full gap from its half-radius.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3–4.

#### PR-046-005 — Separation-radius conversion

**Classification:** Universal exact arithmetic.

**Statement:** $G=2R$ and $R=G/2$.

**Hypotheses / audit scope:** $U_R=M+R$, $L_R=M-R$.

**Derivation / source evidence:** $G=(M+R)-(M-R)=2R$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4.

#### PR-046-006 — Oriented endpoint product

**Classification:** Exact mathematical definition.

**Statement:** $C_R:=L_RU_R$ is the oriented product coordinate of a mirrored endpoint pair.

**Hypotheses / audit scope:** $E=2M$, $L_R=M-R$, $U_R=M+R$.

**Derivation / source evidence:** The source defines $C_R$ as a factor/product coordinate distinct from the gap coordinate.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4.

#### PR-046-007 — Reflected product parabola

**Classification:** Universal exact arithmetic.

**Statement:** $C_R=M^2-R^2$.

**Hypotheses / audit scope:** $C_R=(M-R)(M+R)$.

**Derivation / source evidence:** Apply the difference-of-squares identity.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4.

#### PR-046-008 — Partition-specific witness distance

**Classification:** Exact mathematical definition.

**Statement:** $K_{\min}(E,\rho)$ denotes the declared Partition witness distance to the rational fracture/anchor $\rho$.

**Hypotheses / audit scope:** $E$ and the Partition anchor/fracture $\rho$ are specified, with witness distance defined for that domain.

**Derivation / source evidence:** The source reserves this notation separately from MUR radius $R$ and separation $G$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3–4, 13.

#### PR-046-009 — Indexed procession state

**Classification:** Exact mathematical definition.

**Statement:** A procession is a typed map $P_\alpha:I_\alpha\to S_\alpha$ with declared index set and state type.

**Hypotheses / audit scope:** $I_\alpha$ and $S_\alpha$ are specified; dependent-state variants may also be used.

**Derivation / source evidence:** The reference gives the typed-map formulation as the mathematical content of a procession.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 5.

#### PR-046-010 — Typed relational configuration

**Classification:** Exact mathematical definition.

**Statement:** A 5iBER configuration joins typed procession states, indices, witnesses and propositions by explicit relations and projections.

**Hypotheses / audit scope:** The joined states have declared index types and a common base with typed projections.

**Derivation / source evidence:** The source distinguishes $E$, $(E,s)$, $(E,R)$, $(E,p_{m stage})$ and $(E,ho)$ as different keys.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 5.

#### PR-046-011 — Numeric signature at a declared base

**Classification:** Exact mathematical definition.

**Statement:** A 5UP Numeric Signature is a selected family of compatible procession states evaluated over a declared common base.

**Hypotheses / audit scope:** The set of processions, base indices, and projections are specified.

**Derivation / source evidence:** The reference defines the signature as configuration-dependent.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 5.

#### PR-046-012 — Distinct owner and exponent-depth indices

**Classification:** Exact mathematical definition.

**Statement:** Incidence depth counts applicable **distinct** prime obstruction stages; exponent depth records prime-power valuations $v_p(n)$.

**Hypotheses / audit scope:** The prime-stage horizon and divisibility/valuation policies are declared.

**Derivation / source evidence:** The source names the two different counts as separate typed observables.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 9.

### Factor processions, prime detection, and owner layers

#### PR-046-013 — Unit Procession state

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{Unit}(n)=(n,\operatorname{LPF}(n),n/\operatorname{LPF}(n))$.

**Hypotheses / audit scope:** $n\ge2$ is an integer.

**Derivation / source evidence:** The canonical Unit $Y$ coordinate is the least prime factor and $Z$ the complementary cofactor.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4, 6.

#### PR-046-014 — Unit factor reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $Y_{\rm unit}(n)Z_{\rm unit}(n)=n$.

**Hypotheses / audit scope:** $n\ge2$, $Y_{\rm unit}=\operatorname{LPF}(n)$ and $Z_{\rm unit}=n/Y_{\rm unit}$.

**Derivation / source evidence:** The least prime factor divides $n$, so the cofactor is integral and multiplication reconstructs $n$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4, 6.

#### PR-046-015 — Unit prime-coordinate criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $n$ is prime $\Longleftrightarrow Z_{\rm unit}(n)=1$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** A prime has least prime factor $n$; conversely $n/\operatorname{LPF}(n)=1$ forces $\operatorname{LPF}(n)=n$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4, 6.

#### PR-046-016 — Inverse Procession state

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{Inverse}(n)=(n,n/\operatorname{LPF}(n),\operatorname{LPF}(n))$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The Inverse state swaps the two non-base coordinates of Unit.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-017 — Least nontrivial integer divisor is prime

**Classification:** Universal exact conditional theorem.

**Statement:** If $d=\min\{j\in\mathbb N:2\le j\mid n\}$, then $d$ is prime and $d=\operatorname{LPF}(n)$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** A composite $d$ has a proper factor $j$ with $2\le j<d$ that also divides $n$, contradicting minimality.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6, 11.

#### PR-046-018 — Procession of Squares selector

**Classification:** Exact mathematical definition.

**Statement:** $Y_{\square}(n)=\max\{d\in\mathbb N:d\mid n,\ 1\le d\le\lfloor\sqrt n\rfloor\}$ and $Z_{\square}(n)=n/Y_{\square}(n)$.

**Hypotheses / audit scope:** $n\ge1$.

**Derivation / source evidence:** The selected lower divisor is the greatest divisor at or below the square-root frontier.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4, 6, 13.

#### PR-046-019 — Balanced-factor reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $Y_{\square}(n)Z_{\square}(n)=n$ with $Y_{\square}(n)\le\sqrt n\le Z_{\square}(n)$.

**Hypotheses / audit scope:** $n\ge1$.

**Derivation / source evidence:** The selected $Y$ divides $n$ and is at most $\sqrt n$; therefore $Z=n/Y\ge\sqrt n$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-020 — Squares diagonal criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $Y_{\square}(n)=Z_{\square}(n)$ if and only if $n$ is a perfect square.

**Hypotheses / audit scope:** $n\ge1$.

**Derivation / source evidence:** Equality gives $n=Y_{\square}(n)^2$; for $n=a^2$, the maximal divisor below the square root is $a$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-021 — Squares coordinates for primes

**Classification:** Universal exact conditional theorem.

**Statement:** $n$ prime $\Longrightarrow (Y_{\square}(n),Z_{\square}(n))=(1,n)$.

**Hypotheses / audit scope:** $n\ge2$ is prime.

**Derivation / source evidence:** The only positive divisors are $1,n$, and $n>\sqrt n$, so the lower selector is $1$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-022 — Square-root detection support

**Classification:** Exact mathematical definition.

**Statement:** $Z_n=\{d\in\mathbb N:2\le d\le\lfloor\sqrt n\rfloor,\ d\mid n\}$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The source defines prime-free detection through all integer zero remainders in the square-root domain.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6.

#### PR-046-023 — Square-root primality certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_n=\varnothing\Longleftrightarrow n$ is prime.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** Every composite $n=ab$ has a nontrivial factor $2\le\min(a,b)\le\sqrt n$, and a prime has none.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6.

#### PR-046-024 — Prime-free first-zero equality

**Classification:** Universal exact conditional theorem.

**Statement:** If $Z_n\ne\varnothing$, then $\min Z_n=\operatorname{LPF}(n)$.

**Hypotheses / audit scope:** $n\ge2$ and $Z_n$ as above is nonempty.

**Derivation / source evidence:** The least nontrivial divisor occurs within the square-root support of a composite and is prime by minimality.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6.

#### PR-046-025 — Prime-free last-zero equality

**Classification:** Universal exact conditional theorem.

**Statement:** If $Z_n\ne\varnothing$, then $\max Z_n=Y_{\square}(n)$.

**Hypotheses / audit scope:** $n\ge2$ is composite.

**Derivation / source evidence:** Both choose the greatest divisor at most $\sqrt n$; the $d=1$ case is excluded only from the zero support.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-026 — Singular terminal zero condition

**Classification:** Exact mathematical definition.

**Statement:** For $n\ge2$, $\operatorname{STZ}(n)$ means $\{d:2\le d\le n,\ d\mid n\}=\{n\}$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The source identifies the complete terminal self-zero without an earlier proper-divisor zero.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-027 — STZ prime equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{STZ}(n)\Longleftrightarrow n$ is prime.

**Hypotheses / audit scope:** $n\ge2$ and complete divisor-zero domain $2\le d\le n$.

**Derivation / source evidence:** An earlier zero is a proper nonunit divisor; its absence is precisely primality.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-028 — Bounded all-integer first-owner layer

**Classification:** Exact mathematical definition.

**Statement:** $E_d(B)=\{n\in\{2,\dots,B\}:d\mid n\text{ and }\forall j\ (2\le j<d\Rightarrow j\nmid n)\}$.

**Hypotheses / audit scope:** $B\ge2$ and $2\le d\le B$.

**Derivation / source evidence:** This makes the first nonunit divisor stage a canonical owner without importing a prime list.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6.

#### PR-046-029 — First-owner stage labels are primes

**Classification:** Universal exact conditional theorem.

**Statement:** $E_d(B)\ne\varnothing\Longleftrightarrow d$ is prime.

**Hypotheses / audit scope:** $B\ge2$ and $2\le d\le B$.

**Derivation / source evidence:** A prime $d$ owns itself; a composite $d$ has a smaller nonunit divisor that divides every multiple of $d$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6.

#### PR-046-030 — Disjoint first-owner fibers

**Classification:** Universal exact conditional theorem.

**Statement:** $E_d(B)\cap E_e(B)=\varnothing$ for distinct $d,e$; every $n\in\{2,\dots,B\}$ belongs to exactly one owner layer.

**Hypotheses / audit scope:** $B\ge2$ and $d,e\in\{2,\dots,B\}$.

**Derivation / source evidence:** Each $n\ge2$ has one uniquely minimal nonunit divisor.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-031 — GPF of a semiprime

**Classification:** Exact mathematical definition.

**Statement:** For a semiprime $n=pq$ with primes $p\le q$, $\operatorname{LPF}(n)=p$ and $\operatorname{GPF}(n)=q$.

**Hypotheses / audit scope:** $p,q$ are primes and $p\le q$.

**Derivation / source evidence:** The source fixes the LPF column and GPF rail as different factor coordinates.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 4, 6, 11.

#### PR-046-032 — Fixed-largest-prime semiprime rail

**Classification:** Exact mathematical definition.

**Statement:** For ascending primes $p_1<p_2<\cdots$, the strict mixed rail at $p_n$ is $\{p_i p_n:1\le i<n\}$.

**Hypotheses / audit scope:** $n\ge1$ and $p_n$ is the $n$th prime.

**Derivation / source evidence:** The source identifies the fixed-GPF rail and separately labels $p_n^2$ as its optional square endpoint.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-033 — Fixed-GPF strict rail cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{p_i p_n:1\le i<n\}=n-1$.

**Hypotheses / audit scope:** $n\ge1$ and $p_i$ are strictly increasing primes.

**Derivation / source evidence:** Multiplication by the fixed positive factor $p_n$ is injective on the $n-1$ distinct lower primes.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-034 — Least-owner square activation

**Classification:** Universal exact conditional theorem.

**Statement:** If $n$ is composite with $\operatorname{LPF}(n)=p$, then $p^2\le n$.

**Hypotheses / audit scope:** $p$ is prime and $n$ is composite.

**Derivation / source evidence:** The complementary cofactor $n/p$ has no factor below $p$, so $n/p\ge p$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 6.

#### PR-046-035 — Cube cutoff limits post-sieve factor multiplicity

**Classification:** Universal exact conditional theorem.

**Statement:** If all prime factors of a composite $n$ exceed $y$ and $n<(y+1)^3$, then $n$ has exactly two prime factors counted with multiplicity.

**Hypotheses / audit scope:** $y\ge1$, $n>1$ is composite, and all prime divisors of $n$ are at least $y+1$.

**Derivation / source evidence:** Three such factors yield a product at least $(y+1)^3$; composite status supplies at least two factors.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6.

#### PR-046-036 — Cube-shell endpoint classes

**Classification:** Exact mathematical definition.

**Statement:** $PP$, $PS$ and $SS$ denote paired prime/semiprime endpoint types after the declared sieve and cube cutoff.

**Hypotheses / audit scope:** Each endpoint is above $1$, all primes at or below the cutoff have been removed as proper factors, and each surviving endpoint is below the cube threshold.

**Derivation / source evidence:** The source describes post-cutoff factor shells and their use in paired arithmetic.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6, 12.

### Modular signatures, exact phase, and finite masks

#### PR-046-037 — Complete quotient/remainder coordinate

**Classification:** Exact mathematical definition.

**Statement:** $QR_m(x)=\bigl(\lfloor x/m\rfloor,\ x\bmod m\bigr)=(Q_m(x),r_m(x))$.

**Hypotheses / audit scope:** $x\in\mathbb Z$, $m\ge1$, with Euclidean remainder $0\le r_m(x)<m$.

**Derivation / source evidence:** The source defines the typed modular state with the modulus index retained.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 7.

#### PR-046-038 — Euclidean QR reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $x=mQ_m(x)+r_m(x)$ and $0\le r_m(x)<m$.

**Hypotheses / audit scope:** $x\in\mathbb Z$, $m\ge1$.

**Derivation / source evidence:** This is the defining Euclidean division relation underlying the complete QR state.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 7.

#### PR-046-039 — QR coordinate reconstructs all other modular coordinates

**Classification:** Universal exact conditional theorem.

**Statement:** Knowledge of $(m,Q_m(x),r_m(x))$ determines $x$, and hence $QR_d(x)$ for each $d\ge1$.

**Hypotheses / audit scope:** $m,d\ge1$ and the exact quotient and remainder are known.

**Derivation / source evidence:** Reconstruct $x=mQ+r$, then divide the recovered integer by any target modulus $d$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 7.

#### PR-046-040 — Full Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{FMS}_D(x)=\{(d,Q_d(x),r_d(x)):d\in D\}$ for the declared full integer-modulus family $D$.

**Hypotheses / audit scope:** $D$ is a declared finite collection of positive moduli, potentially including composite moduli.

**Derivation / source evidence:** The source names FMS by its retained modulus family, not by its anchor type.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 7, 13.

#### PR-046-041 — Prime Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{PMS}_P(x)=\{(p,Q_p(x),r_p(x)):p\in P\}$ for a declared prime-indexed family $P$.

**Hypotheses / audit scope:** $P$ consists of positive prime moduli.

**Derivation / source evidence:** PMS is the prime-indexed restriction of the QR signature.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 7, 13.

#### PR-046-042 — Prime-power residue signature

**Classification:** Exact mathematical definition.

**Statement:** A prime-power signature records compatible residue states $x\bmod p^k$ for declared prime-power moduli.

**Hypotheses / audit scope:** The represented integer and selected prime-power levels are specified.

**Derivation / source evidence:** The source defines the prime-power signature as a residue basis and keeps quotient information separately.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7, 13.

#### PR-046-043 — CRT recovery from coprime prime-power coordinates

**Classification:** Universal exact conditional theorem.

**Statement:** A compatible family of residues modulo pairwise-coprime prime powers uniquely determines $x$ modulo their product, including residues modulo every divisor of that product.

**Hypotheses / audit scope:** The selected prime powers use distinct underlying primes and all residue coordinates arise from one integer or a compatible CRT tuple.

**Derivation / source evidence:** The Chinese remainder theorem gives the unique product-modulus residue; reducing this residue gives each supported divisor modulus.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7.

#### PR-046-044 — Even Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $QR_2(x)$ is the even-modular/parity fiber.

**Hypotheses / audit scope:** $x\in\mathbb Z$.

**Derivation / source evidence:** The source designates the modulus-two coordinate for parity structure.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7.

#### PR-046-045 — Zero-residual support

**Classification:** Exact mathematical definition.

**Statement:** $Z_D(x)=\{d\in D:x\bmod d=0\}$.

**Hypotheses / audit scope:** $D$ is the declared family of positive moduli.

**Derivation / source evidence:** The zero set is the supported divisibility-incidence set.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7, 13.

#### PR-046-046 — Zero-residual divisibility equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $d\in Z_D(x)\Longleftrightarrow d\mid x$ for $d\in D$.

**Hypotheses / audit scope:** $d\ge1$ and $D$ is the declared modulus family.

**Derivation / source evidence:** A Euclidean remainder is zero exactly when the modulus divides the integer.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7.

#### PR-046-047 — Literal modulo-one state

**Classification:** Exact mathematical definition.

**Statement:** $QR_1(n)=(n,0)$.

**Hypotheses / audit scope:** $n\in\mathbb Z$ and the positive modulus is $1$.

**Derivation / source evidence:** The source reserves vertical/exponent metadata for independent fields.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 7.

#### PR-046-048 — Modulo-one residual identity

**Classification:** Universal exact arithmetic.

**Statement:** $n\bmod1=0$ and $\lfloor n/1\rfloor=n$.

**Hypotheses / audit scope:** $n\in\mathbb Z$.

**Derivation / source evidence:** Euclidean division by one has quotient $n$ and remainder zero.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 7.

#### PR-046-049 — PrefixMask periodic state

**Classification:** Exact mathematical definition.

**Statement:** A PrefixMask consists of a periodic allowed/forbidden residue mask with period $L$ and exact prefix-rank/count data.

**Hypotheses / audit scope:** $L\ge1$ and the residue predicate is periodic modulo $L$.

**Derivation / source evidence:** The source defines a reusable exact finite-interval counting structure.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7, 9, 13.

#### PR-046-050 — Full-period and remainder mask count

**Classification:** Universal exact conditional theorem.

**Statement:** $C(K)=\lfloor K/L\rfloor C(L)+C(K\bmod L)$ for an $L$-periodic mask counted from the same phase origin.

**Hypotheses / audit scope:** $K\ge0$, $L\ge1$, and $C(K)$ counts allowed integers in $[0,K)$; $C(L)$ counts one full period.

**Derivation / source evidence:** Partition the initial interval into complete $L$-blocks and its final residue prefix.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 7, 9.

#### PR-046-051 — Exact clipped residue-class count

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{x\in\mathbb Z:\ell\le x\le h,\ x\equiv a\pmod m\}=\left\lfloor\frac{h-a}{m}\right\rfloor-\left\lfloor\frac{\ell-1-a}{m}\right\rfloor$.

**Hypotheses / audit scope:** $\ell,h,a\in\mathbb Z$, $\ell\le h$, $m\in\mathbb N_{>0}$.

**Derivation / source evidence:** Integers in the residue class have form $a+km$; count integer $k$ between the two inclusive bounds.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 10.

#### PR-046-052 — Flicker raw strike clock

**Classification:** Exact mathematical definition.

**Statement:** For $q\nmid B$, the phase of a fixed anchored coordinate $jB+r$ is the index $j\bmod q$ determining $q\mid(jB+r)$.

**Hypotheses / audit scope:** $q$ is prime, $B,r,j\in\mathbb Z$, $q\nmid B$.

**Derivation / source evidence:** The source defines the external-prime strike clock as a phase on the segment/multiplier index.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7.

#### PR-046-053 — Unique external-prime strike phase

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jB+r)\Longleftrightarrow j\equiv-rB^{-1}\pmod q$, giving one strike phase per $q$ multiplier classes.

**Hypotheses / audit scope:** $q$ is prime and $q\nmid B$.

**Derivation / source evidence:** Invert $B$ in the field $\mathbb Z/q\mathbb Z$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7.

#### PR-046-054 — Ray at a declared period

**Classification:** Exact mathematical definition.

**Statement:** $X_k=kP+a$ is a translated arithmetic ray carrying fixed residue $a\pmod P$.

**Hypotheses / audit scope:** $k\in\mathbb Z$, $P\ge1$, $a\in\mathbb Z$.

**Derivation / source evidence:** The source uses phase-preserving translated families as the canonical ray form.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7, 13.

#### PR-046-055 — Phase preserved on an arithmetic ray

**Classification:** Universal exact arithmetic.

**Statement:** $X_k\equiv a\pmod P$ for every integer $k$.

**Hypotheses / audit scope:** $X_k=kP+a$, $P\ge1$.

**Derivation / source evidence:** The difference $X_k-a=kP$ is divisible by $P$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7.

### Anchors, factorial coordinates, and phase transport

#### PR-046-056 — Factorial reset predicate

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{FactorialReset}(A,n)$ means $n!\mid A$.

**Hypotheses / audit scope:** $n\ge1$ and $A\in\mathbb Z$.

**Derivation / source evidence:** The source defines the factorial Lighthouse by a reset condition more general than $A=n!$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-057 — Factorial reset of lower moduli

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid A$ for every integer $1\le d\le n$ whenever $n!\mid A$.

**Hypotheses / audit scope:** $n\ge1$, $A\in\mathbb Z$, and $n!\mid A$.

**Derivation / source evidence:** Each $d\le n$ divides $n!$, so divisibility is transitive.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-058 — Factorial reverse-coset zero relation

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid(A-k)\Longleftrightarrow d\mid k$ under a factorial reset.

**Hypotheses / audit scope:** $n!\mid A$, $1\le d\le n$ and $k\in\mathbb Z$.

**Derivation / source evidence:** Since $d\mid A$, reduction of $A-k$ modulo $d$ equals reduction of $-k$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-059 — Factorial magnitude pillar

**Classification:** Exact mathematical definition.

**Statement:** $K_{\rm mag}(N)$ is the maximal $k\ge1$ with $k!\le N$, with associated magnitude anchor $K_{\rm mag}(N)!$.

**Hypotheses / audit scope:** $N\ge1$ is an integer.

**Derivation / source evidence:** The source explicitly distinguishes numerical magnitude bracketing from factorial divisibility.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 8.

#### PR-046-060 — Factorial divisor pillar

**Classification:** Exact mathematical definition.

**Statement:** $K_{\rm div}(N)$ is the maximal $k\ge1$ such that $k!\mid N$, with associated divisor anchor $K_{\rm div}(N)!$.

**Hypotheses / audit scope:** $N\ge1$ is an integer.

**Derivation / source evidence:** The source defines a divisibility depth distinct from the magnitude pillar.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 8.

#### PR-046-061 — Magnitude and divisor pillar comparison

**Classification:** Universal exact conditional theorem.

**Statement:** $K_{\rm div}(N)\le K_{\rm mag}(N)$.

**Hypotheses / audit scope:** $N\ge1$ and both pillars use $k\ge1$.

**Derivation / source evidence:** If $k!\mid N$ and $N>0$, then $k!\le N$; the maximal divisor index lies within the magnitude bracket.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-062 — Factorial magnitude bracket

**Classification:** Exact mathematical definition.

**Statement:** The strict factorial bracket uses $n!<P<(n+1)!$ and forward/reverse gaps $P-n!$ and $(n+1)!-P$.

**Hypotheses / audit scope:** $n\ge1$ and $P$ is an integer strictly between the two factorial endpoints.

**Derivation / source evidence:** The source treats target-local bracket distances as a different coordinate from divisibility depth.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-063 — Factoradic address

**Classification:** Exact mathematical definition.

**Statement:** $N=\sum_{k=1}^{m}a_k k!$ with digits $0\le a_k\le k$ is a finite factorial-place address.

**Hypotheses / audit scope:** $N\ge0$ and a valid factoradic expansion is chosen, allowing trailing zero digits.

**Derivation / source evidence:** The source records the factorial-wave/factoradic representation as additive positional data.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-064 — Primorial support anchor

**Classification:** Exact mathematical definition.

**Statement:** $W=P\#=\prod_{p\le P,\ p\text{ prime}}p$.

**Hypotheses / audit scope:** $P\ge2$ is an integer cutoff.

**Derivation / source evidence:** The source specifies the primorial as the square-free lower-prime support period.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-065 — Primorial lower-prime reset

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid W$ and $(jW+r)\bmod p=r\bmod p$ for each prime $p\le P$.

**Hypotheses / audit scope:** $W=P\#$, $j,r\in\mathbb Z$, $p\le P$ prime.

**Derivation / source evidence:** Each incorporated prime divides the product $W$, so translation by $jW$ leaves its residue unchanged.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-066 — Support-preserving depth multiplier

**Classification:** Exact mathematical definition.

**Statement:** $B=\Gamma W$ is a support-preserving anchor when every prime divisor of $\Gamma$ already divides $W$.

**Hypotheses / audit scope:** $W$ is a primorial, $\Gamma\ge1$ is an integer.

**Derivation / source evidence:** The source separates the prime support selected by $W$ from additional factor/exponent depth contributed by $\Gamma$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8, 11.

#### PR-046-067 — Prime-support preservation

**Classification:** Universal exact conditional theorem.

**Statement:** $\{p:p\mid B,\ p\text{ prime}\}=\{p:p\mid W,\ p\text{ prime}\}$ for a support-preserving multiplier.

**Hypotheses / audit scope:** $B=\Gamma W$ and each prime divisor of $\Gamma$ divides $W$.

**Derivation / source evidence:** The prime support of a product is the union of the two prime supports, and the multiplier introduces no additional prime.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-068 — Arbitrary known-anchor phase transport

**Classification:** Universal exact arithmetic.

**Statement:** $(kA+t)\bmod q=\bigl(k(A\bmod q)+t\bigr)\bmod q$.

**Hypotheses / audit scope:** $q\ge1$ and $A,k,t\in\mathbb Z$.

**Derivation / source evidence:** Reduce $A$ modulo $q$ and use preservation of congruence by integer multiplication and addition.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-069 — Anchor block-phase period

**Classification:** Universal exact conditional theorem.

**Statement:** The sequence $k\mapsto kA+t\pmod q$ has least positive period $q/\gcd(A,q)$.

**Hypotheses / audit scope:** $q\ge1$, $A,t\in\mathbb Z$.

**Derivation / source evidence:** A phase return needs $q\mid hA$; the smallest positive $h$ satisfying this is $q/\gcd(A,q)$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 7–8.

#### PR-046-070 — Vertical valuation state

**Classification:** Exact mathematical definition.

**Statement:** $v_p(N)$ (or a separately named exponent field) records the maximal $e\ge0$ with $p^e\mid N$.

**Hypotheses / audit scope:** $N\ge1$ and $p$ is prime.

**Derivation / source evidence:** The source keeps vertical/exponent depth distinct from ordinary modular residual and from distinct-prime incidence depth.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 7–9.

### MUR, OMC, proper obstruction, and Shield

#### PR-046-071 — MUR modular obstruction phases

**Classification:** Exact mathematical definition.

**Statement:** For a prime stage $q$, MUR projects endpoint divisibility into the two radius classes $R\equiv M\pmod q$ and $R\equiv-M\pmod q$.

**Hypotheses / audit scope:** $E=2M$, $L_R=M-R$, $U_R=M+R$, $q$ prime.

**Derivation / source evidence:** The source fixes mirrored zero phases as MUR local arithmetic.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 8.

#### PR-046-072 — Lower endpoint residue equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(M-R)\Longleftrightarrow R\equiv M\pmod q$.

**Hypotheses / audit scope:** $q\ge2$, $M,R\in\mathbb Z$.

**Derivation / source evidence:** Rearrange $M-R\equiv0\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-073 — Upper endpoint residue equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(M+R)\Longleftrightarrow R\equiv-M\pmod q$.

**Hypotheses / audit scope:** $q\ge2$, $M,R\in\mathbb Z$.

**Derivation / source evidence:** Rearrange $M+R\equiv0\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-074 — Odd-stage ray coalescence

**Classification:** Universal exact conditional theorem.

**Statement:** $M\equiv-M\pmod q\Longleftrightarrow q\mid M\Longleftrightarrow q\mid E$.

**Hypotheses / audit scope:** $E=2M$ and $q$ is an **odd prime**.

**Derivation / source evidence:** Two ray labels agree when $q\mid2M$; invertibility of $2$ modulo odd $q$ converts this to $q\mid M$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 8.

#### PR-046-075 — Local paired capacity

**Classification:** Universal exact conditional theorem.

**Statement:** The local residue capacity is $q-1$ if $q\mid E$ and $q-2$ if $q\nmid E$.

**Hypotheses / audit scope:** $q$ is an odd prime, $E=2M$, and one counts distinct **raw** radius obstruction classes modulo $q$.

**Derivation / source evidence:** There is one forbidden residue after collision and two otherwise, among $q$ total residue classes.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-076 — Finite CRT paired capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\mathrm{Allowed}_{Q}=\prod_{q\in Q}(q-\nu_q(E))$, with $\nu_q(E)=1$ if $q\mid E$ and $2$ otherwise.

**Hypotheses / audit scope:** $Q$ is a finite set of distinct odd primes; allowed classes are counted over one full product period.

**Derivation / source evidence:** CRT bijects product residues with residues modulo $\prod_{q\in Q}q$ and multiplies independent per-prime allowed-class counts.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9.

#### PR-046-077 — OMC reflected complement

**Classification:** Exact mathematical definition.

**Statement:** $c_E(s):=E-s$ is the OMC complement of the source $s$.

**Hypotheses / audit scope:** $E$ is an even target and $s$ is in the explicitly declared source-prime universe, typically a strict lower prime.

**Derivation / source evidence:** OMC is the indexed source/complement owner construction.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-078 — OMC proper owner set

**Classification:** Exact mathematical definition.

**Statement:** $O_E(s):=\{r\text{ prime}:r^2\le c_E(s)\text{ and }r\mid c_E(s)\}$.

**Hypotheses / audit scope:** $c_E(s)>1$ is an integer and the owner inventory covers primes through $\sqrt{c_E(s)}$.

**Derivation / source evidence:** The source defines the complement’s active certified prime owners with square-root properness.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-079 — OMC prime complement certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $O_E(s)=\varnothing\Longleftrightarrow c_E(s)$ is prime.

**Hypotheses / audit scope:** $c_E(s)\ge2$ and all primes up to $\lfloor\sqrt{c_E(s)}\rfloor$ are considered.

**Derivation / source evidence:** A composite integer has a prime divisor at most its square root; primes have no such divisor.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-080 — OMC modular reflection condition

**Classification:** Universal exact conditional theorem.

**Statement:** $r\mid(E-s)\Longleftrightarrow s\equiv E\pmod r$.

**Hypotheses / audit scope:** $r\ge2$ integer, $E,s\in\mathbb Z$.

**Derivation / source evidence:** Rearrange the divisibility relation modulo $r$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 8.

#### PR-046-081 — Coalesced OMC source restriction

**Classification:** Universal exact conditional theorem.

**Statement:** If $r\mid E$ and $r\mid(E-s)$ with prime source $s$, then $s=r$.

**Hypotheses / audit scope:** $r$ and $s$ are primes, and $E$ is an integer target.

**Derivation / source evidence:** Subtract divisibility relations to obtain $r\mid s$; a prime $s$ has only its own prime divisor.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 8.

#### PR-046-082 — Raw modular incidence

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{rawHit}_q(x)$ records $q\mid x$ before endpoint or proper-composite corrections.

**Hypotheses / audit scope:** $q$ is a declared prime stage and $x$ an endpoint in a declared candidate universe.

**Derivation / source evidence:** The source makes raw divisibility an independent predicate.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 9.

#### PR-046-083 — Proper composite obstruction

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{properHit}_q(x)$ means a genuine composite obstruction at prime stage $q$, with the source’s endpoint equality exception retained.

**Hypotheses / audit scope:** $q$ prime and $x\ge2$ is an endpoint under the declared stage policy.

**Derivation / source evidence:** Properness distinguishes $x=q$ from composite divisibility and is accompanied by the complete square/owner policy for first ownership.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2–3, 8–9.

#### PR-046-084 — Self-zero is an endpoint correction

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid q$ and the endpoint $x=q$ is prime, so its raw $q$-zero is a self-entry.

**Hypotheses / audit scope:** $q$ is prime.

**Derivation / source evidence:** Divisibility holds trivially, while primality of $q$ fixes its classification.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 9, 11.

#### PR-046-085 — Canonical first-owner hit

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{newFirstOwnerHit}_p$ is a candidate first obstructed at its earliest eligible proper prime stage $p$.

**Hypotheses / audit scope:** A stage order, complete prior-stage policy and declared physical candidate universe are fixed.

**Derivation / source evidence:** The source distinguishes first-owner new hits from raw, prior, and full-incidence events.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 3, 9.

#### PR-046-086 — Disjoint first-owner hit sets

**Classification:** Universal exact conditional theorem.

**Statement:** First-owner hit sets at distinct eligible prime stages are pairwise disjoint.

**Hypotheses / audit scope:** A candidate is assigned its unique earliest proper owner under one declared stage order and universe.

**Derivation / source evidence:** No candidate can have two distinct least eligible owners.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9.

#### PR-046-087 — Full distinct-prime incidence

**Classification:** Exact mathematical definition.

**Statement:** Full incidence retains **every distinct applicable prime stage** that hits a candidate, including later stages after its first owner.

**Hypotheses / audit scope:** A finite prime horizon and proper/endpoint policies are fixed.

**Derivation / source evidence:** The source defines overlap depth and exponent depth as different kinds of information.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9–10.

#### PR-046-088 — Anti-Shield saturation state

**Classification:** Exact mathematical definition.

**Statement:** A complete/global Anti-Shield is the hypothetical case in which every candidate in the declared physical universe is blocked by proper obstruction cells.

**Hypotheses / audit scope:** The physical universe, endpoint policies, stages, and completeness horizon are declared.

**Derivation / source evidence:** The source distinguishes global saturation from local phase restrictions and vertical Shields.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

### Stage accounting, finite intervals, and proof-facing exact consequences

#### PR-046-089 — Physical stage survivor and new-loss counts

**Classification:** Exact mathematical definition.

**Statement:** $S_p$ is the number of candidates alive immediately before stage $p$, and $N_p$ is the number of genuinely new properly obstructed candidates removed at $p$.

**Hypotheses / audit scope:** The parity-valid physical universe and stage processing order are declared.

**Derivation / source evidence:** These are the canonical stage accounting objects of the physical telescope.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-090 — Stagewise survivor conservation

**Classification:** Universal exact arithmetic.

**Statement:** $S_p=N_p+S_{p^+}$, where $S_{p^+}$ is the survivor count immediately after stage $p$.

**Hypotheses / audit scope:** Each candidate alive before the stage either first loses at stage $p$ or survives that stage.

**Derivation / source evidence:** The stage partition yields the exact count identity.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-091 — Cumulative proper owner union

**Classification:** Exact mathematical definition.

**Statement:** $U_{\le p}$ is the set of candidates first owned by a stage $q\le p$ under the declared sieve order.

**Hypotheses / audit scope:** The finite physical universe, properness policy, and prime stage cutoff are fixed.

**Derivation / source evidence:** The source defines cumulative owner unions as disjoint first-owner accounting.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-092 — Cumulative owner disjoint-union increment

**Classification:** Universal exact conditional theorem.

**Statement:** $|U_{\le p}|=|U_{<p}|+N_p$.

**Hypotheses / audit scope:** All owner sets and new-loss counts are computed in the same finite candidate universe; stages are processed in increasing order.

**Derivation / source evidence:** The new stage owner set is disjoint from previously credited owner sets, and its cardinality is $N_p$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-093 — Survivor versus obstructed partition

**Classification:** Universal exact conditional theorem.

**Statement:** $|\Omega|=|U_{\le p}|+|S_{p^+}|$.

**Hypotheses / audit scope:** $\Omega$ is the declared candidate universe and every candidate is either already first-owned through $p$ or survives beyond $p$.

**Derivation / source evidence:** A finite set partitions into the cumulative disjoint obstruction union and the remaining survivors.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-094 — Physical telescope identity

**Classification:** Exact mathematical definition.

**Statement:** $|\mathrm{Goldbach}(M)|=A(M)-D(M)$, where $A$ is the source-defined physical ideal mass and $D$ the accumulated signed discrepancy.

**Hypotheses / audit scope:** $A,D$ use the same physical stage conventions and the exact FiberSpace telescope hypotheses.

**Derivation / source evidence:** The source identifies the physical telescope as the canonical exact accounting reduction; its detailed definitions are inherited from the FiberSpace kernel.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9.

#### PR-046-095 — Positive-survivor telescope criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $|\mathrm{Goldbach}(M)|>0\Longleftrightarrow D(M)<A(M)$.

**Hypotheses / audit scope:** The exact source-defined telescope identity $|\mathrm{Goldbach}(M)|=A(M)-D(M)$ holds.

**Derivation / source evidence:** Subtract the two exact real/integer quantities in the telescope; positivity is equivalent to a strict difference.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9.

#### PR-046-096 — Finite overlap multiplicity

**Classification:** Exact mathematical definition.

**Statement:** $m(x)$ is the number of distinct applicable active prime-owner incidences of candidate $x$ in the specified prime inventory.

**Hypotheses / audit scope:** A finite candidate universe and finite prime-stage horizon have been declared.

**Derivation / source evidence:** The source ties incidence depth and Bonferroni moments to distinct-prime hits.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-097 — Finite bounded-depth inclusion-exclusion

**Classification:** Universal exact conditional theorem.

**Statement:** If every element has incidence multiplicity at most $h$, then the union cardinality equals its inclusion-exclusion sum through order $h$.

**Hypotheses / audit scope:** A finite family of obstruction sets over one finite universe; maximal membership multiplicity $\le h$.

**Derivation / source evidence:** All higher intersections are empty, so the ordinary finite inclusion-exclusion formula terminates at order $h$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6, 9.

#### PR-046-098 — Paired cube-shell inclusion-exclusion depth

**Classification:** Universal exact conditional theorem.

**Statement:** When two post-cutoff composite endpoints each have at most two remaining prime factors counted with multiplicity, their combined distinct-prime incidence multiplicity is at most four.

**Hypotheses / audit scope:** Each endpoint satisfies the same declared cube-cutoff/no-small-factor hypotheses; paired incidence is the union of endpoint prime stages.

**Derivation / source evidence:** At most two prime factors per endpoint give at most four distinct stages across the two endpoints.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 6, 9.

#### PR-046-099 — Countercase proper zero-fiber cover

**Classification:** Exact mathematical definition.

**Statement:** A countercase saturation certificate is $\Omega=\bigcup_{q\in Q} B_q$ for the declared proper obstruction fibers $B_q$.

**Hypotheses / audit scope:** The complete eligible prime horizon, same physical/source universe, and endpoint/properness policies are specified.

**Derivation / source evidence:** The reference expresses all-blocked saturation as a finite set-cover identity.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-100 — Set-cover survivor equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $\Omega\setminus\bigcup_{q\in Q}B_q\ne\varnothing\Longleftrightarrow\bigcup_{q\in Q}B_q\subsetneq\Omega$.

**Hypotheses / audit scope:** All $B_q\subseteq\Omega$ and $\Omega$ is the declared finite candidate universe.

**Derivation / source evidence:** An uncovered point exists precisely when the union is a proper subset.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 9.

#### PR-046-101 — Physical versus strict source candidate domains

**Classification:** Exact mathematical definition.

**Statement:** The physical MUR universe consists of declared parity-valid paired rows; the strict OMC source universe restricts lower endpoints to prescribed primes $s<M$, with diagonal handling separately declared.

**Hypotheses / audit scope:** $E=2M$ and both universes use explicit stage/endpoint conventions.

**Derivation / source evidence:** The source requires a typed restriction/reconciliation map when transporting counts between the two domains.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9–11.

#### PR-046-102 — Prefix remainder for clipped capacity

**Classification:** Exact mathematical definition.

**Statement:** For a periodic mask, the prefix remainder is the count contributed by the partial period after complete-period blocks are extracted.

**Hypotheses / audit scope:** The mask period, phase origin and physical clipped interval are specified.

**Derivation / source evidence:** The source makes period-plus-remainder arithmetic the exact short-window counting object.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 2, 9–10.

#### PR-046-103 — Affine paired-owner rail

**Classification:** Exact mathematical definition.

**Statement:** For distinct prime owners $q\ne s$, a composite/composite endpoint state may be parameterized by $qa+sb=E$ with $a=a_0+st$, $b=b_0-qt$.

**Hypotheses / audit scope:** $q,s$ are distinct primes, $(a_0,b_0)$ is an integer solution of $qa+sb=E$, and $t\in\mathbb Z$.

**Derivation / source evidence:** The source canonically names the owner-pair Diophantine rail and its finite physical clipping.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 12.

#### PR-046-104 — Affine rail preserves target sum

**Classification:** Universal exact conditional theorem.

**Statement:** $q(a_0+st)+s(b_0-qt)=E$ for every integer $t$.

**Hypotheses / audit scope:** $qa_0+sb_0=E$ and $q,s,t\in\mathbb Z$.

**Derivation / source evidence:** The $qst$ and $-sqt$ terms cancel.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 12.

#### PR-046-105 — All distinct-prime rail solutions are affine

**Classification:** Universal exact conditional theorem.

**Statement:** If $q\ne s$ are primes, every integer solution of $qa+sb=E$ is $a=a_0+st$, $b=b_0-qt$ for a unique integer $t$.

**Hypotheses / audit scope:** $q,s$ are distinct primes and $(a_0,b_0)$ is any fixed integer solution.

**Derivation / source evidence:** Subtract two equations to obtain $q(a-a_0)=-s(b-b_0)$; coprimality forces $s\mid(a-a_0)$ and $q\mid(b-b_0)$.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 12.

#### PR-046-106 — Affine physical endpoint clipping is an integer interval

**Classification:** Universal exact conditional theorem.

**Statement:** Linear lower/upper bounds on $qa$ and $sb$ translate to a finite interval of integers $t$ along a distinct-owner affine rail.

**Hypotheses / audit scope:** $q,s>0$, the physical endpoint interval bounds are finite and the rail equations in the preceding record hold.

**Derivation / source evidence:** Both endpoints are affine monotone functions of $t$, so each bound becomes an inequality in one integer parameter.

**Source:** [S01](https://drive.google.com/file/d/1tI6nIJA0VxhcrFNiSBMscXZQGk9SlMHy/view), p. 12.

## Source provenance and evidence limits

- **Canonical reference:** the assigned document is a 16-page normalization of 223 ForReview-classified artifacts and subsequent terminology updates. Its role is to lock definitions across 5UP, 5iBER, MUR/OMC, FiberSpace and HPC. [S01], pp. 1–5, 14–16.
- **Universe discipline:** paired physical radii and strict prime-source OMC rows are registered as separately indexed universes; every transport theorem must state a restriction/reconciliation relation. [S01], pp. 2–3, 9–11.
- **Owner and incidence semantics:** raw modular zero, proper obstruction, first new owner, prior incidence, cumulative ownership, and prime-power valuation each use the separate predicates and horizons recorded above. [S01], pp. 2–3, 8–11.
- **Formal and finite evidence:** the source is a terminology-and-mathematics reference. Its mention of Lean and HPC gives architectural context; this batch records elementary exact statements with explicit deductions and does not substitute the reference's overview for module-specific build receipts or named finite numerical audits. [S01], pp. 1–2, 10, 15–16.
- **Research targets:** the stated next proof-facing task is a deterministic physical interval obstruction/discrepancy bound using periodic exclusions, first ownership and PrefixMask remainder; the source presents this as a theorem-development target. [S01], p. 14.

**Next assigned batch:** Batch 047 — `5UP_Flicker_TrackA_TrackB_TrackC_Shield_AntiShield_Reference_2026-10-05.pdf`.
