# Batch 045 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 045  
**Source files:** 1 PDF  
**Catalogued source size:** 270,076 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-045-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_Framework_Processions_Progressions_Uses_Discoveries_2026-10-05.pdf](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view) | `checkpoint_2026-10-05/` | 270,076 | 13 |

## Evidence classes

- **Exact mathematical definition:** arithmetic states, processions, signatures, and counting objects explicitly described by the source.
- **Universal exact arithmetic:** symbolic identities under their listed integer/modulus assumptions.
- **Universal exact conditional theorem:** exact elementary results with stated domains and a deductive derivation.
- **Source-reported finite validation:** results retained with the source’s reported finite target or audit population.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 24 |
| Universal exact arithmetic | 12 |
| Universal exact conditional theorem | 44 |
| Source-reported finite validation | 3 |
| **Total** | **83** |

## Numbered mathematical records

### Unit Procession, all-integer detection, and first ownership

#### PR-045-001 — Unit Procession coordinates

**Classification:** Exact mathematical definition.

**Statement:** The Unit state is $U(n)=(n,Y_U(n),Z_U(n))$, where $Y_U(n)=\operatorname{lpf}(n)$ and $Z_U(n)=n/\operatorname{lpf}(n)$.

**Hypotheses / audit scope:** $n\in\mathbb N$, $n\ge2$.

**Derivation / source evidence:** The source gives the least-prime-factor/cofactor coordinate as the fundamental factor block.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-002 — Unit factor product

**Classification:** Universal exact arithmetic.

**Statement:** $Y_U(n)Z_U(n)=n$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** Substitute $Z_U(n)=n/Y_U(n)$ and use $Y_U(n)\mid n$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-003 — Prime points occupy the Unit cofactor-one plane

**Classification:** Universal exact conditional theorem.

**Statement:** $n\text{ is prime}\iff Z_U(n)=1$, equivalently $U(n)=(n,n,1)$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** For prime $n$, $\operatorname{lpf}(n)=n$; equality $n/\operatorname{lpf}(n)=1$ forces that same condition.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-004 — Composite Unit cofactor criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $n\text{ is composite}\iff Z_U(n)>1$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** $Z_U(n)$ is a positive integer, and the preceding prime/cofactor equivalence partitions integers $n\ge2$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-005 — Detection zero support

**Classification:** Exact mathematical definition.

**Statement:** $Z_n=\{d\in\mathbb N:2\le d\le\lfloor\sqrt n\rfloor,\ n\bmod d=0\}$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The prime-free Unit construction examines all integer moduli through the square-root frontier.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-006 — Prime-free first-zero reconstruction

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_n\ne\varnothing\implies \min Z_n=\operatorname{lpf}(n)$.

**Hypotheses / audit scope:** $n\ge2$ and $Z_n\ne\varnothing$.

**Derivation / source evidence:** A least nonunit divisor is prime: any proper factor of that divisor would be a smaller nonunit divisor of $n$. Its square lies at most $n$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-007 — Prime-free primality decision

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_n=\varnothing\iff n\text{ is prime}$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** Every composite $n$ has a divisor between $2$ and $\lfloor\sqrt nfloor$; a prime has none.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-008 — All-integer first-owner layers

**Classification:** Exact mathematical definition.

**Statement:** $E_d(B)=\{m\in\mathbb N:2\le m\le B,\ d\mid m,\ \forall j\,(2\le j<d\implies j\nmid m)\}$.

**Hypotheses / audit scope:** $B\ge2$ and $2\le d\le B$.

**Derivation / source evidence:** This is the source’s bounded first-owner horizontal progression: the label is the least nonunit divisor.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-009 — First-owner stage labels are exactly primes

**Classification:** Universal exact conditional theorem.

**Statement:** $E_d(B)\ne\varnothing\iff d\text{ is prime}$.

**Hypotheses / audit scope:** $B\ge2$, $2\le d\le B$.

**Derivation / source evidence:** If $d$ is prime it owns $d$; if composite it has a smaller nonunit divisor dividing every multiple of $d$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-010 — First-owner partition of the bounded universe

**Classification:** Universal exact conditional theorem.

**Statement:** $\{2,\ldots,B\}=\bigsqcup_{2\le d\le B}E_d(B)$.

**Hypotheses / audit scope:** Integer $B\ge2$.

**Derivation / source evidence:** Each integer $m\ge2$ has one unique least nonunit divisor; its membership determines exactly one stage.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

### Squares, Inverse, and square-frontier factor geometry

#### PR-045-011 — Procession of Squares selector

**Classification:** Exact mathematical definition.

**Statement:** $Y_{\rm sq}(n)=\max\{d\mid n:1\le d\le\lfloor\sqrt n\rfloor\}$, $Z_{\rm sq}(n)=n/Y_{\rm sq}(n)$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The maximized lower factor is the greatest divisor not exceeding the square-root boundary.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-012 — Squares factor-pair product

**Classification:** Universal exact arithmetic.

**Statement:** $Y_{\rm sq}(n)Z_{\rm sq}(n)=n$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The upper factor is defined as the exact cofactor of the selected lower divisor.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-013 — Squares boundary inequalities

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le Y_{\rm sq}(n)\le\sqrt n\le Z_{\rm sq}(n)$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The selector is at most $\sqrt n$; division of $n$ by a positive factor at most $\sqrt n$ gives a cofactor at least $\sqrt n$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-014 — Squares diagonal criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $Y_{\rm sq}(n)=Z_{\rm sq}(n)\iff n\text{ is a perfect square}$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** Equality implies $n=Y_{\rm sq}(n)^2$; when $n=a^2$, the maximal lower divisor is $a$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-015 — Last-zero Squares reconstruction

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_n\ne\varnothing\implies Y_{\rm sq}(n)=\max Z_n$; also $Z_n=\varnothing\implies Y_{\rm sq}(n)=1$.

**Hypotheses / audit scope:** $n\ge2$, with $Z_n$ as in PR-045-005.

**Derivation / source evidence:** Nonunit divisors below the square-root bound are exactly the zero-support members; the unit divisor remains available in the empty case.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-016 — Square-root composite detection

**Classification:** Universal exact conditional theorem.

**Statement:** $n\text{ composite}\iff Y_{\rm sq}(n)\ge2$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** A composite admits a nonunit factor at most its square root; a prime admits only the unit divisor below that boundary.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-017 — Square activation of a least-prime owner

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{lpf}(n)=p,\ n\text{ composite}\implies p^2\le n$.

**Hypotheses / audit scope:** $n\ge4$ composite; $p$ prime.

**Derivation / source evidence:** The cofactor of a composite with least prime factor $p$ is at least $p$, establishing the square frontier.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-018 — Inverse Procession coordinates

**Classification:** Exact mathematical definition.

**Statement:** $I(n)=(n,Y_I(n),Z_I(n))=(n,n/\operatorname{lpf}(n),\operatorname{lpf}(n))$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The source defines the Inverse by exchanging the Unit cofactor and owner axes.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-019 — Unit–Inverse coordinate swap

**Classification:** Universal exact arithmetic.

**Statement:** $Y_I(n)=Z_U(n)$, $Z_I(n)=Y_U(n)$ and $Y_I(n)Z_I(n)=n$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** Direct substitution into the Unit and Inverse definitions.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

#### PR-045-020 — Inverse owner planes are disjoint

**Classification:** Universal exact conditional theorem.

**Statement:** $\{n\ge2:Z_I(n)=p\}\cap\{n\ge2:Z_I(n)=q\}=\varnothing$ for distinct primes $p,q$.

**Hypotheses / audit scope:** $p,q$ distinct prime labels.

**Derivation / source evidence:** Every integer has one least prime factor, so its Inverse owner plane is uniquely determined.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 4.

### Modular signatures, anchors, and periodic counting

#### PR-045-021 — Modular quotient–remainder state

**Classification:** Exact mathematical definition.

**Statement:** $C(n,d)=(Q_d(n),r_d(n))=(\lfloor n/d\rfloor,n\bmod d)$.

**Hypotheses / audit scope:** Integer $n\ge0$, modulus $d\ge1$.

**Derivation / source evidence:** The source retains quotient/block position and residual/phase together.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-022 — Euclidean quotient–remainder identity

**Classification:** Universal exact arithmetic.

**Statement:** $n=dQ_d(n)+r_d(n)$ with $0\le r_d(n)<d$.

**Hypotheses / audit scope:** Integer $n\ge0$, modulus $d\ge1$.

**Derivation / source evidence:** Euclidean division defines $Q_d$ and $r_d$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-023 — Single complete modular coordinate reconstructs the integer

**Classification:** Universal exact conditional theorem.

**Statement:** For fixed $d\ge1$, knowledge of $(d,Q_d(n),r_d(n))$ determines $n$ uniquely.

**Hypotheses / audit scope:** $n\ge0$ and $0\le r_d(n)<d$.

**Derivation / source evidence:** Decode by $n=dQ_d(n)+r_d(n)$; all other quotient/remainder coordinates then follow from $n$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-024 — Full Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{FMS}_{\mathcal D}(n)=((d,Q_d(n),r_d(n)))_{d\in\mathcal D}$ for a declared integer modulus family $\mathcal D$.

**Hypotheses / audit scope:** $n\ge0$ and $\mathcal D\subseteq\mathbb N_{>0}$.

**Derivation / source evidence:** The source includes composite moduli in the full signature family.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-025 — Prime Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{PMS}_{\mathcal P}(n)=((p,Q_p(n),r_p(n)))_{p\in\mathcal P}$ for a declared prime modulus family $\mathcal P$.

**Hypotheses / audit scope:** $n\ge0$ and every $p\in\mathcal P$ is prime.

**Derivation / source evidence:** The source defines the prime signature as the prime-indexed restriction.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-026 — Prime signature is a coordinate projection

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathrm{PMS}_{\mathcal P}(n)=\mathrm{FMS}_{\mathcal D}(n)\upharpoonright_{\mathcal P}$ whenever $\mathcal P\subseteq\mathcal D$.

**Hypotheses / audit scope:** Declared families $\mathcal P\subseteq\mathcal D$, with $\mathcal P$ prime-indexed.

**Derivation / source evidence:** Both signatures use the same quotient/remainder coordinate at each common modulus.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-027 — Even Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{EMS}(n)=(Q_2(n),r_2(n))$.

**Hypotheses / audit scope:** Integer $n\ge0$.

**Derivation / source evidence:** The source names the modulus-two quotient/residual state as the parity fiber.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-028 — Arbitrary-anchor phase transport

**Classification:** Universal exact arithmetic.

**Statement:** $(kA+t)\bmod d=(k(A\bmod d)+t)\bmod d$.

**Hypotheses / audit scope:** Integers $A,k,t$ and positive modulus $d$.

**Derivation / source evidence:** Modulo distributes over addition and multiplication; any known anchor phase can be transported.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-029 — Zero-phase anchor law

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid A\implies (kA+t)\bmod d=t\bmod d$.

**Hypotheses / audit scope:** $d\ge1$, integers $A,k,t$.

**Derivation / source evidence:** Set $A\bmod d=0$ in the anchor transport identity.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-030 — Factorial Lighthouse reset

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le d\le N\implies d\mid N!$ and $(kN!+t)\bmod d=t\bmod d$.

**Hypotheses / audit scope:** $N\ge1$, $d\in\{1,\ldots,N\}$, integer $k,t$.

**Derivation / source evidence:** Every supported modulus is a factor of $N!$, giving repeated lower residual masks.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-031 — Primorial support reset

**Classification:** Universal exact conditional theorem.

**Statement:** $W=\prod_{p\le P,\ p\mathrm{\ prime}}p,\ q\le P\text{ prime}\implies (kW+t)\bmod q=t\bmod q$.

**Hypotheses / audit scope:** $P\ge2$ and integer $k,t$.

**Derivation / source evidence:** Each incorporated prime divides its prime-product anchor.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-032 — WaveSet indexed block

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{WaveSet}_A(j)=[jA,(j+1)A)\cap\mathbb Z$.

**Hypotheses / audit scope:** Positive integer anchor $A$ and integer segment index $j$.

**Derivation / source evidence:** The source specifies contiguous repeated blocks of anchor length.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-033 — Support-preserving WaveSet mask

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid A\implies (jA+t)\bmod d=t\bmod d$ for every segment $j$.

**Hypotheses / audit scope:** $d,A\ge1$, $d\mid A$, $0\le t<A$.

**Derivation / source evidence:** A complete anchor translation is a zero shift modulo any supported divisor.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-034 — Known-anchor phase-return period

**Classification:** Universal exact conditional theorem.

**Statement:** For fixed $A,d$, the sequence $j\mapsto jA+t\pmod d$ has least positive period $d/\gcd(A,d)$.

**Hypotheses / audit scope:** $d\ge1$ and integers $A,t$.

**Derivation / source evidence:** The phase returns when $d\mid TA$; the least positive such $T$ is $d/\gcd(A,d)$. The source distinguishes the CRT orbit period from arbitrary anchor size.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-035 — External-prime Flicker congruence clock

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jA+t)\iff j\equiv -tA^{-1}\pmod q$.

**Hypotheses / audit scope:** $q$ prime, $\gcd(A,q)=1$, integer $t$.

**Derivation / source evidence:** Multiplication by the modular inverse of $A$ gives exactly one clock phase modulo $q$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-036 — External-prime raw phase return

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jA+t)\iff q\mid((j+q)A+t)$, with one struck multiplier class per $q$-period.

**Hypotheses / audit scope:** $q$ prime, $\gcd(A,q)=1$.

**Derivation / source evidence:** The congruence in the preceding record has a unique solution class modulo $q$, reproduced every $q$ segments.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-037 — Finite CRT capacity product

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{x\bmod L:x\bmod d\in A_d\ (d\in\mathcal D)\}=\prod_{d\in\mathcal D}|A_d|$, where $L=\prod_{d\in\mathcal D}d$.

**Hypotheses / audit scope:** $\mathcal D$ finite pairwise-coprime positive moduli and $A_d\subseteq\mathbb Z/d\mathbb Z$.

**Derivation / source evidence:** The Chinese remainder theorem bijects one full $L$-period with the product of local residue spaces.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-038 — PrefixMask complete-period and remainder count

**Classification:** Universal exact arithmetic.

**Statement:** $C(K)=\lfloor K/L\rfloor C(L)+C(K\bmod L)$, where $C(K)=\sum_{0\le j<K}f(j)$ and $f$ is $L$-periodic.

**Hypotheses / audit scope:** $L\ge1$, $K\ge0$, $f:\mathbb Z\to\{0,1\}$ has period $L$.

**Derivation / source evidence:** Partition the initial $K$ positions into complete $L$-blocks and one remaining prefix.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 9.

### Complement, MUR, OMC, and paired obstruction

#### PR-045-039 — MUR midpoint pair state

**Classification:** Exact mathematical definition.

**Statement:** $E=2M$, $L_R=M-R$, $U_R=M+R$.

**Hypotheses / audit scope:** Integer $M$, radius $R$ with eligible endpoints in the declared physical domain.

**Derivation / source evidence:** The source defines the bilateral Complement/MUR progression around one fixed even target.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-040 — Mirrored fixed-sum identity

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=2M=E$.

**Hypotheses / audit scope:** $E=2M$; $L_R=M-R$, $U_R=M+R$.

**Derivation / source evidence:** The radius cancels in the paired sum.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-041 — Mirrored product parabola

**Classification:** Universal exact arithmetic.

**Statement:** $L_RU_R=M^2-R^2$.

**Hypotheses / audit scope:** $L_R=M-R$, $U_R=M+R$.

**Derivation / source evidence:** Difference-of-squares factorization of the two midpoint endpoints.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-042 — Paired prime-zero radius phases

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid L_R\iff R\equiv M\pmod q$ and $q\mid U_R\iff R\equiv -M\pmod q$.

**Hypotheses / audit scope:** Positive modulus $q$; integer midpoint $M$, radius $R$.

**Derivation / source evidence:** Rearrange the two divisibility relations modulo $q$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-043 — Collision of paired odd-prime rays

**Classification:** Universal exact conditional theorem.

**Statement:** $M\equiv -M\pmod q\iff q\mid M\iff q\mid E$.

**Hypotheses / audit scope:** $q$ odd prime; $E=2M$.

**Derivation / source evidence:** The phases coincide iff $q\mid 2M$; $2$ is invertible modulo odd $q$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-044 — Local paired allowed-class count

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\mathrm{Allowed}_q(E)=\begin{cases}q-1,&q\mid E,\\q-2,&q\nmid E.\end{cases}$

**Hypotheses / audit scope:** $q$ odd prime, paired endpoint divisibility phases as defined above.

**Derivation / source evidence:** The two forbidden residue classes coincide in the target-divisor case and are distinct otherwise.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-045 — Paired full-period CRT capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\mathrm{Allowed}_{\mathcal Q}(E)=\prod_{q\in\mathcal Q}(q-\nu_q(E))$, where $\nu_q(E)=1$ if $q\mid E$ and $2$ otherwise.

**Hypotheses / audit scope:** $\mathcal Q$ finite set of odd primes; allowed residues exclude the two endpoint-zero phases.

**Derivation / source evidence:** Use the paired local count and CRT over the full product period.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 5.

#### PR-045-046 — Goldbach witness as a paired-prime radius

**Classification:** Universal exact conditional theorem.

**Statement:** $(M-R,M+R)$ is a Goldbach prime pair for $E=2M$ iff both endpoints are prime.

**Hypotheses / audit scope:** $E\ge4$ even and $R$ chosen in a parity-valid physical candidate domain, with endpoints at least $2$.

**Derivation / source evidence:** A Goldbach witness is exactly a pair of primes summing to the fixed even target.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-047 — Complementary prime-source coordinate

**Classification:** Exact mathematical definition.

**Statement:** $c_E(p)=E-p$ for each declared strict lower prime source $p\in\mathcal C_E$.

**Hypotheses / audit scope:** $E=2M$ even, $\mathcal C_E=\{p\text{ prime}:3\le p<M\}$.

**Derivation / source evidence:** The source uses lower-prime source layers to index reflected complements.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-048 — Strict complementary/Goldbach reflection

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mapsto\{p,E-p\}$ bijects strict source primes $p<E/2$ for which $E-p$ is prime with unordered off-diagonal Goldbach pairs of odd primes for $E$.

**Hypotheses / audit scope:** $E\ge8$ even, $p$ odd prime, $3\le p<E/2$.

**Derivation / source evidence:** Each unordered off-diagonal odd-prime pair has exactly one member below $E/2$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-049 — Proper complement prime-owner set

**Classification:** Exact mathematical definition.

**Statement:** $O_E(p)=\{q\text{ prime}:q\mid(E-p),\ q^2\le E-p\}$.

**Hypotheses / audit scope:** $E-p\ge2$ and $p$ is a strict lower source prime.

**Derivation / source evidence:** The source describes proper owner primes as those certifying composite complements through the square-root horizon.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-050 — Complete composite-complement owner certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $E-p\text{ composite}\iff O_E(p)\ne\varnothing$.

**Hypotheses / audit scope:** $E-p\ge2$.

**Derivation / source evidence:** A composite has at least one prime factor at most its square root; a prime has none satisfying $q^2\le E-p$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-051 — OMC complete owner cutoff

**Classification:** Universal exact conditional theorem.

**Statement:** $E-p\text{ composite}\implies \operatorname{lpf}(E-p)\le\lfloor\sqrt{E-3}\rfloor$.

**Hypotheses / audit scope:** $E$ even, $p\in\mathcal C_E$ so $p\ge3$.

**Derivation / source evidence:** The complement is at most $E-3$ and every composite has an LPF no greater than its square root.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-052 — Unique first-owner obstruction

**Classification:** Universal exact conditional theorem.

**Statement:** $c\text{ composite}\implies c\text{ is assigned exactly one first-owner prime }q=\operatorname{lpf}(c)$.

**Hypotheses / audit scope:** Composite integer $c\ge4$.

**Derivation / source evidence:** The least prime divisor is uniquely determined and is a proper composite certificate.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-053 — Disjoint complementary first-owner ledger

**Classification:** Universal exact conditional theorem.

**Statement:** $|\mathcal C_E|=G(E)+\sum_q H_q(E)$, with $G(E)=\#\{p\in\mathcal C_E:E-p\text{ prime}\}$ and $H_q(E)=\#\{p\in\mathcal C_E:E-p\text{ composite},\operatorname{lpf}(E-p)=q\}$.

**Hypotheses / audit scope:** Finite strict source set $\mathcal C_E$ as defined above.

**Derivation / source evidence:** Each prime-source complement is classified as prime or composite; each composite belongs to exactly one least-prime owner class.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-054 — Coalesced complementary owner capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid E\land q\mid(E-p)\implies p=q$ for a prime source $p$; hence the $q$-zero fiber has at most one prime-source layer.

**Hypotheses / audit scope:** $q,p$ primes and $q\mid E$.

**Derivation / source evidence:** Both divisibilities imply $q\mid p$; primality of $p$ forces $p=q$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

#### PR-045-055 — Goldbach countercase as zero-fiber saturation

**Classification:** Universal exact conditional theorem.

**Statement:** $G(E)=0\iff\mathcal C_E=\bigcup_q\{p\in\mathcal C_E:q\in O_E(p)\}$.

**Hypotheses / audit scope:** $E$ even, strict source domain $\mathcal C_E$; $G(E)$ counts strict off-diagonal odd-prime pairs.

**Derivation / source evidence:** The complete proper-owner union contains exactly the source layers with composite complements.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 6.

### Alternate processions, density, multiplicity, and scale

#### PR-045-056 — Totient/Coprime Procession

**Classification:** Exact mathematical definition.

**Statement:** $T(n)=(\varphi(n),n/\varphi(n))$.

**Hypotheses / audit scope:** Positive integer $n\ge2$.

**Derivation / source evidence:** The source records totient mass and its reciprocal coprime density as an alternate analytic state.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-057 — Totient ratio depends on distinct prime support

**Classification:** Universal exact conditional theorem.

**Statement:** $\displaystyle\frac n{\varphi(n)}=\prod_{p\mid n}\left(1-\frac1p\right)^{-1}$.

**Hypotheses / audit scope:** Integer $n\ge2$; product over distinct prime divisors.

**Derivation / source evidence:** Euler’s totient product makes this diagnostic insensitive to exponents at fixed distinct-prime support.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-058 — Omega Procession

**Classification:** Exact mathematical definition.

**Statement:** $\OmegaState(n)=(\omega(n),\Omega(n))$, where $\omega$ counts distinct prime divisors and $\Omega$ counts factors with multiplicity.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** The source distinguishes horizontal distinct factors from total factor depth.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-059 — Total Omega-one primality criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $\Omega(n)=1\iff n\text{ is prime}$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** Unique prime factorization has total exponent sum one exactly for a prime.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-060 — Distinct Omega-one prime-power criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $\omega(n)=1\iff n=p^a$ for one prime $p$ and exponent $a\ge1$.

**Hypotheses / audit scope:** $n\ge2$.

**Derivation / source evidence:** One distinct prime divisor means the entire factorization consists of one prime base.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-061 — Dyadic Scale Procession

**Classification:** Exact mathematical definition.

**Statement:** $Y_2(n)=\lfloor\log_2 n\rfloor$, $Z_2(n)=n-2^{Y_2(n)}$.

**Hypotheses / audit scope:** Integer $n\ge1$.

**Derivation / source evidence:** The source supplies a base-two shell coordinate.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-062 — Dyadic exact reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $n=2^{Y_2(n)}+Z_2(n)$.

**Hypotheses / audit scope:** $n\ge1$.

**Derivation / source evidence:** Rearrange the scale residual definition.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-063 — Dyadic residual shell range

**Classification:** Universal exact conditional theorem.

**Statement:** $0\le Z_2(n)<2^{Y_2(n)}$.

**Hypotheses / audit scope:** $n\ge1$.

**Derivation / source evidence:** The floor-logarithm interval is $2^Y\le n<2^{Y+1}$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-064 — Proximity prime-gap state

**Classification:** Exact mathematical definition.

**Statement:** For $n$ with strict neighboring primes $p_-(n)<n<p_+(n)$, record $(n-p_-(n),p_+(n)-n)$.

**Hypotheses / audit scope:** Integer $n\ge3$ with a preceding and succeeding prime.

**Derivation / source evidence:** The source defines Proximity by distance to the strictly previous and next prime.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-065 — Partition/Fracture indexed family

**Classification:** Exact mathematical definition.

**Statement:** Partition states are indexed by an even target $E$ and a chosen mirrored fractional anchor parameter $\rho$, with a local radius or $K_{\min}$ witness recorded relative to that anchor.

**Hypotheses / audit scope:** Even target $E$ and a declared admissible fractional-anchor family.

**Derivation / source evidence:** The source specifies mirrored fractional anchors and witness-placement measurements as the coordinate family.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-066 — Exponent/Power divisibility fiber

**Classification:** Exact mathematical definition.

**Statement:** For a chosen base $b\ge2$, the exponent fiber of $n$ records the integers $e\ge0$ for which $b^e\mid n$; the source also studies translated families $kB^e+a$.

**Hypotheses / audit scope:** Integer $n\ge1$ and base $b\ge2$.

**Derivation / source evidence:** The source retains vertical multiplicity and exponential phase separately from LPF ownership.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-067 — Prime-power exponent depth

**Classification:** Universal exact conditional theorem.

**Statement:** $p^e\mid n$ iff $e\le v_p(n)$, for prime $p$ and integer $e\ge0$.

**Hypotheses / audit scope:** $n\ge1$, prime $p$.

**Derivation / source evidence:** The source’s vertical power fiber records precisely the valuation levels at which a prime power divides the integer.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-068 — Factorial magnitude bracket

**Classification:** Exact mathematical definition.

**Statement:** $k!\le n<(k+1)!$ is the factorial scale bracket at index $k$.

**Hypotheses / audit scope:** $n\ge1$ and a chosen integer $k$ satisfying the bracket.

**Derivation / source evidence:** The source separates numerical magnitude bracket from factorial divisibility and factoradic address.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-069 — Factorial divisor pillar

**Classification:** Exact mathematical definition.

**Statement:** $P_!(n)=\max\{j\ge1:j!\mid n\}$.

**Hypotheses / audit scope:** Integer $n\ge1$.

**Derivation / source evidence:** This formalizes the source’s factorial divisibility pillar as a distinct coordinate.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

#### PR-045-070 — Factoradic additive address

**Classification:** Exact mathematical definition.

**Statement:** An integer may be represented by factorial-place digits $n=\sum_{j=1}^{m}a_jj!$ with $0\le a_j\le j$.

**Hypotheses / audit scope:** Integer $n\ge0$ and its standard finite factoradic digits.

**Derivation / source evidence:** The source names the additive factoradic address as a separate factorial coordinate family.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 7.

### Semiprime rails, affine owner coordinates, Twin +2, and local factors

#### PR-045-071 — Fixed-largest-prime semiprime rail

**Classification:** Universal exact conditional theorem.

**Statement:** $\{n:n=p_i p_k,\ 1\le i<k\}=\{p_1p_k,\ldots,p_{k-1}p_k\}$ consists exactly of semiprimes with largest prime factor $p_k$ and strictly smaller LPF.

**Hypotheses / audit scope:** $p_1<p_2<\cdots$ enumerates the primes; $k\ge2$.

**Derivation / source evidence:** Every semiprime with two unequal prime factors is uniquely the product of its least and greatest prime factor.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-072 — Fixed-largest-prime rail cardinality

**Classification:** Universal exact arithmetic.

**Statement:** $\#\{p_i p_k:1\le i<k\}=k-1$.

**Hypotheses / audit scope:** Prime index $k\ge2$.

**Derivation / source evidence:** All $k-1$ products are different since their smaller prime factors differ.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-073 — Paired-owner Diophantine carrier

**Classification:** Exact mathematical definition.

**Statement:** $q a+s b=E$, with the two endpoints $qa$ and $sb$ carrying owner-prime labels $q,s$.

**Hypotheses / audit scope:** Even target $E$, prime labels $q,s$ and integer cofactors $a,b$ chosen so both endpoints fit the physical paired domain.

**Derivation / source evidence:** The source describes a paired-owner affine rail for candidate endpoint pairs.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-074 — Distinct-owner affine solution family

**Classification:** Universal exact conditional theorem.

**Statement:** If $q\ne s$ and $q a_0+s b_0=E$, then all integer solutions satisfy $a=a_0+s t$, $b=b_0-q t$ for a unique $t\in\mathbb Z$.

**Hypotheses / audit scope:** Distinct prime labels $q,s$ and one initial integer solution.

**Derivation / source evidence:** Coprimality of distinct primes gives the general integer solution of the two-variable linear equation.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-075 — Physical affine rail becomes a finite interval

**Classification:** Universal exact conditional theorem.

**Statement:** Imposing finite lower/upper bounds on $qa$ and $sb$ yields an intersection of integer inequalities that is a finite interval in the rail parameter $t$.

**Hypotheses / audit scope:** The affine family of the distinct-owner affine solution family and bounded physical endpoint windows.

**Derivation / source evidence:** Both endpoints depend linearly on $t$; their physical bounds give linear inequalities in one variable.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-076 — Twin +2 translated channel

**Classification:** Exact mathematical definition.

**Statement:** $L_j=jB+r$ and $U_j=jB+r+2$.

**Hypotheses / audit scope:** Integers $B\ge1$, $j,r$.

**Derivation / source evidence:** The fixed-separation progression is an exact two-endpoint translated channel.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-077 — Twin external-prime two-class exclusion

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jB+r)$ or $q\mid(jB+r+2)$ forbids exactly two distinct classes of $j\bmod q$, leaving $q-2$ allowed classes.

**Hypotheses / audit scope:** $q$ odd prime with $q\nmid B$.

**Derivation / source evidence:** Invert $B$ modulo $q$; the two phases differ by $2B^{-1}$, which is nonzero modulo odd $q$.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 8.

#### PR-045-078 — Finite Twin CRT capacity product

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\mathrm{Allowed}_{\mathcal Q}^{(+2)}=\prod_{q\in\mathcal Q}(q-2)$.

**Hypotheses / audit scope:** $\mathcal Q$ finite set of odd primes, all coprime to translation anchor $B$; count over one complete $\prod_{q\in\mathcal Q}q$ multiplier period.

**Derivation / source evidence:** CRT multiplies the two-phase-complement local counts.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 9.

#### PR-045-079 — Normalized Twin local algebraic factor

**Classification:** Universal exact arithmetic.

**Statement:** $\displaystyle\frac{1-2/q}{(1-1/q)^2}=\frac{q(q-2)}{(q-1)^2}=1-\frac1{(q-1)^2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** Simplify the $q-2$ local fraction relative to two independent prime-residue factors, as described in the singular-series bridge.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 10.

#### PR-045-080 — Goldbach target-divisor local correction ratio

**Classification:** Universal exact arithmetic.

**Statement:** $\displaystyle\frac{(1-1/q)/(1-1/q)^2}{(1-2/q)/(1-1/q)^2}=\frac{q-1}{q-2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$; compare coalesced $q\mid E$ versus distinct $q\nmid E$ local classes.

**Derivation / source evidence:** The coalesced case retains $q-1$ classes versus $q-2$ in the generic case; normalization cancels in the ratio.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 10.

### Source-reported finite arithmetic validations

#### PR-045-081 — Audited even-target Goldbach sweep

**Classification:** Source-reported finite validation.

**Statement:** The reference reports zero Goldbach failures for the finite even-target range $4\le E\le10{,}000{,}000$.

**Hypotheses / audit scope:** The recorded 11D finite audit; all even target values in the stated interval.

**Derivation / source evidence:** Section 7 explicitly labels the 11D run as FINITE-EXACT.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 9.

#### PR-045-082 — Million-target paired-owner wheel reconstruction

**Classification:** Source-reported finite validation.

**Statement:** At $E=1{,}000{,}000$, the recorded PairedOwner audit reconstructed all $5{,}472$ nonempty owner-pair families with zero failures using wheel moduli $210$, $2310$, and $30030$.

**Hypotheses / audit scope:** The single stated target $E=1{,}000{,}000$, recorded wheel-mask experiments.

**Derivation / source evidence:** The source reports exact agreement with the reference owner states for this finite owner-family population.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 9.

#### PR-045-083 — Complementary outer-shell finite stress

**Classification:** Source-reported finite validation.

**Statement:** The reference reports that selected outer-shell stress targets through approximately $10^{10}$ satisfied the tested adaptive finite bounds.

**Hypotheses / audit scope:** The selected target collection reported by the source, with upper tested scale approximately $10^{10}$.

**Derivation / source evidence:** The PDF summarizes selected finite stress experiments under the FINITE-EXACT heading.

**Source:** [S01](https://drive.google.com/file/d/139hHRJqWY5vBSedVuoqMxR6EaFExwWOs/view), p. 9.

## Source provenance and bounded audit details

- **Procession status:** the PDF is a consolidated reference outline through October 5, 2026; its processions and theorems are recorded here using explicit integer domains and assumptions. [S01], pp. 2–10.
- **Formal compilation evidence:** the source names classes of previously compiled Lean infrastructure, including physical row/radius bridges and PrefixMask/index/query components. Module-level build transcripts and axiom receipts belong to their referenced checkpoints. [S01], pp. 2, 9–12.
- **Finite arithmetic receipts:** the PDF reports an 11D sweep through 10,000,000, a single-target $E=1,000,000$ wheel/PairedOwner reconstruction of 5,472 owner-pair families, and selected outer-shell tests to approximately $10^{10}$. These are recorded at their stated finite scopes. [S01], p. 9.
- **Empirical measurements:** a smooth-depth Flicker standard deviation near $C_P\Gamma^{-1/2}$ and external-prime resonance occupancy fits are recorded by the PDF as EMPIRICAL-LAW; the exact local residue/phase identities are recorded above. [S01], pp. 9–10.
- **Theorem-development targets:** deterministic PrefixMask discrepancy, paired first-owner mask equivalence, Goldbach capacity, Twin +2 survivor margin, and finite spectral/character analysis are registered as future formalization objectives in the source. [S01], p. 11.

**Next assigned batch:** Batch 046 — `5UP_ForReview_Lessons_Canonical_Definitions_Reference_2026-10-05.pdf`.
