# Batch 039 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 039  
**Source files:** 1 PDF  
**Catalogued source size:** 308,456 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-039-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5iBER_Space_Expansion_Modular_Signatures_Anchors_Prime_Derivation_2026-10-05.pdf](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view) | `checkpoint_2026-10-05/` | 308,456 | 12 |

## Evidence classes

- **Exact mathematical definition:** a state map, arithmetic coordinate, predicate, fiber, or derived construction explicitly specified by the source.
- **Universal exact arithmetic:** an elementary exact identity valid over the listed domain, with a direct derivation.
- **Universal exact conditional theorem:** an exact equivalence, implication, partition, or counting fact with explicit hypotheses and argument.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 19 |
| Universal exact arithmetic | 11 |
| Universal exact conditional theorem | 46 |
| **Total** | **76** |

## Numbered mathematical records


### Typed procession and primitive QR arithmetic

#### PR-039-001 — Indexed procession state

**Classification:** Exact mathematical definition.

**Statement:** $P_\alpha:I_\alpha\to S_\alpha$ is a typed state map for a procession indexed by $I_\alpha$.

**Hypotheses:** Declared index type $I_\alpha$ and state type $S_\alpha$.

**Proof / exact derivation:** This is the source definition of an individually typed procession, with no common numeric-coordinate requirement.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §1, p. 2.

#### PR-039-002 — Common-base configuration signature

**Classification:** Exact mathematical definition.

**Statement:** $\Sigma_C(b)=(P_i(\pi_i(b)))_{i\in C}$.

**Hypotheses:** A common base $B_C$, $b\in B_C$, and typed maps $\pi_i:B_C\to I_i$ for every $i\in C$.

**Proof / exact derivation:** Compose each indexing projection with its state map and collect the resulting typed states.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §1, p. 2.

#### PR-039-003 — Quotient/residual coordinate

**Classification:** Exact mathematical definition.

**Statement:** $C(N,d)=(Q_d(N),R_d(N))=(\lfloor N/d\rfloor,N\bmod d)$.

**Hypotheses:** Integer $N$; integer $d\ge1$; Euclidean remainder convention.

**Proof / exact derivation:** The coordinate is the ordinary Euclidean division state.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-004 — Euclidean reconstruction identity

**Classification:** Universal exact arithmetic.

**Statement:** $N=dQ_d(N)+R_d(N)$ with $0\le R_d(N)<d$.

**Hypotheses:** Integer $N$; $d\ge1$.

**Proof / exact derivation:** Apply the Euclidean division algorithm.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-005 — Unique Euclidean address

**Classification:** Universal exact conditional theorem.

**Statement:** If $N=dq+r$ and $0\le r<d$, then $q=\lfloor N/d\rfloor$ and $r=N\bmod d$.

**Hypotheses:** Integers $N,q,r$; $d\ge1$.

**Proof / exact derivation:** The division algorithm gives unique quotient and remainder in the stated residue range.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-006 — Complete single QR reconstruction

**Classification:** Universal exact conditional theorem.

**Statement:** The triple $(d,Q_d(N),R_d(N))$ determines $N$ uniquely by $N=dQ_d(N)+R_d(N)$.

**Hypotheses:** Positive modulus $d$ and its complete quotient/residual coordinate.

**Proof / exact derivation:** Compute $dQ+R$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-007 — Modular zero/divisibility equivalence

**Classification:** Universal exact arithmetic.

**Statement:** $R_d(N)=0\iff d\mid N$.

**Hypotheses:** Integer $N$; $d\ge1$.

**Proof / exact derivation:** Euclidean division has zero remainder exactly for integer divisibility.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§2–3, p. 2.

#### PR-039-008 — Additive residue transport

**Classification:** Universal exact arithmetic.

**Statement:** $R_d(x+y)\equiv R_d(x)+R_d(y)\pmod d$.

**Hypotheses:** Integers $x,y$; $d\ge1$.

**Proof / exact derivation:** Write $x=dQ_x+R_x$, $y=dQ_y+R_y$ and reduce their sum modulo $d$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-009 — Additive carry to quotient

**Classification:** Universal exact arithmetic.

**Statement:** $Q_d(x+y)=Q_d(x)+Q_d(y)+\lfloor(R_d(x)+R_d(y))/d\rfloor$.

**Hypotheses:** Integers $x,y$; $d\ge1$.

**Proof / exact derivation:** The sum of two residues lies in $[0,2d)$ and contributes the displayed carry.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-010 — Multiplicative residue transport

**Classification:** Universal exact arithmetic.

**Statement:** $R_d(xy)\equiv R_d(x)R_d(y)\pmod d$.

**Hypotheses:** Integers $x,y$; $d\ge1$.

**Proof / exact derivation:** Multiply the Euclidean decompositions and reduce modulo $d$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.

#### PR-039-011 — Known-anchor modular translation

**Classification:** Universal exact arithmetic.

**Statement:** $(kA+t)\bmod d=\bigl(k(A\bmod d)+t\bigr)\bmod d$.

**Hypotheses:** Integers $A,k,t$; $d\ge1$.

**Proof / exact derivation:** Reduce $A$ modulo $d$ before multiplication and addition.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§2,10, p. 2.

#### PR-039-012 — Reverse zero-anchor phase

**Classification:** Universal exact arithmetic.

**Statement:** $d\mid A\implies (A-k)\bmod d=(-k)\bmod d$.

**Hypotheses:** Integers $A,k$; $d\ge1$; $d\mid A$.

**Proof / exact derivation:** Use $A\equiv0\pmod d$ and subtract $k$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §2, p. 2.


### Full Modular Signature and quotient bands

#### PR-039-013 — Full Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{FullSig}(N)=\{(d,\lfloor N/d\rfloor,N\bmod d):2\le d\le N\}$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** The source indexes the full detection signature over all integer moduli in $[2,N]$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-014 — Terminal full-signature coordinate

**Classification:** Universal exact arithmetic.

**Statement:** $C(N,N)=(1,0)$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** Divide $N$ by itself.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-015 — Upper terminal quotient band

**Classification:** Universal exact conditional theorem.

**Statement:** $N/2<d\le N\implies Q_d(N)=1$.

**Hypotheses:** Positive integers $N,d$.

**Proof / exact derivation:** The inequalities yield $1\le N/d<2$, so its floor equals $1$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-016 — Upper terminal remainder formula

**Classification:** Universal exact conditional theorem.

**Statement:** $N/2<d\le N\implies R_d(N)=N-d$.

**Hypotheses:** Positive integers $N,d$.

**Proof / exact derivation:** Use the quotient-one identity $N=d+R_d(N)$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-017 — Fixed-quotient modulus interval

**Classification:** Universal exact conditional theorem.

**Statement:** $Q_d(N)=q\iff\lfloor N/(q+1)\rfloor+1\le d\le\lfloor N/q\rfloor$.

**Hypotheses:** Positive integers $N,d,q$ with $q\ge1$.

**Proof / exact derivation:** The condition $q\le N/d<q+1$ is equivalent to $N/(q+1)<d\le N/q$; take integral endpoints.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-018 — Quotient-band residual law

**Classification:** Universal exact conditional theorem.

**Statement:** $Q_d(N)=q\implies R_d(N)=N-qd$.

**Hypotheses:** Positive integers $N,d$ and quotient $q$.

**Proof / exact derivation:** Rearrange $N=dQ_d(N)+R_d(N)$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-019 — Exact quotient-band cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{d\ge1:Q_d(N)=q\}=\lfloor N/q\rfloor-\lfloor N/(q+1)\rfloor$.

**Hypotheses:** Positive integer $N$; integer $q\ge1$.

**Proof / exact derivation:** Count integers in the fixed-quotient interval stated in the source.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-020 — Proper-divisor zero support

**Classification:** Universal exact conditional theorem.

**Statement:** $2\le d<N:\ R_d(N)=0\iff d$ is a nontrivial proper divisor of $N$.

**Hypotheses:** Integer $N\ge2$; integer $d$ with $2\le d<N$.

**Proof / exact derivation:** Combine the modular zero equivalence with the strict bounds on $d$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §3, p. 3.

#### PR-039-021 — Full-signature primality terminal criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $N$ is prime $\iff$ its only zero-residual modulus in $[2,N]$ is $N$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** A prime has no proper divisors; every composite has a proper divisor in $[2,N-1]$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§3,6, p. 3.


### Prime projection and prime-free detection

#### PR-039-022 — Prime Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{PrimeSig}(N)=\{(p,\lfloor N/p\rfloor,N\bmod p):2\le p\le N,\ p\text{ prime}\}$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** This is the restriction of the full signature to prime-indexed moduli.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §4, p. 4.

#### PR-039-023 — Composite zero has a prime zero

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid N$ and $d\ge2\implies\exists p\text{ prime}: p\mid d\ \wedge\ p\mid N$.

**Hypotheses:** Positive integers $N,d$; $d\ge2$.

**Proof / exact derivation:** Choose any prime divisor $p$ of $d$; transitivity of divisibility gives $p\mid N$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §4, p. 4.

#### PR-039-024 — Detection-modulus domain

**Classification:** Exact mathematical definition.

**Statement:** $D_N=\{d\in\mathbb Z:2\le d\le\lfloor\sqrt N\rfloor\}$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** This is the bounded full-modulus detection domain in the source.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.1, p. 4.

#### PR-039-025 — Detection zero set

**Classification:** Exact mathematical definition.

**Statement:** $Z_N=\{d\in D_N:N\bmod d=0\}$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** This records the proper zero fibers through the square-root detection horizon.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.1, p. 4.

#### PR-039-026 — Prime detection by empty zero support

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_N=\varnothing\iff N$ is prime.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** A composite has a proper divisor not exceeding $\sqrt N$; a prime has none.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.1, p. 4.

#### PR-039-027 — First zero is least prime factor

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_N\ne\varnothing\implies\min Z_N=\operatorname{lpf}(N)$.

**Hypotheses:** Composite integer $N\ge4$.

**Proof / exact derivation:** The smallest divisor $d>1$ is prime, for otherwise a smaller nontrivial divisor divides $d$ and $N$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.1, p. 4.

#### PR-039-028 — Largest detection zero is lower square-root factor

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_N\ne\varnothing\implies d_*=\max Z_N\le\sqrt N$, with $N=d_*(N/d_*)$.

**Hypotheses:** Composite integer $N\ge4$.

**Proof / exact derivation:** The maximum is a divisor within the detection interval and determines its corresponding paired factor $N/d_*$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.1, p. 4.

#### PR-039-029 — Prime-free Unit owner coordinate

**Classification:** Exact mathematical definition.

**Statement:** $Y_U(N)=N$ when $Z_N=\varnothing$, and $Y_U(N)=\min Z_N$ otherwise.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** This is the all-integer-divisibility constructor in the source.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.2, p. 4.

#### PR-039-030 — Prime-free Unit cofactor coordinate

**Classification:** Exact mathematical definition.

**Statement:** $Z_U(N)=N/Y_U(N)$.

**Hypotheses:** Integer $N\ge2$; $Y_U(N)$ as defined in §5.2.

**Proof / exact derivation:** The constructor defines a cofactor using its detected owner divisor.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.2, p. 4.

#### PR-039-031 — Unit owner compatibility theorem

**Classification:** Universal exact conditional theorem.

**Statement:** $Y_U(N)=\operatorname{lpf}(N)$, taking $\operatorname{lpf}(p)=p$ for prime $p$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** For prime $N$, the detection set is empty and $Y_U(N)=N$; for composite $N$, the first zero is its least prime factor.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.2, p. 4.

#### PR-039-032 — Unit product reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $Y_U(N)\,Z_U(N)=N$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** Substitute the definition $Z_U(N)=N/Y_U(N)$ and use $Y_U(N)\mid N$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.2, p. 4.

#### PR-039-033 — Prime Unit cofactor

**Classification:** Universal exact conditional theorem.

**Statement:** $N$ prime $\implies Y_U(N)=N$ and $Z_U(N)=1$.

**Hypotheses:** Integer $N\ge2$.

**Proof / exact derivation:** Empty detection support selects $Y_U(N)=N$, yielding cofactor $N/N=1$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.2, p. 4.


### First-owner layers and derived primes

#### PR-039-034 — All-integer bounded first-owner layer

**Classification:** Exact mathematical definition.

**Statement:** $U_B=\{2,\dots,B\}$ and $E_d(B)=\{m\in U_B:d\mid m\ \land\ \neg\exists j\,(2\le j<d\land j\mid m)\}$.

**Hypotheses:** Integers $B\ge2$ and $2\le d\le B$.

**Proof / exact derivation:** The stage-$d$ owner fiber uses the least nontrivial divisor condition.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.3, p. 5.

#### PR-039-035 — Unique first-owner partition

**Classification:** Universal exact conditional theorem.

**Statement:** $U_B=\bigsqcup_{d=2}^B E_d(B)$.

**Hypotheses:** Integer $B\ge2$.

**Proof / exact derivation:** Every $m\ge2$ has one least divisor greater than $1$, so membership in exactly one $E_d(B)$ follows.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.3, p. 5.

#### PR-039-036 — First-owner stage label is prime

**Classification:** Universal exact conditional theorem.

**Statement:** $m\in E_d(B)\implies d$ is prime.

**Hypotheses:** Integers $2\le d\le B$ and $m\in U_B$.

**Proof / exact derivation:** If $d$ were composite, a divisor $j$ with $2\le j<d$ would divide both $d$ and $m$, contradicting first ownership.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.3, p. 5.

#### PR-039-037 — Prime-stage nonemptiness equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $E_d(B)\ne\varnothing\iff d$ is prime.

**Hypotheses:** Integers $B\ge2$ and $2\le d\le B$.

**Proof / exact derivation:** A prime $d$ owns $m=d$; any composite $d$ is excluded by one of its smaller divisors for every multiple.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.3, p. 5.

#### PR-039-038 — Exact empty composite-stage property

**Classification:** Universal exact conditional theorem.

**Statement:** $d$ composite $\implies E_d(B)=\varnothing$.

**Hypotheses:** Integers $B\ge2$, $2\le d\le B$.

**Proof / exact derivation:** Every multiple of composite $d$ has a smaller divisor than $d$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §5.3, p. 5.

#### PR-039-039 — Singular terminal zero predicate

**Classification:** Exact mathematical definition.

**Statement:** $Z(k)=\{d:2\le d\le k,\ k\bmod d=0\}$ and $\operatorname{STZ}(k)\!:\!\iff Z(k)=\{k\}$.

**Hypotheses:** Integer $k\ge2$.

**Proof / exact derivation:** The source defines a terminal-zero predicate over the full modulus range.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §6, p. 5.

#### PR-039-040 — Singular terminal zero prime equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{STZ}(k)\iff k$ is prime.

**Hypotheses:** Integer $k\ge2$.

**Proof / exact derivation:** Only $d=k$ divides a prime in the full range; a composite has a proper divisor producing an earlier zero.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §6, p. 5.

#### PR-039-041 — Detection and STZ equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_k=\varnothing\iff\operatorname{STZ}(k)$.

**Hypotheses:** Integer $k\ge2$; $Z_k$ denotes the square-root detection set.

**Proof / exact derivation:** Each side is equivalent to primality by the two source detection criteria.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§5.1,6, p. 5.

#### PR-039-042 — Derived prime-generator set

**Classification:** Exact mathematical definition.

**Statement:** $G_n=\{k\in\mathbb Z:2\le k\le n,\ \operatorname{STZ}(k)\}$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** This is the source generator set formed from full-signature terminal zeros.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.

#### PR-039-043 — Derived generators equal classical primes

**Classification:** Universal exact conditional theorem.

**Statement:** $G_n=\{p:2\le p\le n,\ p\text{ prime}\}$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** Apply the STZ/primality equivalence elementwise.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.

#### PR-039-044 — Derived prime stages match STZ generators

**Classification:** Universal exact conditional theorem.

**Statement:** $G_n=\{d:2\le d\le n,\ E_d(n)\ne\varnothing\}$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** Both membership predicates characterize exactly the primes up to $n$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§5.3,6,8, p. 6.


### Factorial resets, reversed cosets, and derived primorial

#### PR-039-045 — Factorial reset for all lower moduli

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le d\le n\implies d\mid n!$.

**Hypotheses:** Integers $n\ge1$, $d\in[1,n]$.

**Proof / exact derivation:** The product $n!=1\cdot2\cdots n$ contains $d$ as a factor.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §7, p. 5.

#### PR-039-046 — Factorial zero phase

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le d\le n\implies n!\bmod d=0$.

**Hypotheses:** Integers $n\ge1$ and $d\in[1,n]$.

**Proof / exact derivation:** Combine the factorial reset divisibility with Euclidean zero remainder.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §7, p. 5.

#### PR-039-047 — Exact factorial QR coordinate

**Classification:** Universal exact conditional theorem.

**Statement:** $C(n!,d)=(n!/d,0)$.

**Hypotheses:** Integers $1\le d\le n$.

**Proof / exact derivation:** The factorial is divisible by $d$, so its quotient is exact and remainder zero.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §7, p. 6.

#### PR-039-048 — Reverse factorial residue transport

**Classification:** Universal exact conditional theorem.

**Statement:** $(n!-k)\bmod d=(-k)\bmod d$.

**Hypotheses:** Integers $n\ge1$, $1\le d\le n$, and integer $k$.

**Proof / exact derivation:** Reduce $n!\equiv0\pmod d$ and subtract $k$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §7, p. 5.

#### PR-039-049 — Reverse factorial zero-support equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid(n!-k)\iff d\mid k$.

**Hypotheses:** Integers $n\ge1$, $1\le d\le n$, and integer $k$.

**Proof / exact derivation:** The two integers are congruent to $-k$ and $k$ up to sign modulo $d$, preserving the zero class.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §7, p. 5.

#### PR-039-050 — Factorial-multiple reset blocks

**Classification:** Universal exact conditional theorem.

**Statement:** $(jn!+r)\bmod d=r\bmod d$.

**Hypotheses:** Integers $n\ge1$, $1\le d\le n$, and integers $j,r$.

**Proof / exact derivation:** Every block offset $jn!$ is divisible by $d$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §7, p. 6.

#### PR-039-051 — Derived prime product

**Classification:** Exact mathematical definition.

**Statement:** $P_F(n)=\prod_{k\in G_n} k$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** Multiply the derived generator labels from STZ.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.

#### PR-039-052 — Prime-free primorial recovery

**Classification:** Universal exact conditional theorem.

**Statement:** $P_F(n)=n\#=\prod_{p\le n,\,p\text{ prime}}p$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** Replace $G_n$ by the classical prime set using the derived-generator equality.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.

#### PR-039-053 — Primorial square-free property

**Classification:** Universal exact conditional theorem.

**Statement:** Every prime $p\le n$ appears in $n\#$ with exponent exactly $1$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** The derived generator set contains each prime label once, and the prime product uses one copy per label.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.

#### PR-039-054 — Primorial divides factorial

**Classification:** Universal exact conditional theorem.

**Statement:** $n\#\mid n!$.

**Hypotheses:** Integer $n\ge2$.

**Proof / exact derivation:** Each prime $p\le n$ occurs among the factors $1,\dots,n$; the product of these distinct pairwise coprime primes divides $n!$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§7–8, p. 6.

#### PR-039-055 — LCM universal reset

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le d\le n\implies d\mid\operatorname{lcm}(1,\dots,n)\mid n!$.

**Hypotheses:** Integer $n\ge1$; $d\in[1,n]$.

**Proof / exact derivation:** The least common multiple is divisible by each member of its defining list and divides their common multiple $n!$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.


### Primorial, external-prime, and arbitrary-anchor phases

#### PR-039-056 — Primorial-supported prime zero phase

**Classification:** Universal exact conditional theorem.

**Statement:** $p\le P$, $p$ prime, and $W=P\#\implies p\mid W$.

**Hypotheses:** Integers $P\ge2$; prime $p\le P$.

**Proof / exact derivation:** Every eligible prime occurs in the primorial product.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §9, p. 7.

#### PR-039-057 — Primorial WaveSet phase invariance

**Classification:** Universal exact conditional theorem.

**Statement:** $(jW+r)\bmod p=r\bmod p$.

**Hypotheses:** Integers $j,r$; prime $p\mid W$.

**Proof / exact derivation:** The offset $jW$ vanishes modulo $p$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §9, p. 7.

#### PR-039-058 — Invertible external-prime phase equation

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jW+r)\iff j\equiv-rW^{-1}\pmod q$.

**Hypotheses:** Prime $q$ with $\gcd(W,q)=1$; integers $j,r$; $W^{-1}$ modulo $q$.

**Proof / exact derivation:** Solve $jW\equiv-r\pmod q$ by multiplying by the modular inverse of $W$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §9, p. 7.

#### PR-039-059 — External +2 paired forbidden classes

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jW+r)$ or $q\mid(jW+r+2)$ holds at the two classes $j\equiv-rW^{-1},-(r+2)W^{-1}\pmod q$.

**Hypotheses:** Odd prime $q$ with $q\nmid W$.

**Proof / exact derivation:** Apply the external-prime equation to offsets $r$ and $r+2$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §9, p. 7.

#### PR-039-060 — External +2 local allowed capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $q$ leaves exactly $q-2$ unblocked classes of $j\pmod q$ for $(jW+r,jW+r+2)$.

**Hypotheses:** Odd prime $q$ with $q\nmid W$.

**Proof / exact derivation:** The difference of the forbidden residues equals $2W^{-1}\not\equiv0\pmod q$; two of $q$ classes are excluded.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §9, p. 7.

#### PR-039-061 — Arbitrary-anchor phase map

**Classification:** Exact mathematical definition.

**Statement:** $\varphi_{A,t,d}(k)=(k(A\bmod d)+t)\bmod d$.

**Hypotheses:** Integers $A,t,k$; $d\ge1$.

**Proof / exact derivation:** The source records the general anchored-block phase as a typed state.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §10, p. 7.

#### PR-039-062 — Zero-phase anchor repeats its local residue

**Classification:** Universal exact conditional theorem.

**Statement:** $d\mid A\implies\varphi_{A,t,d}(k)=t\bmod d$ for all $k$.

**Hypotheses:** Integers $A,t,k$; $d\ge1$; $d\mid A$.

**Proof / exact derivation:** The coefficient $A\bmod d$ is zero.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §10, p. 7.

#### PR-039-063 — Phase advance per anchor block

**Classification:** Universal exact arithmetic.

**Statement:** $\varphi_{A,t,d}(k+1)\equiv\varphi_{A,t,d}(k)+A\pmod d$.

**Hypotheses:** Integers $A,t,k$; $d\ge1$.

**Proof / exact derivation:** Subtract adjacent translated arguments $(k+1)A+t$ and $kA+t$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §10, p. 7.

#### PR-039-064 — Exact minimal local block period

**Classification:** Universal exact conditional theorem.

**Statement:** For $d\ge1$, the phase sequence $\varphi_{A,t,d}$ has minimal positive period $L_d=d/\gcd(A,d)$.

**Hypotheses:** Integers $A,t$; $d\ge1$; with $\gcd(0,d)=d$.

**Proof / exact derivation:** A period $h>0$ satisfies $hA\equiv0\pmod d$; the least such $h$ is $d/\gcd(A,d)$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §10, p. 7.

#### PR-039-065 — Finite anchor phase-vector period

**Classification:** Universal exact conditional theorem.

**Statement:** A phase vector indexed by finite $\mathcal D$ repeats with period $L=\operatorname{lcm}_{d\in\mathcal D}(d/\gcd(A,d))$.

**Hypotheses:** Finite nonempty family $\mathcal D$ of positive moduli; integer anchor $A$.

**Proof / exact derivation:** A simultaneous repeat requires an integer period divisible by each local period; their LCM is minimal.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §10, p. 7.

#### PR-039-066 — Anchor reconstruction from one complete QR coordinate

**Classification:** Universal exact conditional theorem.

**Statement:** $A=dQ_d(A)+R_d(A)$; hence the complete coordinate determines $A$ and every $A\bmod m$.

**Hypotheses:** Integer $A$; $d,m\ge1$.

**Proof / exact derivation:** Apply Euclidean reconstruction and then reduce the reconstructed $A$ modulo any $m$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §10, p. 7.


### Factorial brackets, divisor pillars, and exponent fibers

#### PR-039-067 — Factorial magnitude bracket

**Classification:** Exact mathematical definition.

**Statement:** $k!\le N<(k+1)!$ is the magnitude bracket of $N$.

**Hypotheses:** Integer $N\ge2$; uniquely determined integer $k\ge2$.

**Proof / exact derivation:** Factorial values are strictly increasing for $k\ge2$, so exactly one bracket contains $N$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §11, p. 8.

#### PR-039-068 — Factorial divisor pillar

**Classification:** Exact mathematical definition.

**Statement:** $J(N)=\max\{j\ge1:j!\mid N\}$.

**Hypotheses:** Positive integer $N$.

**Proof / exact derivation:** The defining set is nonempty since $1!\mid N$ and finite since $j!>N$ for sufficiently large $j$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §11, p. 8.

#### PR-039-069 — Vertical exponent-divisibility fiber

**Classification:** Exact mathematical definition.

**Statement:** $V_b(N)=\{e\ge0:b^e\mid N\}$.

**Hypotheses:** Positive integer $N$; integer base $b\ge2$.

**Proof / exact derivation:** This records the source vertical prime-power/multiplier depth independently of its single horizontal first owner.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §11, p. 8.

#### PR-039-070 — Vertical exponent fiber is an initial segment

**Classification:** Universal exact conditional theorem.

**Statement:** $V_b(N)=\{0,1,\dots,\max V_b(N)\}$.

**Hypotheses:** Positive integer $N$; integer $b\ge2$.

**Proof / exact derivation:** If $b^e\mid N$, then $b^f\mid N$ for every integer $0\le f\le e$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §11, p. 8.

#### PR-039-071 — Exponential modular quotient state

**Classification:** Exact mathematical definition.

**Statement:** $Q_m(e)=\left\lfloor(MB^e+C)/m\right\rfloor$.

**Hypotheses:** Integers $M,C$; integer $B\ge1$, exponent $e\ge0$, modulus $m\ge1$.

**Proof / exact derivation:** The source retains the quotient under exponential-scale transport.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §12, p. 8.

#### PR-039-072 — Exponential modular remainder state

**Classification:** Exact mathematical definition.

**Statement:** $R_m(e)=(MB^e+C)\bmod m$.

**Hypotheses:** Integers $M,C$; integer $B\ge1$, exponent $e\ge0$, modulus $m\ge1$.

**Proof / exact derivation:** The source retains the residue alongside its quotient.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §12, p. 8.

#### PR-039-073 — Exponential QR reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $MB^e+C=mQ_m(e)+R_m(e)$ with $0\le R_m(e)<m$.

**Hypotheses:** Integers $M,C$; integer $B\ge1$, exponent $e\ge0$, modulus $m\ge1$.

**Proof / exact derivation:** Apply Euclidean division to $N_e=MB^e+C$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §12, p. 8.

#### PR-039-074 — Coprime-power periodicity

**Classification:** Universal exact conditional theorem.

**Statement:** $\gcd(B,m)=1\implies B^e\bmod m$ is periodic in $e$; accordingly $R_m(e)$ is periodic.

**Hypotheses:** Integers $B\ge1$, $m\ge1$, and $M,C$; $e\ge0$.

**Proof / exact derivation:** The residues of $B^e$ lie in the finite multiplicative unit group modulo $m$ and repeat from the initial power.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §12, p. 8.

#### PR-039-075 — Locked exponential residue

**Classification:** Universal exact conditional theorem.

**Statement:** $m\mid B^{e_0}\implies R_m(e)=C\bmod m$ for all $e\ge e_0$.

**Hypotheses:** Integers $m\ge1$, $B\ge1$, $e_0\ge0$, and $M,C$.

**Proof / exact derivation:** For $e\ge e_0$, $B^e$ is divisible by $m$, and $MB^e+C\equiv C\pmod m$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §12, p. 8.

#### PR-039-076 — Exponential quotient growth with fixed residue

**Classification:** Universal exact conditional theorem.

**Statement:** $Q_m(e)=(MB^e+C-R_m(e))/m$; when $M>0$ and $B\ge2$, $Q_m(e)$ is unbounded as $e\to\infty$.

**Hypotheses:** Integers $M>0$, $B\ge2$, $m\ge1$, $C$ fixed; $e\ge0$.

**Proof / exact derivation:** Rearrange Euclidean division; the numerator grows exponentially while $R_m(e)$ stays in $[0,m)$.

**Source:** [S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §12, p. 8.


## Source-defined mathematical dependencies

1. Primitive integer division supplies complete quotient/residual coordinates and the all-modulus Full Modular Signature. ([S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§2–3, pp. 2–3.)
2. Detection zeros and the bounded all-integer first-owner partition determine least prime factors and precisely identify prime stage labels. ([S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§5–6, pp. 4–5.)
3. Terminal-single-zero detection yields the finite derived prime set and its product yields the primorial. ([S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §8, p. 6.)
4. Factorial resets preserve the supported reverse-coset divisor zeros, while primorial and arbitrary anchors transport phases by exact residue equations. ([S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§7–10, pp. 5–7.)
5. The Unit owner is horizontally unique; factorial pillars and exponent fibers retain additional divisor-power structure as independent typed arithmetic states. ([S01](https://drive.google.com/file/d/1rzV2h7XJKcsZAohcli_rtBvcJNVffyhO/view), §§11–13, p. 8.)

## Continuance

**Completed:** Batch 039 — 1 source PDF, 12 pages, 76 numbered verified records.

**Next manifest assignment:** Batch 040 — `checkpoint_2026-10-05/5UP_Project_Overview_and_Reference_Guide_2026-10-05.pdf`.
