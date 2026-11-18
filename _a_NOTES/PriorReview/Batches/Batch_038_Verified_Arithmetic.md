# Batch 038 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 038  
**Source files:** 1 PDF  
**Catalogued source size:** 321,936 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-038-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [MUR_OMC_Framework_Processions_Uses_Discoveries_2026-10-05.pdf](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view) | `checkpoint_2026-10-05/` | 321,936 | 15 |

## Evidence classes

- **Exact mathematical definition:** explicitly defined source coordinate, predicate, count, or accounting identity.
- **Universal exact arithmetic:** elementary identity valid throughout its stated domain, with an explicit derivation.
- **Universal exact conditional theorem:** a precise implication or equivalence under listed hypotheses.
- **Source-reported formal validation:** the PDF reports a compiled theorem or accepted build/audit; the reported object and scope are preserved.
- **Source-reported finite exact validation:** the PDF records a fixed bounded run or exact reference comparison with its stated finite population.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 18 |
| Universal exact arithmetic | 26 |
| Universal exact conditional theorem | 11 |
| Source-reported formal validation | 3 |
| Source-reported finite exact validation | 6 |
| **Total** | **64** |

## Numbered mathematical records

### MUR midpoint and local obstruction

#### PR-038-001 — Midpoint/reflection coordinate

**Classification:** Exact mathematical definition.

**Statement:** $E=2M$, $L_R=M-R$, $U_R=M+R$.

**Hypotheses:** Integers $M,R$; even target $E=2M$.

**Proof / exact derivation or audit receipt:** The source fixes the midpoint radius as the MUR paired coordinate.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.1, p. 3.

#### PR-038-002 — Reflected endpoint sum

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=2M=E$.

**Hypotheses:** Integers $M,R$ and the midpoint definitions.

**Proof / exact derivation or audit receipt:** $(M-R)+(M+R)=2M$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.1, p. 3.

#### PR-038-003 — Goldbach prime-pair criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $(L_R,U_R)$ represents the even target $E$ as a sum of two primes exactly when $L_R$ and $U_R$ are both prime.

**Hypotheses:** Admissible integer radius $R$ with both endpoints at least $2$.

**Proof / exact derivation or audit receipt:** Use the reflected endpoint sum and the defining property of a Goldbach representation.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.1, p. 3.

#### PR-038-004 — Lower-endpoint modular ray

**Classification:** Universal exact arithmetic.

**Statement:** $q\mid(M-R)\iff R\equiv M\pmod q$.

**Hypotheses:** Integer midpoint and radius; positive integer modulus $q$ (the source uses odd prime $q$).

**Proof / exact derivation or audit receipt:** Reduce the congruence $M-R\equiv0$ modulo $q$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.2, p. 3.

#### PR-038-005 — Upper-endpoint modular ray

**Classification:** Universal exact arithmetic.

**Statement:** $q\mid(M+R)\iff R\equiv-M\pmod q$.

**Hypotheses:** Integer midpoint and radius; positive integer modulus $q$ (the source uses odd prime $q$).

**Proof / exact derivation or audit receipt:** Reduce $M+R\equiv0$ modulo $q$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.2, p. 3.

#### PR-038-006 — Coincident-ray criterion

**Classification:** Universal exact arithmetic.

**Statement:** $M\equiv-M\pmod q\iff q\mid M$.

**Hypotheses:** Odd prime $q$.

**Proof / exact derivation or audit receipt:** The two rays coincide exactly when $q\mid2M$; odd primality gives $q\mid M$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.2, p. 3.

#### PR-038-007 — Distinct local ray count

**Classification:** Exact mathematical definition.

**Statement:** $\nu_q(M)=\begin{cases}1,&q\mid M,\\2,&q\nmid M.\end{cases}$

**Hypotheses:** Odd prime $q$; integer midpoint $M$.

**Proof / exact derivation or audit receipt:** Count the one or two distinct forbidden residue classes $R\equiv\pm M\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.2, p. 3.

#### PR-038-008 — Exact local allowed capacity

**Classification:** Universal exact arithmetic.

**Statement:** $\#\mathrm{Allowed}_q=q-\nu_q(M)=\begin{cases}q-1,&q\mid M,\\q-2,&q\nmid M.\end{cases}$

**Hypotheses:** Odd prime $q$; integer midpoint $M$; residue classes modulo $q$.

**Proof / exact derivation or audit receipt:** Remove the $\nu_q(M)$ distinct forbidden classes from all $q$ residues.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.2, p. 3.

#### PR-038-009 — Finite CRT full-period capacity

**Classification:** Universal exact arithmetic.

**Statement:** $\#\mathrm{Allowed}_Q=\prod_{q\in Q}\bigl(q-\nu_q(M)\bigr)$ in one complete period of length $\prod_{q\in Q}q$.

**Hypotheses:** Finite set $Q$ of distinct odd primes; integer midpoint $M$.

**Proof / exact derivation or audit receipt:** The Chinese remainder theorem bijects global residue classes modulo the product with tuples of local classes; multiply the allowed cardinalities.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.3, p. 4.

#### PR-038-010 — Prime self-zero endpoint exception

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid n$ and $n=q$ imply $n$ is prime; a proper composite-owner certification is $q\mid n$ together with $q^2\le n$.

**Hypotheses:** Prime $q$; positive integer $n$.

**Proof / exact derivation or audit receipt:** If $n=q$, division is a self-zero. If $q\mid n$ and $q^2\le n$, then $n=qk$ with $k\ge q\ge2$, so $n$ is composite.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.4, p. 4.

### Physical survivor telescope

#### PR-038-011 — Prime-stage candidate quantities

**Classification:** Exact mathematical definition.

**Statement:** $S_p$ counts candidates alive before odd-prime stage $p$; $N_p$ counts genuinely new proper hits at that stage; $\nu_p$ counts distinct local paired rays.

**Hypotheses:** Odd prime stage $p$; physical parity-reduced candidate ledger.

**Proof / exact derivation or audit receipt:** Source-defined three stagewise quantities.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.5, p. 4.

#### PR-038-012 — Integer-scaled stage discrepancy

**Classification:** Exact mathematical definition.

**Statement:** $\Delta_p=pN_p-\nu_pS_p$.

**Hypotheses:** Prime stage $p$ with source-defined $S_p$, $N_p$, $\nu_p$.

**Proof / exact derivation or audit receipt:** Source definition of signed physical stage discrepancy.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.5, p. 4.

#### PR-038-013 — Compiled physical telescope statement

**Classification:** Source-reported formal validation.

**Statement:** $|\mathrm{Goldbach}(M)|=A(M)-D(M)$, where $A$ is the physical ideal mass and $D$ is the accumulated signed physical discrepancy.

**Hypotheses:** Source-defined physical ledger and FiberSpace telescope conventions.

**Proof / exact derivation or audit receipt:** The source identifies this identity as the compiled FiberSpace proof spine; detailed definitions and declarations reside in the referenced Lean modules.

**Scope:** Source-reported accepted theorem schema; precise Lean declarations are established by the referenced kernel modules.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.5, p. 4; §7.1, p. 9; §12, p. 13.

#### PR-038-014 — Terminal positivity equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $|\mathrm{Goldbach}(M)|>0\iff D(M)<A(M)$.

**Hypotheses:** The physical telescope $|\mathrm{Goldbach}(M)|=A(M)-D(M)$ in its source-defined domain.

**Proof / exact derivation or audit receipt:** Substitute $A-D$ for the survivor count and rearrange the strict inequality.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.5, p. 4.

#### PR-038-015 — Prefix/tail sufficient capacity condition

**Classification:** Universal exact conditional theorem.

**Statement:** $D(M)\le B_{\mathrm{prefix}}(M,z)+B_{\mathrm{tail}}(M,z)<A(M)\Longrightarrow|\mathrm{Goldbach}(M)|>0$.

**Hypotheses:** A valid upper bound on $D$ supplied by the displayed prefix and tail quantities at cutoff $z$, and the physical telescope.

**Proof / exact derivation or audit receipt:** Transitivity gives $D(M)<A(M)$, then apply the terminal positivity equivalence.

**Scope:** Conditional theorem under an explicitly assumed deterministic upper bound.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §2.6, p. 4; §11, pp. 12–13.

### OMC source/complement domain

#### PR-038-016 — Strict lower-prime source carrier

**Classification:** Exact mathematical definition.

**Statement:** $P_E=\{s\in\mathbb P:3\le s<M\}$ with $E=2M$.

**Hypotheses:** Even integer $E\ge4$, integer midpoint $M=E/2$.

**Proof / exact derivation or audit receipt:** Source-defined strict off-diagonal source set.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1, p. 5.

#### PR-038-017 — Reflected complement

**Classification:** Exact mathematical definition.

**Statement:** $c_E(s)=E-s$.

**Hypotheses:** $s\in P_E$.

**Proof / exact derivation or audit receipt:** Source-defined OMC reflected complement.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1, p. 5.

#### PR-038-018 — Strict source and good cardinalities

**Classification:** Exact mathematical definition.

**Statement:** $K(E)=|P_E|$, $G(E)=\#\{s\in P_E:E-s\in\mathbb P\}$.

**Hypotheses:** Even target $E=2M$ and strict source carrier $P_E$.

**Proof / exact derivation or audit receipt:** Source-defined strict candidate count and prime-complement count.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1, p. 5.

#### PR-038-019 — Strict unsuccessful complement count

**Classification:** Exact mathematical definition.

**Statement:** $U(E)=K(E)-G(E)$.

**Hypotheses:** OMC strict carrier and counts.

**Proof / exact derivation or audit receipt:** Source definition; the carrier is partitioned by prime and composite complements.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1, p. 5.

#### PR-038-020 — Diagonal indicator

**Classification:** Exact mathematical definition.

**Statement:** $D_{\mathrm{diag}}(E)=\mathbf1_{\{M\ \mathrm{prime}\}}$.

**Hypotheses:** Even integer $E=2M$.

**Proof / exact derivation or audit receipt:** The diagonal $M+M=E$ gives a prime pair exactly when $M$ is prime.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1, p. 5.

#### PR-038-021 — Unoriented Goldbach witness count

**Classification:** Universal exact arithmetic.

**Statement:** $W(E)=D_{\mathrm{diag}}(E)+G(E)$.

**Hypotheses:** Strict source carrier $P_E$ with off-diagonal unordered pair convention and separate diagonal indicator.

**Proof / exact derivation or audit receipt:** Each off-diagonal unordered pair has one strict smaller odd-prime source; the diagonal contributes once.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1, p. 5.

#### PR-038-022 — Strict complement bounds

**Classification:** Universal exact arithmetic.

**Statement:** $M<c_E(s)\le E-3$ and $c_E(s)$ is odd.

**Hypotheses:** Even $E=2M$; $s\in P_E$.

**Proof / exact derivation or audit receipt:** Since $3\le s<M$, subtract from $E$; oddness follows because $E$ is even and $s$ is an odd prime.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.1 and §3.4, p. 5.

#### PR-038-023 — Proper prime-divisor owner set

**Classification:** Exact mathematical definition.

**Statement:** $O_E(s)=\{r\in\mathbb P:r^2\le E-s\ \land\ r\mid(E-s)\}$.

**Hypotheses:** $s\in P_E$.

**Proof / exact derivation or audit receipt:** Source-defined square-activated proper modular owner set.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.2, p. 5.

#### PR-038-024 — Reflected modular zero fiber

**Classification:** Universal exact arithmetic.

**Statement:** $r\mid(E-s)\iff s\equiv E\pmod r$.

**Hypotheses:** Integer $E,s$; prime modulus $r$.

**Proof / exact derivation or audit receipt:** Reduce $E-s\equiv0$ modulo $r$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.2, p. 5.

#### PR-038-025 — Owner-set compositeness detection

**Classification:** Universal exact conditional theorem.

**Statement:** $O_E(s)\ne\varnothing\iff E-s\text{ is composite}$.

**Hypotheses:** Even target $E=2M$, $s\in P_E$, so $c=E-s>2$.

**Proof / exact derivation or audit receipt:** If $c$ is composite, its least prime divisor $r$ satisfies $r^2\le c$. Conversely $r\in O_E(s)$ makes $c=rk$ with $k\ge r\ge2$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.2–3.4, p. 5.

#### PR-038-026 — Least-prime-factor first-owner count

**Classification:** Exact mathematical definition.

**Statement:** $H_r(E)=\#\{s\in P_E:E-s\text{ is composite and }\operatorname{lpf}(E-s)=r\}$.

**Hypotheses:** Prime $r$ and even target $E=2M$.

**Proof / exact derivation or audit receipt:** Source-defined disjoint first-owner class.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.3, p. 5.

#### PR-038-027 — Unique first owner for composites

**Classification:** Universal exact arithmetic.

**Statement:** $E-s\text{ composite}\Longrightarrow\operatorname{lpf}(E-s)\in O_E(s)$, and each composite complement belongs to exactly one $H_r$ fiber.

**Hypotheses:** $s\in P_E$.

**Proof / exact derivation or audit receipt:** A composite integer has a unique least prime divisor; its square does not exceed the integer.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.3–3.4, p. 5.

#### PR-038-028 — Exact strict owner partition

**Classification:** Universal exact arithmetic.

**Statement:** $K(E)=G(E)+\sum_{r\in\mathbb P}H_r(E)$.

**Hypotheses:** Even target $E$ and finite strict carrier $P_E$.

**Proof / exact derivation or audit receipt:** Partition the finite source carrier by prime complements and by the unique least prime factor of composite complements.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.3, p. 5; §7.1, p. 9.

#### PR-038-029 — Owner-cutoff survivor count

**Classification:** Exact mathematical definition.

**Statement:** $R_t(E)=K(E)-\sum_{\substack{r\in\mathbb P\\r\le t}}H_r(E)$.

**Hypotheses:** Nonnegative cutoff $t$; even target $E=2M$.

**Proof / exact derivation or audit receipt:** Source-defined tally remaining after the first-owner primes through $t$ have been processed.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.3, p. 5.

#### PR-038-030 — Exact owner-spectrum tail

**Classification:** Universal exact arithmetic.

**Statement:** $R_t(E)=G(E)+\sum_{\substack{r\in\mathbb P\\r>t}}H_r(E)$.

**Hypotheses:** Even target $E$ and cutoff $t$.

**Proof / exact derivation or audit receipt:** Subtract owners at or below $t$ from the disjoint full owner partition.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.3, p. 5.

#### PR-038-031 — Complete least-owner square-root bound

**Classification:** Universal exact arithmetic.

**Statement:** $\operatorname{lpf}(E-s)\le\lfloor\sqrt{E-3}\rfloor$ for every composite $E-s$ with $s\in P_E$.

**Hypotheses:** Even target $E$; strict source prime $s$; composite complement.

**Proof / exact derivation or audit receipt:** The least prime factor $r$ of composite $c$ satisfies $r^2\le c\le E-3$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.4, p. 5.

#### PR-038-032 — Complete exact OMC cutoff

**Classification:** Universal exact arithmetic.

**Statement:** $R_{\lfloor\sqrt{E-3}\rfloor}(E)=G(E)$.

**Hypotheses:** Even target $E$ and source-defined strict carrier.

**Proof / exact derivation or audit receipt:** All composite complements have first-owner primes no greater than the square-root bound; the owner tail is empty.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.3–3.4, p. 5.

#### PR-038-033 — Strict orientation bijection

**Classification:** Universal exact arithmetic.

**Statement:** $G_{\mathrm{complement}}(E)=G_{\mathrm{outer}}(E)=G(E)$.

**Hypotheses:** Fixed even $E$ and strict off-diagonal source-prime convention.

**Proof / exact derivation or audit receipt:** Reflection $s\mapsto E-s$ bijects the strict lower-prime/prime-complement pairs with their outer endpoints, preserving each unordered pair once.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.5, p. 6.

#### PR-038-034 — Coalesced owner prime-source rule

**Classification:** Universal exact conditional theorem.

**Statement:** $r\mid E\ \land\ r\mid(E-s)\Longrightarrow s=r$.

**Hypotheses:** Prime $r$ and source prime $s\in P_E$.

**Proof / exact derivation or audit receipt:** Subtract the two divisibilities to obtain $r\mid s$; primality of $s$ yields $s=r$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.6, p. 6.

#### PR-038-035 — One-layer coalesced zero-fiber capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{s\in P_E:s\equiv E\pmod r\}\le1$ whenever $r\mid E$.

**Hypotheses:** Prime $r$ dividing the even target $E$.

**Proof / exact derivation or audit receipt:** Every member of the zero fiber must equal $r$ by the coalesced owner rule.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.6, p. 6.

### Multiplicity and inclusion–exclusion

#### PR-038-036 — Proper-incidence multiplicity

**Classification:** Exact mathematical definition.

**Statement:** $m(s)=|O_E(s)|$, and $H_m^{\mathrm{mult}}(E)=\#\{s\in P_E:m(s)=m\}$ for $m\ge1$.

**Hypotheses:** Finite strict source carrier and square-activated proper divisor owner sets.

**Proof / exact derivation or audit receipt:** Source multiplicity concept formalized with the owner set defined in §3.2.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.7, p. 6.

#### PR-038-037 — Incidence-binomial moments

**Classification:** Exact mathematical definition.

**Statement:** $S_j(E)=\sum_{s\in P_E}\binom{m(s)}j$, with $S_0(E)=K(E)$.

**Hypotheses:** Finite source carrier, integer $j\ge0$, and conventional $\binom m j=0$ for $j>m$.

**Proof / exact derivation or audit receipt:** Each $S_j$ counts the total number of $j$-fold owner-incidence subsets, equivalently the order-$j$ inclusion–exclusion moment.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.7, p. 6.

#### PR-038-038 — Exact odd-order Bonferroni remainder

**Classification:** Universal exact arithmetic.

**Statement:** $G(E)=\displaystyle\sum_{j=0}^{t}(-1)^jS_j(E)+\sum_{m\ge1}H_m^{\mathrm{mult}}(E)\binom{m-1}{t}$ for every odd $t\ge1$.

**Hypotheses:** Square-activated proper-owner incidence as defined above; odd integer $t\ge1$.

**Proof / exact derivation or audit receipt:** For $m=0$ (prime complement), the partial alternating sum is $1$. For $m\ge1$, $\sum_{j=0}^{t}(-1)^j\binom mj=(-1)^t\binom{m-1}t=-\binom{m-1}t$. Group by multiplicity.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.7, p. 6.

#### PR-038-039 — Odd-order inclusion–exclusion lower bound

**Classification:** Universal exact conditional theorem.

**Statement:** $\displaystyle\sum_{j=0}^{t}(-1)^jS_j(E)\le G(E)$ for odd $t\ge1$.

**Hypotheses:** Same finite owner-incidence system and odd order $t$.

**Proof / exact derivation or audit receipt:** The exact remainder $\sum_{m\ge1}H_m^{\mathrm{mult}}\binom{m-1}t$ is nonnegative.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §3.7, p. 6.

### MUR / OMC coordinate bridges

#### PR-038-040 — Strict source to radius bridge

**Classification:** Universal exact arithmetic.

**Statement:** $s=M-R\Longrightarrow E-s=M+R=U_R$.

**Hypotheses:** Even $E=2M$; strict source $s<M$ and $R=M-s$.

**Proof / exact derivation or audit receipt:** Substitute $s=M-R$ into $E-s=2M-(M-R)$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §4, pp. 6–7.

#### PR-038-041 — Source-reflection modular bridge

**Classification:** Universal exact arithmetic.

**Statement:** $s\equiv E\pmod q\iff R\equiv -M\pmod q$ for $s=M-R$ and $E=2M$.

**Hypotheses:** Integer $M,R$ and prime $q$.

**Proof / exact derivation or audit receipt:** Replace $s$ by $M-R$ and $E$ by $2M$, then rearrange.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §4, pp. 6–7.

#### PR-038-042 — Exact proper zero-fiber coverage criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $G(E)=0\iff P_E=\bigcup_{r\in\mathbb P}B_{E,r}^{\mathrm{proper}}$, with $B_{E,r}^{\mathrm{proper}}=\{s\in P_E:r\mid(E-s),\ r^2\le E-s\}$.

**Hypotheses:** Fixed even target $E$; strict off-diagonal source domain.

**Proof / exact derivation or audit receipt:** The proper owner set is nonempty exactly when the reflected complement is composite, giving a set cover precisely when every strict complement is composite.

**Scope:** Criterion for the strict off-diagonal source subset.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §4.2, p. 7; §3.2, p. 5.

#### PR-038-043 — Disjoint first-owner decomposition of the source carrier

**Classification:** Universal exact arithmetic.

**Statement:** $P_E=\{s\in P_E:E-s\text{ prime}\}\;\dot\cup\;\bigsqcup_{r\in\mathbb P}\{s\in P_E:\operatorname{lpf}(E-s)=r,\ E-s\text{ composite}\}$.

**Hypotheses:** Even $E=2M$ and strict source carrier.

**Proof / exact derivation or audit receipt:** Use the prime/composite dichotomy on $E-s>2$ and uniqueness of the least prime factor.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §4.2, p. 7; §3.3, p. 5.

### Paired-owner affine and periodic arithmetic

#### PR-038-044 — Paired first-owner cofactor equation

**Classification:** Exact mathematical definition.

**Statement:** $qa+sb=E$ for left/right endpoints $qa$ and $sb$.

**Hypotheses:** Odd prime owners $q,s$; positive integer cofactors $a,b$; paired endpoint sum $E$.

**Proof / exact derivation or audit receipt:** Substitution in $L+U=E$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §8.1, p. 10.

#### PR-038-045 — Complete distinct-owner integer rail

**Classification:** Universal exact arithmetic.

**Statement:** $a=a_0+st$, $b=b_0-qt$ for $t\in\mathbb Z$, where $qa_0+sb_0=E$.

**Hypotheses:** Distinct primes $q\ne s$, so $\gcd(q,s)=1$, and any one integer solution $(a_0,b_0)$.

**Proof / exact derivation or audit receipt:** The displayed family preserves $qa+sb$. Conversely $q(a-a_0)=-s(b-b_0)$ and coprimality forces $a-a_0=st$, $b-b_0=-qt$ for some integer $t$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §8.1, p. 10.

#### PR-038-046 — Integer solutions for the distinct-owner equation

**Classification:** Universal exact conditional theorem.

**Statement:** $qa+sb=E$ has an integer solution for every integer $E$ whenever $q,s$ are distinct primes.

**Hypotheses:** Distinct primes $q,s$.

**Proof / exact derivation or audit receipt:** Bézout gives integers $u,v$ with $qu+sv=1$; $(a,b)=(uE,vE)$ solves the equation.

**Scope:** Unrestricted integer solutions; physical cofactor constraints select a finite subinterval.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §8.1, p. 10.

#### PR-038-047 — Same-owner compatibility and rail

**Classification:** Universal exact conditional theorem.

**Statement:** $q(a+b)=E$ is integer-solvable exactly when $q\mid E$; in that case $a+b=E/q$ and $a=a_0+t$, $b=b_0-t$.

**Hypotheses:** Prime $q$ used as owner of both endpoints; integer cofactors.

**Proof / exact derivation or audit receipt:** Factor $q$ out of the paired equation; solve the resulting fixed-sum equation in integers.

**Scope:** Exact separate same-owner algebraic branch.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §8.3, p. 11; §8.1, p. 10.

#### PR-038-048 — Support-preserving modular anchor

**Classification:** Exact mathematical definition.

**Statement:** $W=P\#$ and $B=\Gamma W$, with $\Gamma$ $P$-smooth.

**Hypotheses:** Support ceiling prime $P$ and positive $P$-smooth integer $\Gamma$.

**Proof / exact derivation or audit receipt:** Source-defined WaveSet/Lighthouse anchor.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §9.1, p. 11.

#### PR-038-049 — External-prime translation congruence

**Classification:** Universal exact arithmetic.

**Statement:** $q\mid(x+jB)\iff j\equiv-xB^{-1}\pmod q$.

**Hypotheses:** Prime $q>P$ and $B=\Gamma P\#$ with $\Gamma$ $P$-smooth, so $q\nmid B$; integer base point $x$.

**Proof / exact derivation or audit receipt:** Since $B$ is invertible modulo $q$, multiply $x+jB\equiv0$ by $B^{-1}$; a unique phase modulo $q$ results.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §9.1, p. 11.

#### PR-038-050 — Inherited/frontier owner partition

**Classification:** Exact mathematical definition.

**Statement:** $T_j=T_j^{\mathrm{inherited}}+T_j^{\mathrm{frontier}}$.

**Hypotheses:** Successive WaveSet owner populations partitioned according to whether their prime squares were active before the stage or first enter in the current stage.

**Proof / exact derivation or audit receipt:** Source-defined disjoint owner activation partition; take cardinalities or aggregate masses.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §9.3, p. 11.

#### PR-038-051 — Exact neighboring square-root frontier width

**Classification:** Universal exact arithmetic.

**Statement:** $\sqrt{(j+1)A}-\sqrt{jA}=\dfrac{\sqrt A}{\sqrt{j+1}+\sqrt j}$.

**Hypotheses:** Real $A>0$ and integer $j\ge0$.

**Proof / exact derivation or audit receipt:** Factor out $\sqrt A$ and rationalize $\sqrt{j+1}-\sqrt j$ by its conjugate.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §9.3, p. 11.

#### PR-038-052 — Exact periodic PrefixMask interval count

**Classification:** Universal exact arithmetic.

**Statement:** $C(K)=\bigl\lfloor K/L\bigr\rfloor C(L)+C(K\bmod L)$ for a period-$L$ indicator counted over positions $0\le n<K$.

**Hypotheses:** Positive integer period $L$; integer $K\ge0$; function $f:\mathbb Z\to\{0,1\}$ with $f(n+L)=f(n)$ and $C(K)=\sum_{0\le n<K}f(n)$.

**Proof / exact derivation or audit receipt:** Divide $K$ into $\lfloor K/L\rfloor$ full periods and the final residual prefix; periodicity gives identical full-period counts.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §14, p. 14; §8.2, p. 11.

#### PR-038-053 — Twin-plus-two affine channel

**Classification:** Exact mathematical definition.

**Statement:** $n=jB+r$, $n+2=jB+r+2$.

**Hypotheses:** Integer $j,r,B$.

**Proof / exact derivation or audit receipt:** Source-fixed separation-two representation.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §5, p. 8.

#### PR-038-054 — Generic local singular-series factor identity

**Classification:** Universal exact arithmetic.

**Statement:** $\dfrac{1-2/q}{(1-1/q)^2}=\dfrac{q(q-2)}{(q-1)^2}=1-\dfrac1{(q-1)^2}$.

**Hypotheses:** Odd prime $q>2$ with two distinct forbidden local residue classes.

**Proof / exact derivation or audit receipt:** Clear denominators and use $(q-1)^2-1=q(q-2)$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.4, p. 10.

#### PR-038-055 — Coalesced local normalized factor

**Classification:** Universal exact arithmetic.

**Statement:** $\dfrac{1-1/q}{(1-1/q)^2}=\dfrac q{q-1}$.

**Hypotheses:** Odd prime $q>2$ with one forbidden local class ($q\mid M$).

**Proof / exact derivation or audit receipt:** Cancel the numerator/denominator factor $1-1/q$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.4, p. 10.

#### PR-038-056 — Coalesced/generic local-factor correction

**Classification:** Universal exact arithmetic.

**Statement:** $\displaystyle\frac{q/(q-1)}{q(q-2)/(q-1)^2}=\frac{q-1}{q-2}$.

**Hypotheses:** Odd prime $q>2$; generic and coalesced normalized local factors.

**Proof / exact derivation or audit receipt:** Divide the coalesced normalized factor by the two-ray generic factor.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.4, p. 10.

### Finite computational and kernel receipts

#### PR-038-057 — 5UP 11D bounded Goldbach audit

**Classification:** Source-reported finite exact validation.

**Statement:** The source reports checking every even target $4\le E\le10{,}000{,}000$, with zero counterexamples in that tested set.

**Hypotheses:** Even targets in the stated inclusive finite interval.

**Proof / exact derivation or audit receipt:** Source-reported finite exhaustive run; a separate archived run/audit is the provenance for execution-level validation.

**Scope:** Bounded checked interval and reported result.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9.

#### PR-038-058 — Complementary outer-shell target stress

**Classification:** Source-reported finite exact validation.

**Statement:** The source reports 51 selected targets up to $10^{10}$; each recorded target bound closed under the tested adaptive expansion.

**Hypotheses:** The 51 tested targets and test settings referred to by the source.

**Proof / exact derivation or audit receipt:** Source-reported finite target stress audit.

**Scope:** 51 source-selected targets.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9.

#### PR-038-059 — OMC full-owner spectrum audit

**Classification:** Source-reported finite exact validation.

**Statement:** The source reports 1,056 distinct exact targets, 308 selected candidates, and 1,232 candidate-control comparisons; the complete cutoff satisfied $R_{601}=G$ for each evaluated target.

**Hypotheses:** Evaluated target set and cutoff $t=601$ in the archived OMC experiment.

**Proof / exact derivation or audit receipt:** Source-reported exact finite comparisons and full-owner ledger completion.

**Scope:** 1,056 source-evaluated targets; comparison counts as stated.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9.

#### PR-038-060 — Paired-owner million-target domain count

**Classification:** Source-reported finite exact validation.

**Statement:** For $E=1{,}000{,}000$, the source reports 249,999 physical rows, $PP=5{,}402$, and $SS=176{,}904$, with zero reconstruction mismatches.

**Hypotheses:** Fixed target $E=1{,}000{,}000$ and the source audit’s physical row and PP/SS conventions.

**Proof / exact derivation or audit receipt:** Source-reported paired-owner reconstruction receipt; category labels retained exactly.

**Scope:** Single target $E=1{,}000{,}000$.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9.

#### PR-038-061 — V3 paired-owner wheel family agreement

**Classification:** Source-reported finite exact validation.

**Statement:** All 5,472 reported nonempty owner-pair families were reconstructed using wheels $210$, $2310$, and $30030$, with zero reported failures.

**Hypotheses:** Owner-pair families in the archived PairedOwner V3 fixed-target test.

**Proof / exact derivation or audit receipt:** Source-reported exhaustive agreement on the enumerated family population.

**Scope:** 5,472 reported families.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9; §8.2, p. 11.

#### PR-038-062 — V3 wheel prefilter measured removal

**Classification:** Source-reported finite exact validation.

**Statement:** At $E=1{,}000{,}000$, the source reports that wheel $30030$ removed approximately 80% of raw affine cells before residual filtering while preserving exact final reconstruction.

**Hypotheses:** Fixed V3 audit and its counted affine cell population.

**Proof / exact derivation or audit receipt:** Source-reported finite performance and exact reconstruction comparison.

**Scope:** Fixed V3 audit; percentage explicitly approximate.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §8.2, p. 11.

#### PR-038-063 — PairedDomain accepted build audit

**Classification:** Source-reported formal validation.

**Statement:** The source reports a successful PairedDomain build with 304 expected axiom reports.

**Hypotheses:** PairedDomain kernel package and audited build in the project checkpoint.

**Proof / exact derivation or audit receipt:** Source-reported build/axiom-audit receipt.

**Scope:** Named kernel package and reported audit population.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9; §12, p. 13.

#### PR-038-064 — PairedOwner CP2a accepted build audit

**Classification:** Source-reported formal validation.

**Statement:** The source reports a successful later PairedOwner CP2a build with 396 expected axiom reports.

**Hypotheses:** PairedOwner CP2a kernel package and its audited build.

**Proof / exact derivation or audit receipt:** Source-reported build/axiom-audit receipt.

**Scope:** Named kernel package and reported audit population.

**Source:** [S01](https://drive.google.com/file/d/1aIW1oJoCLryZFxWH3BrW6Q5QClDmonWD/view), §7.2, p. 9; §12, p. 13.

## Source review custody

**Assigned sources reviewed:** 1 of 1.  
**Verified mathematical and source-reported bounded records:** 64.  
**Evidence class counts:** Exact mathematical definition: 18; Universal exact arithmetic: 26; Universal exact conditional theorem: 11; Source-reported formal validation: 3; Source-reported finite exact validation: 6.  
**Source page range:** pp. 1–15; mathematical extraction principally pp. 3–11 and 14, with finite-audit receipts on p. 9.  
**Next manifest unit:** Batch 039 — `5iBER_Space_Expansion_Modular_Signatures_Anchors_Prime_Derivation_2026-10-05.pdf`.
