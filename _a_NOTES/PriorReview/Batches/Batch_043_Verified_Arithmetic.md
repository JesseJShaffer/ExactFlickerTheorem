# Batch 043 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 043  
**Source files:** 1 PDF  
**Catalogued source size:** 225,365 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-043-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_Langlands_Local_Global_Bridge_Research_Note_2026-10-05.pdf](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view) | `checkpoint_2026-10-05/` | 225,365 | 11 |

## Evidence classes

- **Exact mathematical definition:** an explicitly sourced arithmetic state, finite group, mask, local factor, or operator.
- **Universal exact arithmetic:** an integer identity following directly from the definitions.
- **Universal exact conditional theorem:** an algebraic equality, CRT theorem, group action identity, or finite Fourier theorem with its operative assumptions and an elementary derivation.

This source develops finite algebraic and spectral identities as a mathematical research note. Its Lean module names and higher-representation-theory tests are proposed work. The mathematical register records the exact finite identities with their source scope.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 27 |
| Universal exact arithmetic | 3 |
| Universal exact conditional theorem | 44 |
| **Total** | **74** |

## Numbered mathematical records


### Twin +2 phases, CRT capacity, and normalized local factors

#### PR-043-001 — Translated Twin +2 channel

**Classification:** Exact mathematical definition.

**Statement:** For integer multiplier $j$, anchor $B$ and offset $r$, define $L_j=jB+r$ and $U_j=jB+r+2$.

**Hypotheses / audit scope:** Integral $j,B,r$; positive endpoints in arithmetic applications.

**Derivation / source evidence:** These are the two endpoints of the fixed-separation channel.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-002 — Twin channel separation

**Classification:** Universal exact arithmetic.

**Statement:** $U_j-L_j=2$.

**Hypotheses / audit scope:** Integral $j,B,r$.

**Derivation / source evidence:** $(jB+r+2)-(jB+r)=2$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-003 — External odd-prime condition

**Classification:** Exact mathematical definition.

**Statement:** An external prime $q$ for this channel is an odd prime satisfying $\gcd(B,q)=1$.

**Hypotheses / audit scope:** Prime $q\ge3$; integral anchor $B$.

**Derivation / source evidence:** The invertible-anchor condition gives a unique residue $B^{-1}\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-004 — Twin lower forbidden multiplier phase

**Classification:** Exact mathematical definition.

**Statement:** $a_q\equiv-rB^{-1}\pmod q$.

**Hypotheses / audit scope:** $q\ge3$ prime and $\gcd(B,q)=1$.

**Derivation / source evidence:** This is the lower-endpoint divisor phase in the note.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-005 — Twin upper forbidden multiplier phase

**Classification:** Exact mathematical definition.

**Statement:** $b_q\equiv-(r+2)B^{-1}\pmod q$.

**Hypotheses / audit scope:** $q\ge3$ prime and $\gcd(B,q)=1$.

**Derivation / source evidence:** This is the upper-endpoint divisor phase in the note.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-006 — Lower endpoint divisibility phase

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jB+r)\iff j\equiv a_q\pmod q$.

**Hypotheses / audit scope:** $q\ge3$ prime and $\gcd(B,q)=1$.

**Derivation / source evidence:** Multiply $jB\equiv-r\pmod q$ by $B^{-1}$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-007 — Upper endpoint divisibility phase

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jB+r+2)\iff j\equiv b_q\pmod q$.

**Hypotheses / audit scope:** $q\ge3$ prime and $\gcd(B,q)=1$.

**Derivation / source evidence:** Multiply $jB\equiv-(r+2)\pmod q$ by $B^{-1}$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-008 — Distinctness of Twin forbidden phases

**Classification:** Universal exact conditional theorem.

**Statement:** $a_q\not\equiv b_q\pmod q$.

**Hypotheses / audit scope:** $q\ge3$ prime and $\gcd(B,q)=1$.

**Derivation / source evidence:** $b_q-a_q\equiv-2B^{-1}\not\equiv0\pmod q$ because $q$ is odd.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-009 — Twin local allowed capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\operatorname{Allowed}^{(+2)}_q=q-2$.

**Hypotheses / audit scope:** $q\ge3$ prime and $\gcd(B,q)=1$.

**Derivation / source evidence:** Two distinct residue classes are removed from the $q$ multiplier classes.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-010 — Finite Twin support period

**Classification:** Exact mathematical definition.

**Statement:** For a finite set $Q$ of distinct external odd primes, set $L_Q=\prod_{q\in Q}q$.

**Hypotheses / audit scope:** Finite $Q$ with all $\gcd(B,q)=1$.

**Derivation / source evidence:** The pairwise-coprime prime moduli yield one full CRT period.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-011 — Finite Twin CRT capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\operatorname{Allowed}^{(+2)}_Q=\prod_{q\in Q}(q-2)$ over a complete period $L_Q$.

**Hypotheses / audit scope:** Finite set $Q$ of distinct odd primes with $\gcd(B,q)=1$ for every $q$.

**Derivation / source evidence:** CRT bijects a global multiplier class with its local classes; multiply each local allowed count.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-012 — Finite Twin survival density

**Classification:** Universal exact conditional theorem.

**Statement:** $\delta_Q^{(+2)}=\frac{\#\operatorname{Allowed}^{(+2)}_Q}{L_Q}=\prod_{q\in Q}\left(1-\frac2q\right)$.

**Hypotheses / audit scope:** Finite $Q$ as above.

**Derivation / source evidence:** Divide $\prod(q-2)$ by $\prod q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-013 — Normalized Twin local factor

**Classification:** Exact mathematical definition.

**Statement:** $\beta_q^{(2)}:=\dfrac{1-2/q}{(1-1/q)^2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** Normalization compares the two-endpoint allowed density to two one-endpoint reference factors.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-014 — Rational formula for Twin local factor

**Classification:** Universal exact conditional theorem.

**Statement:** $\beta_q^{(2)}=\dfrac{q(q-2)}{(q-1)^2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** $(1-2/q)/(1-1/q)^2=((q-2)/q)/((q-1)^2/q^2)$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-015 — Difference-from-one Twin factor

**Classification:** Universal exact conditional theorem.

**Statement:** $\beta_q^{(2)}=1-\dfrac{1}{(q-1)^2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** $q(q-2)=(q-1)^2-1$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-016 — Finite normalized Twin product identity

**Classification:** Universal exact conditional theorem.

**Statement:** $\prod_{q\in Q}\beta_q^{(2)}=\prod_{q\in Q}\left(1-\frac{1}{(q-1)^2}\right)$.

**Hypotheses / audit scope:** Finite set $Q$ of distinct odd primes.

**Derivation / source evidence:** Apply the single-prime rational identity at every element of the finite product.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.


### Goldbach/MUR obstruction classes and class-collapse correction

#### PR-043-017 — Goldbach reflected candidate

**Classification:** Exact mathematical definition.

**Statement:** For an even target $E$ and candidate $x$, the complementary endpoint is $E-x$.

**Hypotheses / audit scope:** Even integer $E$; integral $x$.

**Derivation / source evidence:** The two endpoints sum to the fixed even target.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-018 — Complement reflection sum

**Classification:** Universal exact arithmetic.

**Statement:** $x+(E-x)=E$.

**Hypotheses / audit scope:** Integers $E,x$.

**Derivation / source evidence:** Direct cancellation.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-019 — Goldbach/MUR local obstruction set

**Classification:** Exact mathematical definition.

**Statement:** $F_{q,E}:=\{0,E\bmod q\}\subseteq\mathbb Z/q\mathbb Z$.

**Hypotheses / audit scope:** Prime $q\ge3$; even target $E$.

**Derivation / source evidence:** These are the two endpoint zero phases on the source candidate coordinate.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-020 — Complement endpoint residue criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(E-x)\iff x\equiv E\pmod q$.

**Hypotheses / audit scope:** Prime $q\ge3$ and integers $E,x$.

**Derivation / source evidence:** Rearrange $E-x\equiv0\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-021 — Goldbach local phase collision

**Classification:** Universal exact conditional theorem.

**Statement:** $0\equiv E\pmod q\iff q\mid E$.

**Hypotheses / audit scope:** Prime $q\ge3$; integer $E$.

**Derivation / source evidence:** Congruence to zero is divisibility by $q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-022 — Goldbach local forbidden-class multiplicity

**Classification:** Exact mathematical definition.

**Statement:** $\nu_q(E):=\begin{cases}1,&q\mid E,\\2,&q\nmid E.\end{cases}$

**Hypotheses / audit scope:** Odd prime $q\ge3$; integer $E$.

**Derivation / source evidence:** Counts distinct classes in $F_{q,E}$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-023 — Goldbach local allowed capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\operatorname{Allowed}_q(E)=q-\nu_q(E)$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** Remove the $
u_q(E)$ distinct forbidden classes from the $q$ residue classes.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-024 — Normalized Goldbach/MUR factor

**Classification:** Exact mathematical definition.

**Statement:** $\beta_q(E):=\dfrac{1-\nu_q(E)/q}{(1-1/q)^2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$; even target $E$.

**Derivation / source evidence:** This is the normalized local two-endpoint capacity.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-025 — Non-collapsed Goldbach local factor

**Classification:** Universal exact conditional theorem.

**Statement:** $\beta_q(E)=\dfrac{q(q-2)}{(q-1)^2}$ when $q\nmid E$.

**Hypotheses / audit scope:** Odd prime $q\ge3$ with $q\nmid E$.

**Derivation / source evidence:** Substitute $
u_q(E)=2$ into the defining rational expression.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-026 — Collapsed Goldbach local factor

**Classification:** Universal exact conditional theorem.

**Statement:** $\beta_q(E)=\dfrac{q}{q-1}$ when $q\mid E$.

**Hypotheses / audit scope:** Odd prime $q\ge3$ with $q\mid E$.

**Derivation / source evidence:** For $\nu_q(E)=1$, $(1-1/q)/(1-1/q)^2=1/(1-1/q)$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-027 — Goldbach class-collapse correction ratio

**Classification:** Universal exact conditional theorem.

**Statement:** $\dfrac{q/(q-1)}{q(q-2)/(q-1)^2}=\dfrac{q-1}{q-2}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** Cancel $q$ and simplify the ratio of the one-forbidden and two-forbidden factors.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-028 — Finite Goldbach CRT capacity

**Classification:** Universal exact conditional theorem.

**Statement:** For finite distinct odd-prime support $Q$, $\#\operatorname{Allowed}_Q(E)=\prod_{q\in Q}(q-\nu_q(E))$ modulo $L_Q$.

**Hypotheses / audit scope:** Finite $Q$ of distinct odd primes; even $E$; allowed means avoiding $0,E$ modulo every $q$.

**Derivation / source evidence:** CRT identifies allowed global classes with tuples of independent allowed local classes.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 3.

#### PR-043-029 — Finite Goldbach density

**Classification:** Universal exact conditional theorem.

**Statement:** $\delta_Q(E)=\prod_{q\in Q}(1-\nu_q(E)/q)$.

**Hypotheses / audit scope:** Finite $Q$ of distinct odd primes.

**Derivation / source evidence:** Divide the finite CRT capacity by $L_Q=\prod_{q\in Q}q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-030 — Midpoint/target divisibility coincidence

**Classification:** Universal exact conditional theorem.

**Statement:** If $E=2M$ and $q$ is odd, then $q\mid E\iff q\mid M$.

**Hypotheses / audit scope:** Odd prime $q$, integer $M$.

**Derivation / source evidence:** Since $\gcd(q,2)=1$, $q\mid 2M$ is equivalent to $q\mid M$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.

#### PR-043-031 — Shared generic normalized two-class factor

**Classification:** Universal exact conditional theorem.

**Statement:** For any odd prime $q\nmid E$, $\beta_q(E)=\beta_q^{(2)}$.

**Hypotheses / audit scope:** Odd prime $q\ge3$, even $E$, $q\nmid E$.

**Derivation / source evidence:** Both expressions equal $q(q-2)/(q-1)^2$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 4.


### Prime-power compatibility, p-adic depth, and CRT state

#### PR-043-032 — Compatible modular-residue family

**Classification:** Exact mathematical definition.

**Statement:** A residue family $(r_n\bmod n)_{n\ge1}$ is compatible when $m\mid n$ implies $r_n\equiv r_m\pmod m$.

**Hypotheses / audit scope:** Positive moduli $m,n$.

**Derivation / source evidence:** This is the coherence condition in the inverse-limit formulation of profinite integers.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-033 — Profinite integer completion

**Classification:** Exact mathematical definition.

**Statement:** $\widehat{\mathbb Z}:=\varprojlim_{n\ge1}\mathbb Z/n\mathbb Z$.

**Hypotheses / audit scope:** Finite quotient rings with natural reduction maps.

**Derivation / source evidence:** Source states the standard inverse-limit description.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-034 — Prime-power product presentation

**Classification:** Universal exact conditional theorem.

**Statement:** $\widehat{\mathbb Z}\cong\prod_{p\ \mathrm{prime}}\mathbb Z_p$.

**Hypotheses / audit scope:** Compatible quotient inverse system; natural prime-power transition maps.

**Derivation / source evidence:** Finite CRT separates coprime prime powers; passage to compatible inverse limits yields the prime-indexed product.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-035 — Prime-power modular fiber

**Classification:** Exact mathematical definition.

**Statement:** For prime $p$ and $k\ge1$, record $X\bmod p^k$.

**Hypotheses / audit scope:** Integer $X$, prime $p$, positive integer $k$.

**Derivation / source evidence:** This is the local finite-level fiber in the source.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-036 — Prime-power residue reduction compatibility

**Classification:** Universal exact conditional theorem.

**Statement:** $(X\bmod p^{k+1})\bmod p^k=X\bmod p^k$.

**Hypotheses / audit scope:** Integer $X$, prime $p$, $k\ge1$.

**Derivation / source evidence:** Reduction modulo $p^k$ respects the divisibility $p^k\mid p^{k+1}$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-037 — Anchor p-adic depth

**Classification:** Exact mathematical definition.

**Statement:** For positive integer anchor $A$, define $v_p(A)=\max\{k\ge0:p^k\mid A\}$.

**Hypotheses / audit scope:** Prime $p$ and integer $A\ge1$.

**Derivation / source evidence:** The source identifies anchor synchronization depth with the $p$-adic valuation.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-038 — Primorial depth one

**Classification:** Universal exact conditional theorem.

**Statement:** For $W=\prod_{p\in Q}p$ with distinct primes $Q$, $v_p(W)=1$ for every $p\in Q$.

**Hypotheses / audit scope:** Finite set $Q$ of distinct primes.

**Derivation / source evidence:** Each included prime occurs exactly once in the squarefree prime product.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-039 — Factorial anchor prime-power synchronization

**Classification:** Universal exact conditional theorem.

**Statement:** For every prime $p$ and $k\ge1$ with $p^k\mid n!$, one has $n!\equiv0\pmod{p^k}$.

**Hypotheses / audit scope:** Positive integer $n$, prime $p$, $k\ge1$.

**Derivation / source evidence:** Immediate from divisibility; the depth of synchronized prime-power fibers is $v_p(n!)$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 5.

#### PR-043-040 — Finite CRT local residue reconstruction

**Classification:** Universal exact conditional theorem.

**Statement:** For distinct primes $q\in Q$, $(x\bmod q)_{q\in Q}$ uniquely determines $x\bmod L_Q$.

**Hypotheses / audit scope:** Finite distinct-prime set $Q$, $L_Q=\prod_{q\in Q}q$.

**Derivation / source evidence:** The CRT isomorphism identifies the product of local residue rings with the full-period quotient ring.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.


### Finite characters, WaveSet translation, and exact Fourier coefficients

#### PR-043-041 — Local finite mask

**Classification:** Exact mathematical definition.

**Statement:** For prime $q$, a local allowed-phase mask is $f_q:\mathbb Z/q\mathbb Z\to\{0,1\}$.

**Hypotheses / audit scope:** Prime $q$ and a declared finite obstruction set.

**Derivation / source evidence:** Mask value one denotes an allowed residue phase.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-042 — Two-phase Twin mask

**Classification:** Exact mathematical definition.

**Statement:** For distinct forbidden phases $a_q,b_q\pmod q$, $f_q(j)=1-\mathbf1_{j=a_q}-\mathbf1_{j=b_q}$.

**Hypotheses / audit scope:** Odd external prime $q\ge3$ and distinct $a_q,b_q$.

**Derivation / source evidence:** This encodes the two excluded multiplier classes from the Twin channel.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-043 — Local mask population

**Classification:** Universal exact conditional theorem.

**Statement:** $\sum_{j\in\mathbb Z/q\mathbb Z}f_q(j)=q-2$.

**Hypotheses / audit scope:** Prime $q\ge3$ and distinct forbidden classes $a_q,b_q$.

**Derivation / source evidence:** The indicator mask is one at precisely the $q-2$ allowed classes.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-044 — Additive character on a prime residue ring

**Classification:** Exact mathematical definition.

**Statement:** $\chi_k(j):=e^{2\pi i kj/q}$ for $k,j\in\mathbb Z/q\mathbb Z$.

**Hypotheses / audit scope:** Prime $q$.

**Derivation / source evidence:** The note uses these additive characters to diagonalize cyclic translation.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-045 — Additive character homomorphism

**Classification:** Universal exact conditional theorem.

**Statement:** $\chi_k(j+a)=\chi_k(j)\chi_k(a)$.

**Hypotheses / audit scope:** Prime $q$ and residue classes $k,j,a$.

**Derivation / source evidence:** The exponential of the sum $k(j+a)$ factors into a product of exponentials.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-046 — Character translation eigenlaw

**Classification:** Universal exact conditional theorem.

**Statement:** For $(\tau_a f)(j)=f(j+a)$, $\widehat{\tau_a f}(k)=\chi_k(a)\widehat f(k)$ under the Fourier sign convention below.

**Hypotheses / audit scope:** Finite cyclic group $\mathbb Z/q\mathbb Z$; $f$ complex valued.

**Derivation / source evidence:** Substitute $u=j+a$ in $\sum_j f(j+a)e^{-2\pi i kj/q}$; the factor is $e^{2\pi i ka/q}$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-047 — Nontrivial character cancellation

**Classification:** Universal exact conditional theorem.

**Statement:** $\sum_{j\bmod q}e^{-2\pi i kj/q}=0$ for $k\not\equiv0\pmod q$.

**Hypotheses / audit scope:** Prime $q$ and nonzero $k\bmod q$.

**Derivation / source evidence:** This is a finite geometric series in a nontrivial $q$th root of unity.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-048 — Unnormalized cyclic Fourier coefficient

**Classification:** Exact mathematical definition.

**Statement:** $\widehat f_q(k):=\sum_{j\bmod q}f_q(j)e^{-2\pi i kj/q}$.

**Hypotheses / audit scope:** Complex function on $\mathbb Z/q\mathbb Z$.

**Derivation / source evidence:** The chosen sign convention is the one matching the forbidden-phase coefficient displayed in the source.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-049 — Two-phase zero Fourier coefficient

**Classification:** Universal exact conditional theorem.

**Statement:** $\widehat f_q(0)=q-2$.

**Hypotheses / audit scope:** Odd external prime $q$ with distinct forbidden phases.

**Derivation / source evidence:** At zero frequency every exponential equals one, so the coefficient equals the mask population.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-050 — Two-phase nontrivial Fourier coefficient

**Classification:** Universal exact conditional theorem.

**Statement:** $\widehat f_q(k)=-\big(e^{-2\pi i k a_q/q}+e^{-2\pi i k b_q/q}\big)$ for $k\not\equiv0\pmod q$.

**Hypotheses / audit scope:** Odd $q\ge3$; distinct $a_q,b_q$; nonzero $k\bmod q$.

**Derivation / source evidence:** Expand $f_q=1-\mathbf1_{a_q}-\mathbf1_{b_q}$ and use nontrivial character cancellation.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-051 — Two-phase coefficient magnitude bound

**Classification:** Universal exact conditional theorem.

**Statement:** $|\widehat f_q(k)|\le2$ for each nonzero $k\bmod q$.

**Hypotheses / audit scope:** Odd $q\ge3$; distinct forbidden phases.

**Derivation / source evidence:** Each complex exponential has absolute value one; apply the triangle inequality to the exact coefficient formula.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-052 — Cyclic Fourier inversion

**Classification:** Universal exact conditional theorem.

**Statement:** $f(j)=\frac1q\sum_{k\bmod q}\widehat f(k)e^{2\pi i kj/q}$.

**Hypotheses / audit scope:** Complex function on $\mathbb Z/q\mathbb Z$; unnormalized coefficients as defined.

**Derivation / source evidence:** Substitute the Fourier definition and apply finite character orthogonality.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.


### CRT character factorization and finite PrefixMask discrepancy

#### PR-043-053 — Global CRT product mask

**Classification:** Exact mathematical definition.

**Statement:** $F_Q(j):=\prod_{q\in Q}f_q(j\bmod q)$, periodic with period $L_Q=\prod_{q\in Q}q$.

**Hypotheses / audit scope:** Finite set $Q$ of distinct odd external primes.

**Derivation / source evidence:** One exactly when all local allowed-phase predicates hold.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-054 — Global mask period law

**Classification:** Universal exact conditional theorem.

**Statement:** $F_Q(j+L_Q)=F_Q(j)$.

**Hypotheses / audit scope:** Finite $Q$ of distinct primes.

**Derivation / source evidence:** Every $q\in Q$ divides $L_Q$, so every local residue is unchanged.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-055 — Global CRT mask population

**Classification:** Universal exact conditional theorem.

**Statement:** $\sum_{j=0}^{L_Q-1}F_Q(j)=\prod_{q\in Q}(q-2)$.

**Hypotheses / audit scope:** Finite $Q$ of distinct odd primes, two local forbidden phases per prime.

**Derivation / source evidence:** CRT makes the period bijective to the product of local residue sets; sums of product masks factor.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-056 — CRT product character

**Classification:** Exact mathematical definition.

**Statement:** For frequencies $(k_q)_{q\in Q}$, set $\chi_{\mathbf k}(j):=\prod_{q\in Q}e^{2\pi i k_q(j\bmod q)/q}$.

**Hypotheses / audit scope:** Finite $Q$ of distinct primes; $\mathbf k\in\prod_{q\in Q}\mathbb Z/q\mathbb Z$.

**Derivation / source evidence:** Character of the CRT product residue group.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-057 — Global Fourier coefficient factorization

**Classification:** Universal exact conditional theorem.

**Statement:** $\widehat F_Q(\mathbf k)=\prod_{q\in Q}\widehat f_q(k_q)$ under the CRT product-character Fourier transform.

**Hypotheses / audit scope:** Finite $Q$ of pairwise distinct primes and product mask $F_Q$.

**Derivation / source evidence:** Rewrite the sum over $j\bmod L_Q$ as a product-group sum by CRT and factor the independent local sums.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-058 — Global zero-mode coefficient

**Classification:** Universal exact conditional theorem.

**Statement:** $\widehat F_Q(\mathbf0)=\prod_{q\in Q}(q-2)$.

**Hypotheses / audit scope:** Finite $Q$ of distinct odd primes.

**Derivation / source evidence:** At every component frequency zero, the local coefficient is $q-2$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-059 — Finite CRT density

**Classification:** Exact mathematical definition.

**Statement:** $\delta_Q:=\dfrac{\widehat F_Q(\mathbf0)}{L_Q}=\prod_{q\in Q}(1-2/q)$.

**Hypotheses / audit scope:** Finite distinct odd-prime support $Q$ with Twin masks.

**Derivation / source evidence:** This is the zero-mode mean of the global mask.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-060 — Finite-window PrefixMask count

**Classification:** Exact mathematical definition.

**Statement:** $C_Q(K;r):=\sum_{j=0}^{K-1}F_Q(j;r)$ for $K\ge0$, with offset dependence carried by the forbidden local phases.

**Hypotheses / audit scope:** Finite $Q$ and integer $K\ge0$.

**Derivation / source evidence:** The research note denotes the same count $C(K,z;r)$ when $Q$ is selected by cutoff $z$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-061 — Finite-window discrepancy

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal E_Q(K;r):=C_Q(K;r)-K\delta_Q$.

**Hypotheses / audit scope:** Finite $Q$; integer $K\ge0$; CRT density $\delta_Q$.

**Derivation / source evidence:** This is the discrepancy between the exact prefix and its full-period mean.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 6.

#### PR-043-062 — Exact period-plus-prefix count

**Classification:** Universal exact conditional theorem.

**Statement:** $C_Q(K;r)=\left\lfloor\frac K{L_Q}\right\rfloor C_Q(L_Q;r)+C_Q(K\bmod L_Q;r)$.

**Hypotheses / audit scope:** $F_Q$ periodic with period $L_Q$ and $K\ge0$.

**Derivation / source evidence:** Partition the initial interval into complete periods and a terminal prefix.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-063 — Finite global Fourier reconstruction

**Classification:** Universal exact conditional theorem.

**Statement:** $F_Q(j)=\dfrac1{L_Q}\sum_{\mathbf k}\widehat F_Q(\mathbf k)\chi_{\mathbf k}(j)$.

**Hypotheses / audit scope:** Finite distinct-prime $Q$; product characters as defined.

**Derivation / source evidence:** Apply finite Fourier inversion on the CRT product group.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-064 — Exact spectral PrefixMask count

**Classification:** Universal exact conditional theorem.

**Statement:** $C_Q(K;r)=K\delta_Q+\dfrac1{L_Q}\sum_{\mathbf k\ne\mathbf0}\widehat F_Q(\mathbf k;r)\sum_{j=0}^{K-1}\chi_{\mathbf k}(j)$.

**Hypotheses / audit scope:** Finite $Q$; integer $K\ge0$; fixed phase offset $r$.

**Derivation / source evidence:** Sum Fourier inversion over the $K$ multiplier positions; the trivial-character term equals $K\delta_Q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-065 — Exact nonzero-character discrepancy

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathcal E_Q(K;r)=\dfrac1{L_Q}\sum_{\mathbf k\ne\mathbf0}\widehat F_Q(\mathbf k;r)\sum_{j=0}^{K-1}\chi_{\mathbf k}(j)$.

**Hypotheses / audit scope:** Finite $Q$; integer $K\ge0$; defined mask and density.

**Derivation / source evidence:** Subtract the zero-mode term from the exact spectral count.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-066 — Full-period vanishing of spectral discrepancy

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathcal E_Q(nL_Q;r)=0$ for each integer $n\ge0$.

**Hypotheses / audit scope:** Finite $Q$ and nonnegative integer $n$.

**Derivation / source evidence:** The exact period-plus-prefix count gives $C_Q(nL_Q)=nC_Q(L_Q)=nL_Q\delta_Q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.


### Reflected MUR geometry and finite dihedral-type laws

#### PR-043-067 — MUR target reflection

**Classification:** Exact mathematical definition.

**Statement:** $R_E(x):=E-x$.

**Hypotheses / audit scope:** Integer target $E$ and integer $x$ (or classes modulo a declared period).

**Derivation / source evidence:** The source defines this map as the target-centered reflection.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-068 — Translation operator

**Classification:** Exact mathematical definition.

**Statement:** $T_a(x):=x+a$.

**Hypotheses / audit scope:** Integers $x,a$ (or residue classes modulo a declared period).

**Derivation / source evidence:** The source defines these translations for the finite symmetry system.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-069 — MUR reflection involution

**Classification:** Universal exact arithmetic.

**Statement:** $R_E(R_E(x))=x$.

**Hypotheses / audit scope:** Integers $E,x$.

**Derivation / source evidence:** $E-(E-x)=x$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-070 — MUR reflection-translation conjugacy

**Classification:** Universal exact conditional theorem.

**Statement:** $R_E\circ T_a\circ R_E=T_{-a}$.

**Hypotheses / audit scope:** Integers $E,a,x$; compositions evaluated on the same integer or residue space.

**Derivation / source evidence:** $R_E(T_a(E-x))=E-(E-x+a)=x-a$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-071 — Translation composition law

**Classification:** Universal exact conditional theorem.

**Statement:** $T_a\circ T_b=T_{a+b}$.

**Hypotheses / audit scope:** Integers $a,b,x$.

**Derivation / source evidence:** $T_a(T_b(x))=(x+b)+a=x+(a+b)$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-072 — Goldbach local phase pair

**Classification:** Exact mathematical definition.

**Statement:** $\{0,E\bmod q\}$ on the source variable $x$.

**Hypotheses / audit scope:** Odd prime $q$; integer $E$.

**Derivation / source evidence:** The pair consists of the lower-endpoint and complement-endpoint zero classes.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-073 — Twin local phase pair on the lower endpoint

**Classification:** Exact mathematical definition.

**Statement:** $\{0,-2\bmod q\}$ for the pair $(x,x+2)$.

**Hypotheses / audit scope:** Odd prime $q\ge3$.

**Derivation / source evidence:** The forbidden conditions are $q\mid x$ and $q\mid(x+2)$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

#### PR-043-074 — Goldbach phase-set reflection invariance

**Classification:** Universal exact conditional theorem.

**Statement:** $R_E(\{0,E\bmod q\})=\{0,E\bmod q\}$.

**Hypotheses / audit scope:** Prime $q$ and integer $E$; map interpreted modulo $q$.

**Derivation / source evidence:** The reflection interchanges $0$ and $E$ modulo $q$.

**Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), p. 7.

## Source-specified formalization routes

| Proposed module | Exact object named in the source | Source page |
|---|---|---:|
| `MURHPCSingularSeriesBridge.lean` | Twin and Goldbach finite normalized local-factor identities | 8, 10 |
| `MURHPCCharacterWave.lean` | Finite additive characters, translation eigenlaw, two-phase coefficients | 8, 10 |
| `MURHPCCharacterCRT.lean` | CRT group decomposition and product-character factorization | 8, 10 |
| `MURHPCSpectralPrefixMask.lean` | Zero-mode main term and nonzero-character prefix discrepancy | 8, 10 |
| `MURHPCMURDihedral.lean` | Reflection and translation identities on finite residue groups | 8, 10 |
| `MURHPCLocalGlobalAudit.lean` | Planned audit and compatibility verification for the additive module line | 11 |

## Evidence provenance and formalization scope

- **Source:** [S01](https://drive.google.com/file/d/18tosBxMZ4ZAzT_I031DUPtOZHXy7C9-c/view), pp. 1–11; formulas and objects in §2–§8.
- **Finite-group assumptions:** Distinct prime moduli and an invertible translated anchor where a multiplier-phase equation uses an inverse.
- **Fourier convention:** Coefficients use the unnormalized negative-exponent transform and reconstruction uses the positive-exponent inverse divided by the group order.
- **Reported formal build validations in this source:** 0. The cited module names appear as future formalization names in §10 and Appendix A.
- **Reported finite-exact audit populations in this source:** 0. The note presents mathematical identities and recommended research tests.
- **Research status maintained:** The proposed higher GL(n), Hecke, L-function, and automorphy comparisons are recorded in the source as research tests.

**Next assigned batch:** Batch 044 — `5UP_GeminiDataExports_Historical_Reference_2026-10-05.pdf`.
