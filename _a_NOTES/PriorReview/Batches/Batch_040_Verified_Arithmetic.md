# Batch 040 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 040  
**Source files:** 1 PDF  
**Catalogued source size:** 239,803 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-040-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_Project_Overview_and_Reference_Guide_2026-10-05.pdf](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view) | `checkpoint_2026-10-05/` | 239,803 | 8 |

## Evidence classes

- **Exact mathematical definition:** a source-specified arithmetic state, index, fiber, or canonical coordinate.
- **Universal exact arithmetic:** an arithmetic identity valid under its declared domain.
- **Universal exact conditional theorem:** an implication, equivalence, partition, or cardinality theorem with explicit hypotheses and derivation.
- **Source-reported formal validation:** a class of compiled Lean declarations or infrastructure reported by the overview within its stated scope.
- **Source-reported finite-exact validation:** a finite audit or exact computation recorded by the overview with a fixed test population or range.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 12 |
| Universal exact arithmetic | 5 |
| Universal exact conditional theorem | 24 |
| Source-reported formal validation | 2 |
| Source-reported finite-exact validation | 2 |
| **Total** | **45** |

## Numbered mathematical records


### Unit, Squares, and first-owner factor geometry

#### PR-040-001 — Unit factor coordinates

**Classification:** Exact mathematical definition.

**Statement:** $Y(N)=\operatorname{LPF}(N)$ and $Z(N)=N/Y(N)$.

**Hypotheses / audit scope:** Integer $N\ge2$.

**Derivation / reported evidence:** The overview defines the Unit coordinates from the least prime factor and corresponding cofactor.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2–3.1, p. 3.

#### PR-040-002 — Unit factor reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $N=Y(N)Z(N)=\operatorname{LPF}(N)\bigl(N/\operatorname{LPF}(N)\bigr)$.

**Hypotheses / audit scope:** Integer $N\ge2$.

**Derivation / reported evidence:** $Y(N)$ divides $N$ and $Z(N)$ is its integral cofactor.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2–3.1, p. 3.

#### PR-040-003 — Unit prime classification

**Classification:** Universal exact conditional theorem.

**Statement:** $N$ is prime $\iff Y(N)=N\iff Z(N)=1$.

**Hypotheses / audit scope:** Integer $N\ge2$.

**Derivation / reported evidence:** The least prime divisor equals the integer precisely for primes; division by that factor gives cofactor $1$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.1, p. 3.

#### PR-040-004 — Unit semiprime coordinates

**Classification:** Universal exact conditional theorem.

**Statement:** $N=pq$, with primes $p\le q$, implies $Y(N)=p$ and $Z(N)=q$.

**Hypotheses / audit scope:** Primes $p\le q$.

**Derivation / reported evidence:** The least prime divisor of the two-prime product is $p$, and the remaining cofactor is $q$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.1, p. 3.

#### PR-040-005 — Square-boundary divisor selection

**Classification:** Exact mathematical definition.

**Statement:** $a_*(N)=\max\{d:d\mid N,\ 1\le d\le\sqrt N\}$; the associated upper factor is $b_*(N)=N/a_*(N)$.

**Hypotheses / audit scope:** Positive integer $N$.

**Derivation / reported evidence:** The maximum selects the divisor nearest the square-root boundary from below, as specified by the Procession of Squares.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2–3.1, p. 3.

#### PR-040-006 — Square factor ordering

**Classification:** Universal exact conditional theorem.

**Statement:** $N=a_*(N)b_*(N)$ with $a_*(N)\le\sqrt N\le b_*(N)$.

**Hypotheses / audit scope:** Positive integer $N$; the square-boundary factors above.

**Derivation / reported evidence:** $a_*\mid N$ and $a_*\le\sqrt N$; thus $b_*=N/a_*\ge\sqrt N$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §2, p. 2.

#### PR-040-007 — Square-root composite detection

**Classification:** Universal exact conditional theorem.

**Statement:** $N$ is composite $\iff\exists d\in\mathbb Z$ with $2\le d\le\lfloor\sqrt N\rfloor$ and $d\mid N$.

**Hypotheses / audit scope:** Integer $N\ge2$.

**Derivation / reported evidence:** A composite has a factor pair $N=ab$ with $2\le a\le b$, giving $a^2\le N$; any divisor $d$ in the stated range has a nontrivial cofactor.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §5, p. 4.

#### PR-040-008 — Least-prime-factor first-owner fiber

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal F_p=\{N\ge2:\operatorname{LPF}(N)=p\}$ for a prime $p$.

**Hypotheses / audit scope:** Prime $p$.

**Derivation / reported evidence:** This is the first-owner grouping underlying the overview’s inverse/owner organization.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2–3.1, p. 3.

#### PR-040-009 — Disjoint least-prime-factor ownership

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathcal F_p\cap\mathcal F_q=\varnothing$ for distinct primes $p,q$, and $\{N\ge2\}=\bigsqcup_{p\text{ prime}}\mathcal F_p$.

**Hypotheses / audit scope:** Positive integers $N\ge2$ and least-prime-factor fibers as defined.

**Derivation / reported evidence:** Every integer at least two has a unique least prime factor.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2–3.1, p. 3.

#### PR-040-010 — Prime stages derived by first ownership

**Classification:** Universal exact conditional theorem.

**Statement:** For $U_B=\{2,\dots,B\}$ and $E_d(B)=\{n\in U_B:d\mid n,\ \forall j\,(2\le j<d\Rightarrow j\nmid n)\}$, $E_d(B)\ne\varnothing\iff d$ is prime.

**Hypotheses / audit scope:** Integers $B\ge2$ and $2\le d\le B$.

**Derivation / reported evidence:** A prime $d$ owns itself; if $d$ is composite then a smaller divisor of $d$ divides every multiple of $d$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§3.2,5, p. 4.

#### PR-040-011 — Fixed-largest-prime semiprime rail

**Classification:** Universal exact conditional theorem.

**Statement:** $\{N:N=p_ip_n,\ p_i<p_n\text{ primes}\}=\{p_1p_n,\ldots,p_{n-1}p_n\}$, with largest prime factor $p_n$.

**Hypotheses / audit scope:** Increasing prime sequence $p_1<p_2<\cdots$; index $n\ge2$; semiprimes with two distinct prime factors.

**Derivation / reported evidence:** If the two prime factors are distinct and the largest is $p_n$, the smaller is exactly one of $p_1,\ldots,p_{n-1}$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §5, p. 4.


### Modular signatures and anchors

#### PR-040-012 — Euclidean quotient–remainder state

**Classification:** Exact mathematical definition.

**Statement:** $Q_m(N)=\lfloor N/m\rfloor$, $r_m(N)=N\bmod m$.

**Hypotheses / audit scope:** Integer $N$; modulus $m\ge1$.

**Derivation / reported evidence:** These are the ordinary complete modular coordinates retained by 5UP.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2,3.2, p. 3.

#### PR-040-013 — Euclidean quotient–remainder reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $N=mQ_m(N)+r_m(N)$, where $0\le r_m(N)<m$.

**Hypotheses / audit scope:** Integer $N$; modulus $m\ge1$.

**Derivation / reported evidence:** Apply Euclidean division.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2,3.2, p. 3.

#### PR-040-014 — Full Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{FMS}_{\mathcal D}(N)=\{(m,Q_m(N),r_m(N)):m\in\mathcal D\}$, with declared positive integer moduli $\mathcal D$.

**Hypotheses / audit scope:** Integer $N$; chosen modulus family $\mathcal D\subseteq\mathbb Z_{\ge1}$.

**Derivation / reported evidence:** The source specifies the full signature as the retained quotient/residual fibers for declared integer moduli, including composites.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.

#### PR-040-015 — Prime Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{PMS}_{\mathcal D}(N)=\{(p,Q_p(N),r_p(N)):p\in\mathcal D,\ p\text{ prime}\}$.

**Hypotheses / audit scope:** Integer $N$; declared modulus set $\mathcal D$.

**Derivation / reported evidence:** The source defines PMS as the prime-indexed restriction of the full signature.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.

#### PR-040-016 — Prime signature as Full Signature projection

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{PMS}_{\mathcal D}(N)=\operatorname{FMS}_{\mathcal D}(N)|_{\{p\in\mathcal D:p\text{ prime}\}}$.

**Hypotheses / audit scope:** Integer $N$; positive modulus family $\mathcal D$.

**Derivation / reported evidence:** Restrict the indexed coordinate family to the prime-labelled members.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.

#### PR-040-017 — Factorial zero-residue anchor

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le m\le n\implies m\mid n!$ and $n!\bmod m=0$.

**Hypotheses / audit scope:** Integers $n\ge1$ and $m$ with $1\le m\le n$.

**Derivation / reported evidence:** The factorial product contains the factor $m$, so the residual in modulus $m$ vanishes.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.

#### PR-040-018 — Primorial zero-residue anchor

**Classification:** Universal exact conditional theorem.

**Statement:** $p\le n$, $p$ prime, and $W=n\#\implies W\bmod p=0$.

**Hypotheses / audit scope:** Integer $n\ge2$; prime $p\le n$; $n\#$ the product of primes at most $n$.

**Derivation / reported evidence:** The prime $p$ occurs in the primorial product.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.

#### PR-040-019 — Known-anchor modular phase transport

**Classification:** Universal exact arithmetic.

**Statement:** $(kA+t)\bmod m=\bigl(k(A\bmod m)+t\bigr)\bmod m$.

**Hypotheses / audit scope:** Integers $A,k,t$; modulus $m\ge1$.

**Derivation / reported evidence:** Reduce the anchored translation modulo $m$ using the known anchor residue.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.

#### PR-040-020 — Literal modulo-one coordinate

**Classification:** Universal exact arithmetic.

**Statement:** $N\bmod1=0$.

**Hypotheses / audit scope:** Integer $N$.

**Derivation / reported evidence:** Every integer is divisible by $1$; the overview assigns exponent/valuation metadata to a separate auxiliary slot.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §8, p. 6.


### Midpoint pairs, MUR rays, and OMC ownership

#### PR-040-021 — Mirrored Goldbach pair

**Classification:** Exact mathematical definition.

**Statement:** $E=2M$, $L_R=M-R$, $U_R=M+R$.

**Hypotheses / audit scope:** Even target $E$; integral midpoint $M=E/2$ and radius $R$; endpoints in the intended physical candidate range.

**Derivation / reported evidence:** The source specifies the two endpoint coordinates around the midpoint.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2,4.1, p. 3.

#### PR-040-022 — Pair reconstruction by reflection

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=E$ and $U_R-L_R=2R$.

**Hypotheses / audit scope:** Integers $M,R$; $E=2M$.

**Derivation / reported evidence:** Expand the sum and difference of $M-R$ and $M+R$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2,4.1, p. 3.

#### PR-040-023 — Canonical full separation

**Classification:** Exact mathematical definition.

**Statement:** $G=U_R-L_R=2R$ and $R=G/2$.

**Hypotheses / audit scope:** Mirrored pair with integral radius $R$.

**Derivation / reported evidence:** The source distinguishes full separation $G$ from midpoint radius $R$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §8, p. 5.

#### PR-040-024 — Lower-endpoint obstruction ray

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(M-R)\iff R\equiv M\pmod q$.

**Hypotheses / audit scope:** Integers $M,R$; odd prime $q$.

**Derivation / reported evidence:** Rearrange $M-R\equiv0\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.1, p. 3.

#### PR-040-025 — Upper-endpoint obstruction ray

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(M+R)\iff R\equiv-M\pmod q$.

**Hypotheses / audit scope:** Integers $M,R$; odd prime $q$.

**Derivation / reported evidence:** Rearrange $M+R\equiv0\pmod q$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.1, p. 3.

#### PR-040-026 — Paired-ray collision criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $M\equiv-M\pmod q\iff q\mid M$ for odd prime $q$.

**Hypotheses / audit scope:** Integer midpoint $M$; odd prime $q$.

**Derivation / reported evidence:** Equality of phases gives $q\mid2M$; odd $q$ is coprime to $2$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.1, p. 3.

#### PR-040-027 — Local paired allowed capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\nu_q(M)=1$ if $q\mid M$, otherwise $\nu_q(M)=2$, and the number of open radius residues modulo $q$ is $q-\nu_q(M)$.

**Hypotheses / audit scope:** Integer $M$; odd prime $q$.

**Derivation / reported evidence:** Two mirrored forbidden phases coincide exactly in the coalesced case; subtract the number of distinct forbidden classes from $q$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§4.1,5, p. 3.

#### PR-040-028 — Full-period paired CRT capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\operatorname{Allowed}(Q)=\prod_{q\in Q}(q-\nu_q(M))$ over one period $L=\prod_{q\in Q}q$.

**Hypotheses / audit scope:** Finite family $Q$ of distinct odd primes; integer midpoint $M$.

**Derivation / reported evidence:** CRT identifies residue classes modulo $L$ with the Cartesian product of the classes modulo each $q$; multiply independent local allowed-cardinalities.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§4.1,5, p. 4.

#### PR-040-029 — OMC reflected complement

**Classification:** Exact mathematical definition.

**Statement:** $c_E(s)=E-s$.

**Hypotheses / audit scope:** Even target $E$ and declared prime source $s$.

**Derivation / reported evidence:** The source defines the complement coordinate in the Omega-Modular-Complement source-prime universe.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.2, p. 3.

#### PR-040-030 — Proper complementary owner fiber

**Classification:** Exact mathematical definition.

**Statement:** $O_E(s)=\{p:p\text{ prime},\ p\mid(E-s),\ p^2\le E-s\}$.

**Hypotheses / audit scope:** Even $E$; prime source $s$; integer complement $c_E(s)=E-s\ge2$.

**Derivation / reported evidence:** This records the square-activated proper prime divisor certificates specified for composite complements.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.2, p. 3.

#### PR-040-031 — Proper owner certificate implies composite

**Classification:** Universal exact conditional theorem.

**Statement:** $p\in O_E(s)\implies E-s$ is composite.

**Hypotheses / audit scope:** Even $E$; prime source $s$; $p$ prime in the proper complementary owner fiber.

**Derivation / reported evidence:** The complement has divisor $p$ and cofactor $(E-s)/p\ge p\ge2$, so it factors into two integers greater than one.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.2, p. 3.

#### PR-040-032 — Composite complement has a proper owner

**Classification:** Universal exact conditional theorem.

**Statement:** $c_E(s)$ composite $\implies O_E(s)\ne\varnothing$.

**Hypotheses / audit scope:** Even $E$; source prime $s$; positive integer complement $c_E(s)\ge4$.

**Derivation / reported evidence:** The least prime factor of a composite number is at most its square root and divides it.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§4.2,5, p. 4.

#### PR-040-033 — Disjoint complement first-owner partition

**Classification:** Universal exact conditional theorem.

**Statement:** $S_E=G_E\sqcup\bigsqcup_p H_{E,p}$, where $G_E=\{s\in S_E:E-s\text{ prime}\}$ and $H_{E,p}=\{s\in S_E:E-s\text{ composite},\operatorname{LPF}(E-s)=p\}$.

**Hypotheses / audit scope:** Finite prime-source universe $S_E$ with all complements $E-s\ge2$.

**Derivation / reported evidence:** Every complement is prime or composite; a composite has exactly one least prime factor.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.2, p. 3.

#### PR-040-034 — Fixed-target good-plus-owner count

**Classification:** Universal exact conditional theorem.

**Statement:** $|S_E|=|G_E|+\sum_p|H_{E,p}|$.

**Hypotheses / audit scope:** Finite source universe and source/complement owner partition as above.

**Derivation / reported evidence:** Count the disjoint union; the sum has finite support.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4.2, p. 3.


### Finite periodic counting, Twin +2, and paired-owner affine coordinates

#### PR-040-035 — Period plus PrefixMask remainder

**Classification:** Universal exact conditional theorem.

**Statement:** $C(K)=\lfloor K/L\rfloor C(L)+C(K\bmod L)$ for $C(K)=\#\{0\le j<K:j\bmod L\in A\}$.

**Hypotheses / audit scope:** Integer period $L\ge1$; allowed set $A\subseteq\{0,\ldots,L-1\}$; query length $K\ge0$.

**Derivation / reported evidence:** Decompose $[0,K)$ into $\lfloor K/L\rfloor$ full periods and one terminal prefix of length $K\bmod L$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§4.3,5, p. 4.

#### PR-040-036 — Twin translated channel

**Classification:** Exact mathematical definition.

**Statement:** $n_j=jB+r$, $n_j+2=jB+r+2$.

**Hypotheses / audit scope:** Integers $B,r,j$ with $B\ge1$.

**Derivation / reported evidence:** The overview fixes this pair of translated expressions as the Twin +2 channel.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §7.2, p. 5.

#### PR-040-037 — External-prime Twin forbidden phases

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(jB+r)\iff j\equiv-rB^{-1}\pmod q$; $q\mid(jB+r+2)\iff j\equiv-(r+2)B^{-1}\pmod q$.

**Hypotheses / audit scope:** Prime $q$ with $q\nmid B$; integers $B,r,j$; $B^{-1}$ denotes the inverse modulo $q$.

**Derivation / reported evidence:** Multiply each divisibility congruence by the modular inverse of $B$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§5,7.2, p. 5.

#### PR-040-038 — Two-class Twin local capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{j\bmod q:q\nmid(jB+r),\ q\nmid(jB+r+2)\}=q-2$.

**Hypotheses / audit scope:** Odd prime $q$ with $q\nmid B$; integers $B,r$.

**Derivation / reported evidence:** The forbidden multiplier residues differ by $2B^{-1}$, a nonzero element modulo the odd prime $q$.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§5,7.2, p. 5.

#### PR-040-039 — Twin CRT full-period capacity

**Classification:** Universal exact conditional theorem.

**Statement:** For finite distinct odd primes $Q$ with $q\nmid B$ for each $q\in Q$, the translated Twin channel has $\prod_{q\in Q}(q-2)$ allowed multiplier residues modulo $\prod_{q\in Q}q$.

**Hypotheses / audit scope:** Integers $B,r$; finite set $Q$ as stated.

**Derivation / reported evidence:** Each modulus has $q-2$ allowed residues; combine them by CRT.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§4.3,7.2, p. 5.

#### PR-040-040 — Distinct paired-owner linear equation

**Classification:** Exact mathematical definition.

**Statement:** $qa+sb=E$, with first-owner primes $q,s$ and complementary cofactors $a,b$.

**Hypotheses / audit scope:** Even target $E$; distinct primes $q,s$; integers $a,b$.

**Derivation / reported evidence:** The overview records this linear form for paired composite-owner states.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §5, p. 4.

#### PR-040-041 — Distinct-owner affine integer rail

**Classification:** Universal exact conditional theorem.

**Statement:** If $(a_0,b_0)$ satisfies $qa_0+sb_0=E$ for distinct primes $q,s$, then all integer solutions are $a=a_0+st$, $b=b_0-qt$, $t\in\mathbb Z$.

**Hypotheses / audit scope:** Even integer $E$; distinct primes $q\ne s$; one integer particular solution $(a_0,b_0)$.

**Derivation / reported evidence:** Substitution preserves the equation. For any other solution, $q(a-a_0)=-s(b-b_0)$ and $\gcd(q,s)=1$, forcing $s\mid(a-a_0)$ and the stated parameterization.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §5, p. 4.


### Reported formal and finite-exact validation records

#### PR-040-042 — Goldbach bounded-range computation

**Classification:** Source-reported finite-exact validation.

**Statement:** The project overview reports exact Goldbach testing for even targets through $10{,}000{,}000$.

**Hypotheses / audit scope:** Source-reported finite domain: even target values through $10{,}000{,}000$.

**Derivation / reported evidence:** The source places this computation in the FINITE-EXACT category; its detailed run parameters are assigned to the companion source trail.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §6, p. 4.

#### PR-040-043 — Million-target paired-owner reconstruction

**Classification:** Source-reported finite-exact validation.

**Statement:** For $E=1{,}000{,}000$, the recorded V3 audit reconstructed all $5{,}472$ nonempty owner-pair families with zero mismatches.

**Hypotheses / audit scope:** Fixed test target $E=1{,}000{,}000$; reported PairedOwner V3 owner-pair reconstruction audit.

**Derivation / reported evidence:** The overview states this audited target and family count explicitly in its finite-exact result table.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§5–6, p. 4.

#### PR-040-044 — Physical row/radius formal bridge

**Classification:** Source-reported formal validation.

**Statement:** The overview reports compiled physical row/radius bridges in the accepted Lean line.

**Hypotheses / audit scope:** Reported accepted checkpoint and audit scope as referenced by the overview.

**Derivation / reported evidence:** The FORMAL-PROVEN category is tied to compilation under stated hypotheses; theorem-specific declarations are recorded in companion kernel references.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §6, p. 4.

#### PR-040-045 — PrefixMask/query compiled infrastructure

**Classification:** Source-reported formal validation.

**Statement:** The overview reports compiled PrefixMask/query infrastructure and exact period-plus-remainder counting.

**Hypotheses / audit scope:** Reported accepted checkpoint and query infrastructure as referenced by the overview.

**Derivation / reported evidence:** The source distinguishes compilation evidence for query machinery from the elementary period/remainder identity recorded separately.

**Source:** [S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§5–6, p. 4.


## Source-established dependency summary

1. Unit and Squares states record least-prime-factor ownership, balanced divisors, and square-root composite detection. ([S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§2–3, pp. 2–3.)
2. Full and Prime Modular Signatures retain quotient/residual data across declared modulus families; factorial and primorial anchors provide zero-phase support. ([S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §3.2, p. 3.)
3. MUR midpoint reflection and OMC source complements organize paired divisibility and disjoint least-owner certificates. ([S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §4, p. 3.)
4. CRT products, periodic PrefixMask remainder counts, and one-dimensional paired-owner affine coordinates supply exact finite counting representations. ([S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§4–5, pp. 3–4.)
5. The overview records formal infrastructure and bounded computational audits under their declared evidence categories. ([S01](https://drive.google.com/file/d/1W45WAVhcEZzCXljxmn8xLpF8flm0kmPP/view), §§5–6, pp. 4–5.)

## Continuance

**Completed:** Batch 040 — 1 source PDF, 8 pages, 45 numbered source-supported records.

**Next manifest assignment:** Batch 041 — `checkpoint_2026-10-05/5UP_MUR_HPC_Crossover_Research_Architecture_2026-10-05.pdf`.
