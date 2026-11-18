# Batch 048 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 048  
**Source files:** 1 PDF  
**Catalogued source size:** 245,796 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-048-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_Factor_Geometry_Unit_Squares_Inverse_LPF_GPF_Cube_Rails_2026-10-05.pdf](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view) | `checkpoint_2026-10-05/` | 245,796 | 8 |

## Scope and evidence classes

- **Universal, all-integer arithmetic:** definitions and identities valid for every integer satisfying the stated domain and hypotheses, with arithmetic proofs.
- **Universal conditional theorem:** a mathematically derived conclusion valid for every object satisfying the recorded premises.
- **Source-reported formal validation:** named Lean/FiberSpace results reported within the October 5 checkpoint narrative.
- **Source-reported finite validation:** exact results for the explicitly named audit targets, test matrix or parameter family.
- **Method and project relationship:** each record identifies its derivation and the related 5UP, MUR, OMC, Track C, or HPC role.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 25 |
| Universal exact arithmetic | 12 |
| Universal exact conditional theorem | 59 |
| Source-reported formal validation | 1 |
| Source-reported finite validation | 5 |
| **Total** | **102** |

## Numbered mathematical records

### Factor-pair geometry and foundational processions

#### PR-048-001 — Canonical factor rectangle

**Classification:** Exact mathematical definition.

**Statement:** For $N=ab$ with $a,b\in\mathbb N_{>0}$, the factor rectangle is the ordered factor pair $(a,b)$ with product $N$.

**Hypotheses / scope:** $N\ge2$, $a,b\ge1$.

**Arithmetic derivation / reported evidence:** The two coordinates give an exact multiplicative representation.

**Method / project relationship:** Common geometry underlying Unit, Squares and Inverse processions.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §1.1.

#### PR-048-002 — Factor rectangle reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $ab=N$.

**Hypotheses / scope:** $(a,b)$ is a factor rectangle for $N$.

**Arithmetic derivation / reported evidence:** The product is the defining factorization.

**Method / project relationship:** Reconstructs the represented integer across processions.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §1.1.

#### PR-048-003 — Balanced-factor discriminant identity

**Classification:** Universal exact arithmetic.

**Statement:** $(a+b)^2-4ab=(b-a)^2$.

**Hypotheses / scope:** $a,b$ are integers.

**Arithmetic derivation / reported evidence:** Expand both sides: $a^2-2ab+b^2$.

**Method / project relationship:** Connects square-diagonal distance with additive factor separation.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §1.1.

#### PR-048-004 — Balanced diagonal equality

**Classification:** Universal exact conditional theorem.

**Statement:** $(a+b)^2=4N\iff a=b$ when $N=ab$.

**Hypotheses / scope:** $a,b\ge1$ and $N=ab$.

**Arithmetic derivation / reported evidence:** The discriminant is the nonnegative square $(b-a)^2$, which vanishes exactly at equality.

**Method / project relationship:** Identifies the square-diagonal locus in factor geometry.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §1.1.

#### PR-048-005 — Unit Procession

**Classification:** Exact mathematical definition.

**Statement:** $U(N)=(N,\operatorname{LPF}(N),N/\operatorname{LPF}(N))$.

**Hypotheses / scope:** $N\in\mathbb N$, $N\ge2$.

**Arithmetic derivation / reported evidence:** The least prime divisor is unique, and its cofactor is an integer.

**Method / project relationship:** Canonical prime/composite owner and cofactor coordinates.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 2–3, §§1–2.

#### PR-048-006 — Unit exact product

**Classification:** Universal exact arithmetic.

**Statement:** $Y_U(N)Z_U(N)=N$.

**Hypotheses / scope:** $U(N)=(N,Y_U(N),Z_U(N))$.

**Arithmetic derivation / reported evidence:** By definition $Z_U=N/Y_U$.

**Method / project relationship:** Exact decoding of Unit coordinate data.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §§1–2.

#### PR-048-007 — Unit prime cofactor equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $N$ is prime $\iff Z_U(N)=1$.

**Hypotheses / scope:** $N\ge2$, $Y_U(N)=\operatorname{LPF}(N)$.

**Arithmetic derivation / reported evidence:** $N/\operatorname{LPF}(N)=1$ precisely when the least prime divisor is $N$.

**Method / project relationship:** Prime identification in the Unit cofactor floor.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.

#### PR-048-008 — Unit prime state

**Classification:** Universal exact conditional theorem.

**Statement:** $U(p)=(p,p,1)$.

**Hypotheses / scope:** $p$ is prime.

**Arithmetic derivation / reported evidence:** $\operatorname{LPF}(p)=p$.

**Method / project relationship:** Geometric prime floor $Z_U=1$.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.

#### PR-048-009 — Unit prime-square state

**Classification:** Universal exact conditional theorem.

**Statement:** $U(p^2)=(p^2,p,p)$.

**Hypotheses / scope:** $p$ is prime.

**Arithmetic derivation / reported evidence:** Least prime factor of $p^2$ is $p$, with cofactor $p$.

**Method / project relationship:** Prime-square rail endpoint and square diagonal.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.

#### PR-048-010 — Unit mixed-semiprime state

**Classification:** Universal exact conditional theorem.

**Statement:** $U(pq)=(pq,p,q)$.

**Hypotheses / scope:** $p,q$ are primes with $p<q$.

**Arithmetic derivation / reported evidence:** $\operatorname{LPF}(pq)=p$.

**Method / project relationship:** LPF column and GPF rail coordinates.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.

#### PR-048-011 — Procession of Squares

**Classification:** Exact mathematical definition.

**Statement:** $S(N)=(N,Y_S(N),Z_S(N))$, with $Y_S(N)=\max\{d:d\mid N,\ 1\le d\le\lfloor\sqrt N\rfloor\}$ and $Z_S(N)=N/Y_S(N)$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** The finite divisor set contains $1$ and thus has a maximum.

**Method / project relationship:** Square-frontier geometry and most-balanced complementary factor pair.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.

#### PR-048-012 — Squares product reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $Y_S(N)Z_S(N)=N$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** $Z_S=N/Y_S$ by definition.

**Method / project relationship:** Squares coordinates retain exact integer reconstruction.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 2–3, §§1, 3.

#### PR-048-013 — Squares factor ordering

**Classification:** Universal exact conditional theorem.

**Statement:** $1\le Y_S(N)\le\sqrt N\le Z_S(N)$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** $Y_S\le\sqrt N$ by construction, so $Z_S=N/Y_S\ge\sqrt N$.

**Method / project relationship:** Square frontier gives lower/upper balanced factor coordinates.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.

#### PR-048-014 — Squares diagonal characterization

**Classification:** Universal exact conditional theorem.

**Statement:** $Y_S(N)=Z_S(N)\iff N$ is a perfect square.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** Equality and reconstruction give $N=Y_S^2$; for $N=t^2$, the divisor $t$ is maximal at the square root.

**Method / project relationship:** Canonical square detector and semiprime rail endpoint.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.

#### PR-048-015 — Squares prime coordinate

**Classification:** Universal exact conditional theorem.

**Statement:** $S(p)=(p,1,p)$.

**Hypotheses / scope:** $p$ is prime.

**Arithmetic derivation / reported evidence:** The only positive divisor of $p$ at most $\sqrt p$ is $1$.

**Method / project relationship:** Distinguishes prime Squares state from its Unit state.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 2–3, §§1–3.

#### PR-048-016 — Semiprime Unit-Squares coincidence

**Classification:** Universal exact conditional theorem.

**Statement:** $Y_U(pq)=Y_S(pq)=p$ and $Z_U(pq)=Z_S(pq)=q$.

**Hypotheses / scope:** $p\le q$ are primes.

**Arithmetic derivation / reported evidence:** Every divisor of the semiprime $pq$ below its square root is among $1,p$, and $p\le\sqrt{pq}$.

**Method / project relationship:** Identifies semiprime cells consistently across both factor processions.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.1.

#### PR-048-017 — Inverse Procession

**Classification:** Exact mathematical definition.

**Statement:** $I(N)=(N,N/\operatorname{LPF}(N),\operatorname{LPF}(N))$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** Unit cofactor and owner coordinates are exchanged.

**Method / project relationship:** Owner-plane representation and disjoint first-owner fibers.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §4.

#### PR-048-018 — Inverse product reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $Y_I(N)Z_I(N)=N$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** The two nonbase Inverse coordinates are the Unit factors in reversed order.

**Method / project relationship:** Preserves complete multiplicative data under coordinate swap.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §4.

#### PR-048-019 — Inverse as coordinate permutation

**Classification:** Universal exact conditional theorem.

**Statement:** $(Y_I(N),Z_I(N))=(Z_U(N),Y_U(N))$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** Compare the definitions of $U$ and $I$.

**Method / project relationship:** Typed equivalence of Unit and Inverse state encodings.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 2, 4, §§2, 4.

#### PR-048-020 — Inverse prime and square states

**Classification:** Universal exact conditional theorem.

**Statement:** $I(p)=(p,1,p)$ and $I(p^2)=(p^2,p,p)$.

**Hypotheses / scope:** $p$ is prime.

**Arithmetic derivation / reported evidence:** Insert the least-prime-factor values $p$ for $p$ and $p^2$.

**Method / project relationship:** Prime cofactor floor and diagonal owner-plane coordinates.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §4.

### Prime-free least-factor reconstruction and first-owner partitions

#### PR-048-021 — Square-root trial-divisor domain

**Classification:** Exact mathematical definition.

**Statement:** $D_N=\{d\in\mathbb Z:2\le d\le\lfloor\sqrt N\rfloor\}$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** This is the declared finite all-integer trial range.

**Method / project relationship:** Prime-free sieve/Unit construction.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.1.

#### PR-048-022 — Trial zero support

**Classification:** Exact mathematical definition.

**Statement:** $Z_N=\{d\in D_N:N\bmod d=0\}$.

**Hypotheses / scope:** $N\ge2$.

**Arithmetic derivation / reported evidence:** Modular zero support records all eligible divisors.

**Method / project relationship:** All-integer modular route to Unit and Squares.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.1.

#### PR-048-023 — Least nonunit divisor is prime

**Classification:** Universal exact conditional theorem.

**Statement:** For composite $N\ge4$, the least integer divisor $d>1$ is prime.

**Hypotheses / scope:** $N$ is composite and $d$ is its least positive divisor greater than $1$.

**Arithmetic derivation / reported evidence:** A composite $d$ would have a strictly smaller nonunit divisor of $N$.

**Method / project relationship:** Derives owner-prime stage labels from unlabelled integer stages.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.1.

#### PR-048-024 — Composite square-root divisor

**Classification:** Universal exact conditional theorem.

**Statement:** Every composite $N\ge4$ has a prime divisor $p\le\sqrt N$.

**Hypotheses / scope:** $N$ is composite.

**Arithmetic derivation / reported evidence:** In $N=ab$ with $1<a\le b$, $a\le\sqrt N$ and its least prime divisor is also at most $\sqrt N$.

**Method / project relationship:** Finite primality completion and owner horizon.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

#### PR-048-025 — Prime-free Unit first-zero constructor

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{LPF}(N)=\min Z_N$ when $Z_N\ne\varnothing$, and $\operatorname{LPF}(N)=N$ when $Z_N=\varnothing$.

**Hypotheses / scope:** $N\ge2$ and $D_N,Z_N$ as above.

**Arithmetic derivation / reported evidence:** Composite numbers have a least prime divisor in the square-root scan; primes have zero support empty over this proper range.

**Method / project relationship:** Exact reconstruction of Unit from all-integer modular residues.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 2, §2.1.

#### PR-048-026 — Trial zero-support primality criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $N$ is prime $\iff Z_N=\varnothing$.

**Hypotheses / scope:** $N\ge2$ with complete square-root trial domain.

**Arithmetic derivation / reported evidence:** A composite has a divisor in the range; a prime has only unit and self divisors.

**Method / project relationship:** Finite primality certificate used in the prime-free stage generator.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 2–3, §§2.1, 3.2.

#### PR-048-027 — Squares selector from complete divisor support

**Classification:** Universal exact conditional theorem.

**Statement:** $Y_S(N)=\max(\{1\}\cup Z_N)$.

**Hypotheses / scope:** $N\ge2$ and the trial support $Z_N$ is complete through $\sqrt N$.

**Arithmetic derivation / reported evidence:** The Squares selector chooses the greatest divisor at or below the square root, including the unit divisor.

**Method / project relationship:** First-zero/last-zero common construction for Unit and Squares.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 2–3, §§2.1, 3.

#### PR-048-028 — Finite composite first-owner layer

**Classification:** Exact mathematical definition.

**Statement:** $E_d(n)=\{m:2\le m\le n,\ m\text{ composite},\ d\mid m,\ \forall j\ (2\le j<d\Rightarrow j\nmid m)\}$.

**Hypotheses / scope:** $n\ge2$, integer stage $d\ge2$.

**Arithmetic derivation / reported evidence:** Each composite state is indexed by its smallest nonunit divisor.

**Method / project relationship:** Canonical all-integer first-owner fibers and stage accounting.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §2.2.

#### PR-048-029 — Owner-stage primality

**Classification:** Universal exact conditional theorem.

**Statement:** $m\in E_d(n)\Longrightarrow d=\operatorname{LPF}(m)$ and $d$ is prime.

**Hypotheses / scope:** $E_d(n)$ is the complete first-divisor layer.

**Arithmetic derivation / reported evidence:** By construction $d$ is the smallest nonunit divisor of $m$.

**Method / project relationship:** Identifies prime stages from nonempty proper-owner layers.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §2.2.

#### PR-048-030 — Nonempty first-owner stage criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $E_d(n)\ne\varnothing\iff d$ is prime and $d^2\le n$.

**Hypotheses / scope:** $n\ge2$; $E_d(n)$ uses composite entries and complete all-integer first-divisor stages.

**Arithmetic derivation / reported evidence:** Every number first-owned by $d$ is at least $d^2$; the witness $d^2$ belongs to $E_d(n)$ for prime $d$.

**Method / project relationship:** Sharpens the source’s prime-stage assertion to the finite-range square-activation boundary.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 3, 7, §§2.2, 10.

#### PR-048-031 — Owner partition uniqueness

**Classification:** Universal exact conditional theorem.

**Statement:** $E_d(n)\cap E_e(n)=\varnothing$ whenever $d\ne e$.

**Hypotheses / scope:** $E_d(n)$ and $E_e(n)$ use least-divisor first ownership.

**Arithmetic derivation / reported evidence:** A composite has a unique smallest divisor greater than one.

**Method / project relationship:** Overlap-free owner accounting for OMC and Track C.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §2.2.

#### PR-048-032 — Composite partition by all-integer owners

**Classification:** Universal exact conditional theorem.

**Statement:** $\{m:2\le m\le n,\ m\text{ composite}\}=\bigsqcup_{d\ge2}E_d(n)$.

**Hypotheses / scope:** $n\ge2$ and owner stages include every possible least divisor.

**Arithmetic derivation / reported evidence:** Every composite has a unique least prime factor.

**Method / project relationship:** Exact disjoint sieve-owner decomposition.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 3–4, §§2.2, 4.1.

#### PR-048-033 — Square-root cutoff completeness

**Classification:** Universal exact conditional theorem.

**Statement:** Trial stages $2\le d\le\lfloor\sqrt n\rfloor$ identify the least owner of every composite $m\le n$.

**Hypotheses / scope:** $n\ge2$ and the scan includes every integer stage through $\lfloor\sqrt n\rfloor$.

**Arithmetic derivation / reported evidence:** $\operatorname{LPF}(m)\le\sqrt m\le\sqrt n$.

**Method / project relationship:** Finite execution horizon for exact owner-first filtering.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §2.2.

#### PR-048-034 — Least-owner square activation

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{LPF}(N)=q$ and $N$ composite imply $N\ge q^2$.

**Hypotheses / scope:** $q$ is prime.

**Arithmetic derivation / reported evidence:** Write $N=qk$; minimal ownership forces each prime factor of $k$ to be at least $q$, so $k\ge q$.

**Method / project relationship:** Exact lower clipping of first-owner stages in HPC and Flicker.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

#### PR-048-035 — Square activation equality witness

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{LPF}(q^2)=q$.

**Hypotheses / scope:** $q$ is prime.

**Arithmetic derivation / reported evidence:** $q^2=q\cdot q$ and every prime divisor equals $q$.

**Method / project relationship:** First reachable composite on an LPF owner plane.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

#### PR-048-036 — New square-frontier band

**Classification:** Exact mathematical definition.

**Statement:** For anchor $A>0$ and integer segment $j\ge0$, the square-activation band is $\{q\text{ prime}:jA\le q^2<(j+1)A\}$.

**Hypotheses / scope:** $A>0$, $j\ge0$.

**Arithmetic derivation / reported evidence:** It records prime squares crossing the declared block.

**Method / project relationship:** New first-owner frontier in factorial WaveSet analysis.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

#### PR-048-037 — Square-frontier index interval

**Classification:** Universal exact conditional theorem.

**Statement:** $jA\le q^2<(j+1)A\iff\sqrt{jA}\le q<\sqrt{(j+1)A}$.

**Hypotheses / scope:** $q,A$ are positive, $j\ge0$.

**Arithmetic derivation / reported evidence:** The square-root map is increasing on nonnegative reals.

**Method / project relationship:** Exact prime-activation phase clipping.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

#### PR-048-038 — Square-frontier width identity

**Classification:** Universal exact arithmetic.

**Statement:** $\sqrt{(j+1)A}-\sqrt{jA}=\dfrac{\sqrt A}{\sqrt{j+1}+\sqrt j}$.

**Hypotheses / scope:** $A>0$, $j\ge0$.

**Arithmetic derivation / reported evidence:** Rationalize the difference of square roots.

**Method / project relationship:** Flicker frontier width formula.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

#### PR-048-039 — Shrinking real square-frontier width

**Classification:** Universal exact conditional theorem.

**Statement:** The real width $\sqrt A/(\sqrt{j+1}+\sqrt j)$ strictly decreases as $j$ increases.

**Hypotheses / scope:** $A>0$, integer $j\ge0$.

**Arithmetic derivation / reported evidence:** The denominator grows strictly with $j$.

**Method / project relationship:** Deterministic inherited/frontier owner-band geometry.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

### Inverse owner planes and finite LPF–GPF rails

#### PR-048-040 — Least-prime owner fiber

**Classification:** Exact mathematical definition.

**Statement:** $B_p=\{m\in\mathcal C:\operatorname{LPF}(m)=p\}$ for a specified finite composite-state universe $\mathcal C$.

**Hypotheses / scope:** $p$ prime and $\mathcal C$ contains positive composite integers.

**Arithmetic derivation / reported evidence:** The fixed Inverse owner coordinate is $p$.

**Method / project relationship:** Owner-plane slicing and source/physical owner tables.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §4.1.

#### PR-048-041 — Distinct owner planes are disjoint

**Classification:** Universal exact conditional theorem.

**Statement:** $B_p\cap B_q=\varnothing$ for distinct primes $p,q$.

**Hypotheses / scope:** First-owner fibers use canonical $\operatorname{LPF}$.

**Arithmetic derivation / reported evidence:** Uniqueness of the least prime factor assigns each state to one plane.

**Method / project relationship:** One-credit first-owner obstruction ledger.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §4.1.

#### PR-048-042 — Owner planes cover composites

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathcal C=\bigsqcup_{p\text{ prime}} B_p$.

**Hypotheses / scope:** $\mathcal C$ is the declared composite universe.

**Arithmetic derivation / reported evidence:** Every composite has exactly one least prime factor.

**Method / project relationship:** MUR/OMC first-owner and signed-stage cardinalities.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §4.1.

#### PR-048-043 — Semiprime LPF–GPF coordinate

**Classification:** Exact mathematical definition.

**Statement:** $N=qs$ with prime $q\le s$ is represented in the semiprime plane by $(q,s)=(\operatorname{LPF}(N),\operatorname{GPF}(N))$.

**Hypotheses / scope:** $N$ has exactly two prime factors counted with multiplicity.

**Arithmetic derivation / reported evidence:** The ordered factor pair uniquely specifies $N$.

**Method / project relationship:** Track C LPF columns and GPF rail indexing.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.

#### PR-048-044 — Semiprime GPF/LPF reconstruction

**Classification:** Universal exact conditional theorem.

**Statement:** $N=\operatorname{LPF}(N)\operatorname{GPF}(N)$.

**Hypotheses / scope:** $N$ is semiprime.

**Arithmetic derivation / reported evidence:** Its two prime factors are exactly the smallest and largest factors, counted with multiplicity.

**Method / project relationship:** Exact two-axis semiprime decoding.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.

#### PR-048-045 — Fixed-largest-prime mixed rail

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{Rail}(P_n)=\{P_iP_n:1\le i<n\}$ for ordered primes $P_1<P_2<\cdots<P_n$.

**Hypotheses / scope:** $n\ge1$.

**Arithmetic derivation / reported evidence:** The largest prime factor is held fixed while the smaller prime index varies.

**Method / project relationship:** Finite GPF rail used in semiprime capacity controls.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.1.

#### PR-048-046 — Fixed-GPF rail completeness

**Classification:** Universal exact conditional theorem.

**Statement:** A mixed semiprime $N$ has $\operatorname{GPF}(N)=P_n$ exactly when $N=P_iP_n$ for a unique $i<n$.

**Hypotheses / scope:** $N$ has two distinct prime factors, indexed by the ordered prime sequence.

**Arithmetic derivation / reported evidence:** Factor uniqueness gives the smaller prime $P_i$ and fixed greater factor $P_n$.

**Method / project relationship:** Exact enumeration of physical mixed-semiprime rail cells.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.1.

#### PR-048-047 — Fixed-GPF mixed-rail cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** $|\operatorname{Rail}(P_n)|=n-1$.

**Hypotheses / scope:** $P_1<\cdots<P_n$ are distinct ordered primes.

**Arithmetic derivation / reported evidence:** The map $i\mapsto P_iP_n$ is injective for $1\le i<n$.

**Method / project relationship:** Finite rail capacity with a closed cardinality.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.1.

#### PR-048-048 — Distinct LPFs on fixed rail

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{LPF}(P_iP_n)=P_i$ for $i<n$, giving pairwise distinct LPF labels.

**Hypotheses / scope:** $P_i<P_n$ are primes.

**Arithmetic derivation / reported evidence:** For a product of two primes, the smaller factor is the LPF.

**Method / project relationship:** Rail/column coordinate compatibility.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.1.

#### PR-048-049 — Square-completed GPF rail

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{Rail}^{\square}(P_n)=\operatorname{Rail}(P_n)\cup\{P_n^2\}$.

**Hypotheses / scope:** $P_n$ is the fixed largest prime factor.

**Arithmetic derivation / reported evidence:** Adds the prime-square diagonal endpoint to the mixed rail.

**Method / project relationship:** Closed semiprime rail geometry including square degeneracy.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.1.

#### PR-048-050 — Complete fixed-GPF rail cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** $|\operatorname{Rail}^{\square}(P_n)|=n$.

**Hypotheses / scope:** $n\ge1$.

**Arithmetic derivation / reported evidence:** The square endpoint is distinct from the $n-1$ mixed products.

**Method / project relationship:** Exact finite size of the full semiprime GPF fiber.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.1.

#### PR-048-051 — Mixed-rail square cap

**Classification:** Universal exact conditional theorem.

**Statement:** $P_iP_n<P_n^2$ for $i<n$.

**Hypotheses / scope:** $P_i,P_n$ are positive primes with $P_i<P_n$.

**Arithmetic derivation / reported evidence:** Multiply $P_i<P_n$ by positive $P_n$.

**Method / project relationship:** Square-frontier bound on fixed GPF rail cells.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §5.2.

#### PR-048-052 — Diagonal GPF rail endpoint

**Classification:** Universal exact conditional theorem.

**Statement:** $P_nP_n=P_n^2$ and its LPF and GPF are both $P_n$.

**Hypotheses / scope:** $P_n$ is prime.

**Arithmetic derivation / reported evidence:** Prime-square factorization has the same least and greatest prime factor.

**Method / project relationship:** Square endpoint of each semiprime GPF rail.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 4, §§5.1–5.2.

#### PR-048-053 — Semiprime factor square-root bracket

**Classification:** Universal exact conditional theorem.

**Statement:** $q\le\sqrt{qs}\le s$, with both equalities exactly when $q=s$.

**Hypotheses / scope:** $q\le s$ are primes.

**Arithmetic derivation / reported evidence:** $q^2\le qs\le s^2$; square-root monotonicity gives the inequalities.

**Method / project relationship:** Geometric link of semiprime owner columns to the Procession of Squares.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 3, §3.2.

### Goldbach constant-sum factor rectangles and product bounds

#### PR-048-054 — Even-target mirrored endpoints

**Classification:** Exact mathematical definition.

**Statement:** $E=2M$, $L_R=M-R$ and $U_R=M+R$.

**Hypotheses / scope:** $E$ even, $M=E/2$, integer radius $R$ with declared positive endpoints.

**Arithmetic derivation / reported evidence:** The pair is centered at the midpoint $M$.

**Method / project relationship:** MUR radius coordinates and source/endpoints.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-055 — Reflected endpoint sum

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=E$.

**Hypotheses / scope:** $L_R=M-R$, $U_R=M+R$, $E=2M$.

**Arithmetic derivation / reported evidence:** Adding cancels the opposite radius offsets.

**Method / project relationship:** Constant-sum bridge from factor geometry to Goldbach.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-056 — Reflected endpoint product parabola

**Classification:** Universal exact arithmetic.

**Statement:** $L_RU_R=(M-R)(M+R)=M^2-R^2$.

**Hypotheses / scope:** $E=2M$ and $R$ is the midpoint radius.

**Arithmetic derivation / reported evidence:** Difference-of-squares expansion.

**Method / project relationship:** MUR product carrier and Track A parabolic geometry.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-057 — Prime-pair product witness

**Classification:** Exact mathematical definition.

**Statement:** For a prime pair $p+q=E$, the product witness is $C=pq$.

**Hypotheses / scope:** $p,q$ primes and $E$ even.

**Arithmetic derivation / reported evidence:** Products of two primes occupy semiprime plane cells.

**Method / project relationship:** Encodes additive prime pairs as semiprime factor rectangles.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-058 — Prime-pair Unit sum witness

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{LPF}(C)+\operatorname{GPF}(C)=E$ for $C=pq$ and $p+q=E$.

**Hypotheses / scope:** $p,q$ are primes, $C=pq$.

**Arithmetic derivation / reported evidence:** Least and greatest prime factors are $\min(p,q)$ and $\max(p,q)$.

**Method / project relationship:** Intersection of semiprime factor plane with constant-sum diagonal.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-059 — Constant-sum semiprime witness equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** For semiprime $C$, the equality $\operatorname{LPF}(C)+\operatorname{GPF}(C)=E$ is equivalent to a prime-pair representation of $E$ with product $C$.

**Hypotheses / scope:** $E$ is even and $C$ has precisely two prime factors counted with multiplicity.

**Arithmetic derivation / reported evidence:** Reconstruct $C$ from its ordered two prime factors and take their sum.

**Method / project relationship:** Geometric re-expression of a Goldbach witness via semiprime rails.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-060 — Full-gap product identity

**Classification:** Universal exact arithmetic.

**Statement:** $4C+G^2=E^2$ with $C=pq$, $E=p+q$, $G=q-p$.

**Hypotheses / scope:** $p,q$ are integers and $G$ is the signed full gap.

**Arithmetic derivation / reported evidence:** $4pq+(q-p)^2=(p+q)^2$.

**Method / project relationship:** Exact parabola/elliptic-section link for paired factor geometry.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-061 — Midpoint full-gap relation

**Classification:** Universal exact conditional theorem.

**Statement:** $G=2R$ for $p=M-R$ and $q=M+R$.

**Hypotheses / scope:** $p,q$ are ordered as lower and upper endpoints.

**Arithmetic derivation / reported evidence:** Subtract the endpoint formulas.

**Method / project relationship:** Crosses between MUR radius and semiprime gap coordinates.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.

#### PR-048-062 — Prime-pair product maximum

**Classification:** Universal exact conditional theorem.

**Statement:** $pq\le(E/2)^2=M^2$.

**Hypotheses / scope:** $p,q>0$ and $p+q=E=2M$.

**Arithmetic derivation / reported evidence:** $pq=M^2-((q-p)/2)^2$.

**Method / project relationship:** Square-balanced upper boundary for product witnesses.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.1.

#### PR-048-063 — Odd-prime witness product minimum

**Classification:** Universal exact conditional theorem.

**Statement:** $3(E-3)\le pq$.

**Hypotheses / scope:** $E\ge6$ is even, $p,q$ are odd primes and $p+q=E$.

**Arithmetic derivation / reported evidence:** $3\le p,q\le E-3$; the concave quadratic $t(E-t)$ attains its interval minimum at $t=3$ or $E-3$.

**Method / project relationship:** Finite lower boundary of the odd-prime product strip.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.1.

#### PR-048-064 — Odd-prime witness product strip

**Classification:** Universal exact conditional theorem.

**Statement:** $3(E-3)\le C\le M^2$.

**Hypotheses / scope:** $E\ge6$ even, $p,q$ odd primes with sum $E$, $M=E/2$, $C=pq$.

**Arithmetic derivation / reported evidence:** Combine the endpoint product lower and midpoint upper bounds.

**Method / project relationship:** Exact semiprime witness search region in the factor plane.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.1.

#### PR-048-065 — Witness-strip width identity

**Classification:** Universal exact arithmetic.

**Statement:** $M^2-3(E-3)=(E-6)^2/4$.

**Hypotheses / scope:** $E=2M$.

**Arithmetic derivation / reported evidence:** Substitute $M=E/2$ and expand the square.

**Method / project relationship:** Quantifies the product-geometry strip algebraically.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §6.1.

### Cube cutoff, Omega shells and exact finite inclusion-exclusion

#### PR-048-066 — Cube-safe endpoint domain

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal D(E,y)=\{n:2\le n<E,\text{ every prime factor of }n\text{ exceeds }y\}$.

**Hypotheses / scope:** $y\ge1$ integer and $E<(y+1)^3$.

**Arithmetic derivation / reported evidence:** The lower-prime sieve has been completed through $y$.

**Method / project relationship:** Physical domain for Track C cube-shell simplification.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.

#### PR-048-067 — Total prime-factor multiplicity

**Classification:** Exact mathematical definition.

**Statement:** $\Omega(n)=\sum_{p\text{ prime}}v_p(n)$.

**Hypotheses / scope:** $n\ge1$.

**Arithmetic derivation / reported evidence:** Counts prime factors with multiplicity.

**Method / project relationship:** Classifies prime and semiprime endpoint depth.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.

#### PR-048-068 — Cube cutoff factor-depth bound

**Classification:** Universal exact conditional theorem.

**Statement:** $n\in\mathcal D(E,y)\Longrightarrow\Omega(n)\in\{1,2\}$.

**Hypotheses / scope:** $2\le n<E<(y+1)^3$ and all prime factors of $n$ exceed integer $y$.

**Arithmetic derivation / reported evidence:** With three prime factors each at least $y+1$, one obtains $n\ge(y+1)^3$, outside the declared domain.

**Method / project relationship:** Restricts all filtered endpoints to prime or semiprime shells.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.

#### PR-048-069 — Prime-or-semiprime endpoint alternative

**Classification:** Universal exact conditional theorem.

**Statement:** Every $n\in\mathcal D(E,y)$ is prime when $\Omega(n)=1$ and semiprime when $\Omega(n)=2$.

**Hypotheses / scope:** The cube-safe domain hypotheses hold.

**Arithmetic derivation / reported evidence:** Total prime-factor multiplicity exactly characterizes these two factorization types.

**Method / project relationship:** Finite endpoint-type reduction for physical and source-oriented Track C.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.

#### PR-048-070 — Omega product additivity

**Classification:** Universal exact arithmetic.

**Statement:** $\Omega(ab)=\Omega(a)+\Omega(b)$.

**Hypotheses / scope:** $a,b\ge1$.

**Arithmetic derivation / reported evidence:** Valuations are additive: $v_p(ab)=v_p(a)+v_p(b)$; sum over primes.

**Method / project relationship:** Connects paired endpoint factor depth to the MUR product carrier.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-071 — Cube-safe mirrored-pair universe

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal A_{\mathrm{cube}}$ is the declared finite set of mirrored pairs $(L_R,U_R)$ with both endpoints in $\mathcal D(E,y)$.

**Hypotheses / scope:** $E$ even and $E<(y+1)^3$; parity and endpoint conventions are fixed.

**Arithmetic derivation / reported evidence:** The product universe is conditioned on both endpoints surviving lower-prime filtering.

**Method / project relationship:** Explicit population for PP/PS/SS and IE4 accounting.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-072 — PP shell

**Classification:** Exact mathematical definition.

**Statement:** $PP$ counts cube-safe mirrored pairs with both endpoints prime.

**Hypotheses / scope:** Pairs lie in $\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** Both endpoints have $\Omega=1$.

**Method / project relationship:** Goldbach survivor states in cube-safe coordinates.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-073 — PS shell

**Classification:** Exact mathematical definition.

**Statement:** $PS$ counts cube-safe mirrored pairs with exactly one prime endpoint and one semiprime endpoint, including either orientation.

**Hypotheses / scope:** Pairs lie in $\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** The endpoint multiplicity types are $(1,2)$ or $(2,1)$.

**Method / project relationship:** One-rail obstruction population.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-074 — SS shell

**Classification:** Exact mathematical definition.

**Statement:** $SS$ counts cube-safe mirrored pairs with two semiprime endpoints.

**Hypotheses / scope:** Pairs lie in $\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** Both endpoints have $\Omega=2$.

**Method / project relationship:** Two-rail compatibility and generic/degenerate Track C capacity.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-075 — PP product multiplicity

**Classification:** Universal exact conditional theorem.

**Statement:** $\Omega(L_RU_R)=2$ exactly for the $PP$ shell.

**Hypotheses / scope:** $(L_R,U_R)\in\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** Two endpoint multiplicities from $\{1,2\}$ sum to $2$ exactly when both are $1$.

**Method / project relationship:** Product-based recognition of paired Goldbach states.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-076 — PS product multiplicity

**Classification:** Universal exact conditional theorem.

**Statement:** $\Omega(L_RU_R)=3$ exactly for the $PS$ shell.

**Hypotheses / scope:** $(L_R,U_R)\in\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** In $\{1,2\}^2$, sum $3$ corresponds to endpoint types $(1,2)$ and $(2,1)$.

**Method / project relationship:** One-semiprime shell detection via Omega product.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-077 — SS product multiplicity

**Classification:** Universal exact conditional theorem.

**Statement:** $\Omega(L_RU_R)=4$ exactly for the $SS$ shell.

**Hypotheses / scope:** $(L_R,U_R)\in\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** The only endpoint type sum $4$ within $\{1,2\}^2$ is $(2,2)$.

**Method / project relationship:** Two-semiprime shell detection via Omega product.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-078 — Cube-safe shell partition

**Classification:** Universal exact arithmetic.

**Statement:** $|\mathcal A_{\mathrm{cube}}|=PP+PS+SS$.

**Hypotheses / scope:** The three shell counts use the same complete cube-safe mirrored-pair universe.

**Arithmetic derivation / reported evidence:** Each pair has exactly one of the three endpoint multiplicity combinations.

**Method / project relationship:** Exact Track C finite candidate/obstruction accounting.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.1.

#### PR-048-079 — Distinct tail zero-fiber depth

**Classification:** Exact mathematical definition.

**Statement:** $m(R)$ is the number of distinct *proper* tail prime obstructions of a cube-safe pair, across both endpoints.

**Hypotheses / scope:** $(L_R,U_R)\in\mathcal A_{\mathrm{cube}}$; only prime divisors strictly smaller than their respective endpoints count as proper obstructions.

**Arithmetic derivation / reported evidence:** Prime endpoints contribute zero proper composite obstructions; semiprime endpoints contribute one or two distinct prime obstructions.

**Method / project relationship:** Incidence depth for terminating paired inclusion-exclusion.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

#### PR-048-080 — Paired tail owner multiplicity cap

**Classification:** Universal exact conditional theorem.

**Statement:** $0\le m(R)\le4$.

**Hypotheses / scope:** $(L_R,U_R)\in\mathcal A_{\mathrm{cube}}$.

**Arithmetic derivation / reported evidence:** Each of the two endpoints has at most two prime factors counted with multiplicity.

**Method / project relationship:** Exact maximum IE depth four in cube-safe paired geometry.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 5–6, §§7.2, 8.

#### PR-048-081 — Tail incidence moments

**Classification:** Exact mathematical definition.

**Statement:** $C_m$ counts cube-safe pairs with exactly $m$ distinct tail primes, and $H_j:=\sum_{m=0}^4{m\choose j}C_m$.

**Hypotheses / scope:** $0\le j\le4$ and the same cube-safe universe is used for every moment.

**Arithmetic derivation / reported evidence:** $\binom mj$ counts $j$-fold choices among the $m$ tail-prime incidences of a pair.

**Method / project relationship:** Exact Bonferroni / overlap moment ledger.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

#### PR-048-082 — Zero-incidence PP equality

**Classification:** Universal exact conditional theorem.

**Statement:** $C_0=PP$.

**Hypotheses / scope:** $m(R)$ counts proper tail composite obstructions, with complete lower-prime filtering and the cube-safe prime/semiprime endpoint classification.

**Arithmetic derivation / reported evidence:** A prime endpoint has zero proper prime divisors, while a semiprime endpoint has at least one; both endpoints have zero proper incidences exactly in the PP shell.

**Method / project relationship:** Owner/properness-aware IE4 extraction of surviving PP.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

#### PR-048-083 — Order-four PP extraction

**Classification:** Universal exact conditional theorem.

**Statement:** $PP=H_0-H_1+H_2-H_3+H_4$.

**Hypotheses / scope:** $m(R)$ counts distinct proper tail-obstruction primes per pair, $m(R)\le4$, and $H_j=\sum_{m=0}^4\binom mjC_m$.

**Arithmetic derivation / reported evidence:** For each integer $m\ge0$, $\sum_{j=0}^m(-1)^j\binom mj$ equals $1$ at $m=0$ and $0$ for $m\ge1$.

**Method / project relationship:** Terminating exact inclusion-exclusion of the paired composite obstruction union.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

#### PR-048-084 — Order-four obstruction extraction

**Classification:** Universal exact conditional theorem.

**Statement:** $PS+SS=H_1-H_2+H_3-H_4$.

**Hypotheses / scope:** The proper tail-obstruction depth counts every composite endpoint owner, and $m(R)\le4$.

**Arithmetic derivation / reported evidence:** Subtract the PP identity from $H_0=PP+PS+SS$.

**Method / project relationship:** Exact cube-safe obstruction population by finite moments.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

#### PR-048-085 — Higher incidence moments vanish

**Classification:** Universal exact conditional theorem.

**Statement:** $H_j=0$ for all integers $j\ge5$.

**Hypotheses / scope:** Every cube-safe pair has at most four distinct applicable proper tail-prime obstructions.

**Arithmetic derivation / reported evidence:** $\binom mj=0$ when $j>m$ and $m\le4$.

**Method / project relationship:** Finite truncation boundary for paired cube IE.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

### SS degeneracy, generic H4 geometry and target descent

#### PR-048-086 — Ordered two-semiprime rails

**Classification:** Exact mathematical definition.

**Statement:** $L_R=q_1s_1$ and $U_R=q_2s_2$ with $q_i\le s_i$ primes for $i=1,2$.

**Hypotheses / scope:** $(L_R,U_R)$ lies in the cube-safe SS shell.

**Arithmetic derivation / reported evidence:** Each endpoint has a unique ordered pair of prime factors.

**Method / project relationship:** Combined LPF columns / GPF rails for paired-capacity analysis.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

#### PR-048-087 — Generic four-factor SS population

**Classification:** Exact mathematical definition.

**Statement:** $H_4$ counts SS pairs with four distinct proper tail prime factors across their two semiprime endpoints.

**Hypotheses / scope:** Both endpoints lie in the cube-safe semiprime shell and prime-square cases are separated.

**Arithmetic derivation / reported evidence:** The four prime factors are pairwise distinct in the generic case.

**Method / project relationship:** Residual four-factor Track C capacity cell.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

#### PR-048-088 — Degenerate SS population

**Classification:** Exact mathematical definition.

**Statement:** $\mathrm{DegSS}:=SS-H_4$.

**Hypotheses / scope:** $H_4$ is a subpopulation of the same SS shell.

**Arithmetic derivation / reported evidence:** Cardinality difference partitions generic and degenerate states.

**Method / project relationship:** Capacity credit for square endpoints and shared-factor cells.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

#### PR-048-089 — Prime-square endpoint degeneracy

**Classification:** Universal exact conditional theorem.

**Statement:** If $L_R=q^2$ or $U_R=q^2$ for prime $q$ in an SS pair, the pair belongs to $\mathrm{DegSS}$.

**Hypotheses / scope:** The cube-safe SS shell and four-distinct-factor generic definition are used.

**Arithmetic derivation / reported evidence:** A prime-square endpoint contributes one distinct prime to the factor union.

**Method / project relationship:** Rail-diagonal SS degeneracy classification.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

#### PR-048-090 — Shared-factor degeneracy

**Classification:** Universal exact conditional theorem.

**Statement:** If a prime $r$ divides both semiprime endpoints of an SS pair, the pair belongs to $\mathrm{DegSS}$.

**Hypotheses / scope:** Paired SS endpoint factorizations are complete.

**Arithmetic derivation / reported evidence:** Sharing one prime reduces the number of distinct factors in the two-rail union below four.

**Method / project relationship:** Resonant SS coalescence classification.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

#### PR-048-091 — Complete SS degeneracy alternative

**Classification:** Universal exact conditional theorem.

**Statement:** An SS pair belongs to $\mathrm{DegSS}$ exactly when at least one endpoint is a prime square or a prime divides both endpoints.

**Hypotheses / scope:** Each endpoint is a semiprime with two prime factors counted with multiplicity.

**Arithmetic derivation / reported evidence:** Four factors are distinct exactly when the two within-endpoint pairs are distinct and their prime supports are disjoint.

**Method / project relationship:** Exact square-endpoint/shared-prime case split for H4 refinement.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

#### PR-048-092 — Shared factor divides target

**Classification:** Universal exact conditional theorem.

**Statement:** $r\mid L_R$ and $r\mid U_R$ imply $r\mid E$.

**Hypotheses / scope:** $L_R+U_R=E$ and $r$ prime.

**Arithmetic derivation / reported evidence:** Any common divisor divides the sum.

**Method / project relationship:** Target resonance condition for degenerate SS owner pairs.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.1.

#### PR-048-093 — Shared factor reduced sum

**Classification:** Universal exact conditional theorem.

**Statement:** If $L_R=ra$, $U_R=rb$, then $a+b=E/r$.

**Hypotheses / scope:** $r\mid L_R,U_R$ with $E=L_R+U_R$.

**Arithmetic derivation / reported evidence:** Factor $r$ from the endpoint sum and divide by positive $r$.

**Method / project relationship:** Semiprime rail descent into a smaller target pair.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.1.

#### PR-048-094 — Semiprime shared-factor cofactor primes

**Classification:** Universal exact conditional theorem.

**Statement:** $a$ and $b$ are primes when $L_R=ra$, $U_R=rb$ are semiprimes and $r$ is a common prime divisor.

**Hypotheses / scope:** $L_R,U_R$ each have exactly two prime factors counted with multiplicity.

**Arithmetic derivation / reported evidence:** Extracting one prime factor from a semiprime leaves one prime factor.

**Method / project relationship:** Certifies the reduced pair as a prime pair in shared-factor SS descent.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.1.

#### PR-048-095 — Reduced-target evenness and decrease

**Classification:** Universal exact conditional theorem.

**Statement:** $E/r$ is an even positive integer smaller than $E$.

**Hypotheses / scope:** $E$ is even, $L_R,U_R$ are positive odd semiprimes, and their common prime factor $r$ is odd with $r>1$.

**Arithmetic derivation / reported evidence:** An odd divisor of an even integer has even quotient; division by $r>1$ strictly decreases the positive target.

**Method / project relationship:** Exact even-target descent relation for resonant SS rails.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.1.

#### PR-048-096 — Generic H4 as nondegenerate SS count

**Classification:** Universal exact conditional theorem.

**Statement:** $H_4=SS-\mathrm{DegSS}$.

**Hypotheses / scope:** Generic and degenerate SS are disjoint and exhaust the SS population.

**Arithmetic derivation / reported evidence:** Rearrange the cardinality partition.

**Method / project relationship:** Quantifies residual nondegenerate capacity after owner-rail exclusion.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §8.

### Source-reported formal infrastructure and finite exact validations

#### PR-048-097 — First-owner accounting formal infrastructure

**Classification:** Source-reported formal validation.

**Statement:** The reference reports FiberSpace first-owner and stage-loss formal infrastructure using pairwise-disjoint LPF ownership fibers.

**Hypotheses / scope:** Source report as of October 5, 2026; historical compiled checkpoint provenance.

**Arithmetic derivation / reported evidence:** Formal status is reported in the assigned reference under its evidence vocabulary.

**Method / project relationship:** Formal owner-union and physical telescope backends for MUR/OMC/Track C.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 1, 4, §§4.1, 9.

#### PR-048-098 — Six-target GPF pivot reconstruction audit

**Classification:** Source-reported finite validation.

**Statement:** The six promoted Step-13 hard targets were reported with zero LPF/GPF rail pivot-phase failures and agreement with cube/bulk partitions.

**Hypotheses / scope:** Exactly the six hard targets in the recorded Step-13 audit.

**Arithmetic derivation / reported evidence:** Source-reported agreement across independent finite representations.

**Method / project relationship:** HPC consistency of owner–rail / modular phase bridges.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §9.1.

#### PR-048-099 — Million-target IE4 integer ledger

**Classification:** Source-reported finite validation.

**Statement:** At $E=1{,}000{,}000$, the recorded tuple $(H_0,H_1,H_2,H_3,H_4)=(12{,}843,18{,}098,15{,}481,6{,}432,1{,}608)$ gives $PP=5{,}402$.

**Hypotheses / scope:** The recorded $E=1{,}000{,}000$ cube-safe IE4 audit population.

**Arithmetic derivation / reported evidence:** $12{,}843-18{,}098+15{,}481-6{,}432+1{,}608=5{,}402$.

**Method / project relationship:** Finite witness for exact terminating paired IE identity.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), pp. 5–6, §§7.2, 9.1.

#### PR-048-100 — V13 terminating IE4 hard-target audit

**Classification:** Source-reported finite validation.

**Statement:** The V13 cube-rail program reported exact order-four inclusion-exclusion agreement across its promoted hard-target set.

**Hypotheses / scope:** Promoted finite V13 target set as described in the reference.

**Arithmetic derivation / reported evidence:** Independent moment-based and direct PP counts were compared in the reported audit.

**Method / project relationship:** Finite regression for Track C cube-shell accounting.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 5, §7.2.

#### PR-048-101 — Shared-factor resonant controls

**Classification:** Source-reported finite validation.

**Statement:** The source reports deliberately resonant control targets of form $E=2q^2$ exercising the shared-factor branch of the SS classification.

**Hypotheses / scope:** Recorded finite resonant target controls.

**Arithmetic derivation / reported evidence:** Resonance and prime-square rail cases were included in the degeneracy stress matrix.

**Method / project relationship:** HPC tests for SS degeneracy and shared-factor descent.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §9.1.

#### PR-048-102 — Cross-coordinate V6–V14 audit chain

**Classification:** Source-reported finite validation.

**Statement:** The recorded V6–V14 finite matrix maintained equality among direct radius classification, LPF fibers, modular phases, first-owner stages, cube shells, GPF rails and degenerate-SS classifications.

**Hypotheses / scope:** The finite validation matrix described in the October 5 reference.

**Arithmetic derivation / reported evidence:** Independent exact reconstruction paths were cross-checked in the source-reported HPC program.

**Method / project relationship:** Execution semantics for compact factor/owner/phase representations.

**Source:** [S01](https://drive.google.com/file/d/14xCj37TJ2CFWQy6UqEP3E0aGfICsWa1C/view), p. 6, §9.1.

## Source evidence notes

- **Mathematical reach:** universal identities and conditional theorems apply to the full integer domain stated in each record. The first-owner and semiprime rail laws are exact for arbitrary finite bounds and all eligible primes.
- **Finite source evidence:** the recorded Step-13, V13 and V6–V14 validations retain their declared finite run scopes; the million-target numerical identity is independently evaluable from the five published integers.
- **Cube-domain typing:** all PP/PS/SS and IE4 formulas use the pair universe with both endpoints prime or semiprime after the specified lower-factor cutoff. Proper tail incidence counts composites by strict prime divisors.
- **Geometry-to-proof relationships:** the same arithmetic maps connect the original factor rectangles to first-owner MUR/OMC accounting, LPF/GPF Track C rail cells, and exact finite HPC checks.
- **Formal checkpoint provenance:** source-reported Lean infrastructure is registered under its historical evidence class. The assigned volume supplies arithmetic identities directly and finite audit descriptions for the cited validations.

**Next assigned batch:** Batch 049 — `5UP_CRT_Full_Modular_Wave_Prefix_Shear_Lighthouse_Reference_2026-10-05.pdf`.
