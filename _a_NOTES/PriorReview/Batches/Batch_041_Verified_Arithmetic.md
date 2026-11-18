# Batch 041 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 041  
**Source files:** 1 PDF  
**Catalogued source size:** 263,754 bytes  
**Source date:** 2026-10-05  
**Record namespace:** `PR-041-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_MUR_HPC_Crossover_Research_Architecture_2026-10-05.pdf](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view) | `checkpoint_2026-10-05/` | 263,754 | 8 |

## Evidence classes

- **Exact mathematical definition:** a source-specified arithmetic state, index, owner, mask, or execution coordinate.
- **Universal exact arithmetic:** an identity established by direct arithmetic in its stated domain.
- **Universal exact conditional theorem:** a proven implication, equivalence, decomposition, or cardinality statement with explicit hypotheses and a derivation.
- **Source-reported formal validation:** a formal/compiled infrastructure claim reported by the reference within its identified kernel-line scope.
- **Source-reported finite-exact validation:** a finite audit or fixed-input arithmetic fixture reported in the source, with its stated finite scope.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 13 |
| Universal exact arithmetic | 9 |
| Universal exact conditional theorem | 35 |
| Source-reported formal validation | 3 |
| Source-reported finite-exact validation | 5 |
| **Total** | **65** |

## Numbered mathematical records


### Physical MUR domain and first-owner semantics

#### PR-041-001 — Midpoint physical row

**Classification:** Exact mathematical definition.

**Statement:** For an even target $E=2M$ and an admissible radius $R$, define $L_R=M-R$ and $U_R=M+R$.

**Hypotheses / audit scope:** Integers $M$, $R$ in the declared parity-valid physical domain.

**Derivation / reported evidence:** The source defines paired rows by their reflected endpoints.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-002 — Proper prime incidence

**Classification:** Exact mathematical definition.

**Statement:** For prime $p$, a proper incidence at endpoint $x$ is $p\mid x$ with $p<x$; a row is properly hit if either endpoint has such an incidence.

**Hypotheses / audit scope:** Positive integer endpoint $x$ and prime stage $p$.

**Derivation / reported evidence:** The proper-divisor policy excludes equality $p=x$, distinguishing prime endpoints from composite obstructions.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-003 — Physical row incidence set

**Classification:** Exact mathematical definition.

**Statement:** $I_E(R)=\{p\text{ prime}:p\mid L_R,\ p<L_R\ \text{or}\ p\mid U_R,\ p<U_R\}$.

**Hypotheses / audit scope:** Both endpoints positive; proper-incidence convention.

**Derivation / reported evidence:** Collects all distinct prime-stage proper hits of a physical row, retaining later incidences.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-004 — Global physical first owner

**Classification:** Exact mathematical definition.

**Statement:** $o_E(R)=\min I_E(R)$ for $I_E(R)\ne\varnothing$; the owner is undefined for an unhit row.

**Hypotheses / audit scope:** Physical row with its proper-hit set.

**Derivation / reported evidence:** Minimum proper obstructing prime is the canonical first owner.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-005 — Physical incidence depth

**Classification:** Exact mathematical definition.

**Statement:** $d_E(R)=|I_E(R)|$.

**Hypotheses / audit scope:** Physical row with finite endpoints.

**Derivation / reported evidence:** Full incidence retains the distinct stage-hit population used for depth and intersection measurements.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-006 — Prime-stage survivor count

**Classification:** Exact mathematical definition.

**Statement:** At a prime stage $p$, write $C_{\mathrm{before}}$ for eligible survivors entering, $N_p$ for genuinely new proper hits, and $C_{\mathrm{after}}$ for survivors leaving the stage.

**Hypotheses / audit scope:** Fixed stage and finite candidate population.

**Derivation / reported evidence:** The source names these populations in its exact stage-accounting equations.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-007 — Distinct paired-ray number

**Classification:** Exact mathematical definition.

**Statement:** $\nu_p$ denotes the number of distinct residue classes of row/radius indices struck by the two endpoint congruences at prime $p$.

**Hypotheses / audit scope:** Odd prime $p$; midpoint radius convention.

**Derivation / reported evidence:** The ray enumerator collapses coincident left/right residue phases.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3–4, p. 3.

#### PR-041-008 — Scaled physical stage discrepancy

**Classification:** Exact mathematical definition.

**Statement:** $\Delta_p=pN_p-\nu_p C_{\mathrm{before}}$.

**Hypotheses / audit scope:** Odd prime stage $p$ and the same finite population on both terms.

**Derivation / reported evidence:** The source defines the signed stage discrepancy for exact accounting.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-009 — Minimum-owner merge

**Classification:** Exact mathematical definition.

**Statement:** For prime-stage labels $a,b$ or absent state $\bot$, set $a\sqcap b=\min(a,b)$, $\bot\sqcap a=a$, and $a\sqcap\bot=a$.

**Hypotheses / audit scope:** The label universe is totally ordered by prime magnitude.

**Derivation / reported evidence:** The minimum-owner monoid is the source’s order-independent partial-owner reduction.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

#### PR-041-010 — Finite disjoint row segments

**Classification:** Exact mathematical definition.

**Statement:** A segmented physical domain is a disjoint union $\mathcal D=\bigsqcup_{i=1}^k\mathcal D_i$ of candidate-index intervals.

**Hypotheses / audit scope:** Finite physical domain.

**Derivation / reported evidence:** This is the specified segment-fold organization for streamed row summaries.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3,5, p. 3–4.


### Modular rays and arithmetic stage identities

#### PR-041-011 — Midpoint pair sum

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=2M=E$.

**Hypotheses / audit scope:** Physical midpoint row as defined.

**Derivation / reported evidence:** $(M-R)+(M+R)=2M$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-012 — Left endpoint modular ray

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid L_R\iff R\equiv M\pmod p$.

**Hypotheses / audit scope:** Prime $p$ and integer midpoint/radius.

**Derivation / reported evidence:** Reduce $L_R=M-R$ modulo $p$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §4, p. 3.

#### PR-041-013 — Right endpoint modular ray

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid U_R\iff R\equiv-M\pmod p$.

**Hypotheses / audit scope:** Prime $p$ and integer midpoint/radius.

**Derivation / reported evidence:** Reduce $U_R=M+R$ modulo $p$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §4, p. 3.

#### PR-041-014 — Paired ray collision

**Classification:** Universal exact conditional theorem.

**Statement:** $M\equiv-M\pmod p\iff p\mid2M$; for odd prime $p$ this is equivalent to $p\mid M$.

**Hypotheses / audit scope:** Odd prime $p$, $E=2M$.

**Derivation / reported evidence:** The phases coincide iff $2M\equiv0\pmod p$; invertibility of $2$ modulo odd $p$ gives the stated equivalence.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,7, p. 3,5.

#### PR-041-015 — Distinct local ray count

**Classification:** Universal exact conditional theorem.

**Statement:** $\nu_p=1$ if $p\mid M$ and $\nu_p=2$ if $p\nmid M$.

**Hypotheses / audit scope:** Odd prime $p$; both endpoint rays included.

**Derivation / reported evidence:** Two modular classes either coincide or are distinct by the collision equivalence.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,7, p. 3,5.

#### PR-041-016 — Allowed local residue capacity

**Classification:** Universal exact conditional theorem.

**Statement:** The number of radius classes avoiding the two raw endpoint rays modulo $p$ is $p-\nu_p$.

**Hypotheses / audit scope:** Odd prime $p$.

**Derivation / reported evidence:** Exactly $\nu_p$ out of the $p$ classes are excluded.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §4, p. 3.

#### PR-041-017 — Exact stage survivor partition

**Classification:** Universal exact arithmetic.

**Statement:** $C_{\mathrm{before}}=N_p+C_{\mathrm{after}}$.

**Hypotheses / audit scope:** Every entering survivor either receives a new proper hit at stage $p$ or remains.

**Derivation / reported evidence:** The two subsets are disjoint and cover the incoming population.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-018 — Exact discrepancy formula

**Classification:** Universal exact arithmetic.

**Statement:** $\Delta_p=pN_p-\nu_p C_{\mathrm{before}}$.

**Hypotheses / audit scope:** Prime-stage populations and distinct-ray number as defined.

**Derivation / reported evidence:** This is the source’s signed integer-scaled stage discrepancy.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-019 — Scaled outgoing-survivor identity

**Classification:** Universal exact arithmetic.

**Statement:** $pC_{\mathrm{after}}=(p-\nu_p)C_{\mathrm{before}}-\Delta_p$.

**Hypotheses / audit scope:** Stage partition and discrepancy definitions above.

**Derivation / reported evidence:** Multiply $C_{\mathrm{after}}=C_{\mathrm{before}}-N_p$ by $p$ and substitute $pN_p=\Delta_p+\nu_p C_{\mathrm{before}}$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §3, p. 3.

#### PR-041-020 — Owner square activation

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{LPF}(x)=p$ and composite $x$ imply $x\ge p^2$.

**Hypotheses / audit scope:** Composite positive integer $x$; prime $p$ is its least prime factor.

**Derivation / reported evidence:** Write $x=pc$; if $1<c<p$, a prime factor of $c$ is smaller than $p$, hence $c\ge p$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,7, p. 3,5.

#### PR-041-021 — Square-root completion of first owners

**Classification:** Universal exact conditional theorem.

**Statement:** Every composite $x\ge4$ has a proper prime owner $\operatorname{LPF}(x)\le\sqrt x$.

**Hypotheses / audit scope:** Composite integer $x$.

**Derivation / reported evidence:** For least prime factor $p$, square activation yields $p^2\le x$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3–4, p. 3–4.

#### PR-041-022 — Clipping a first-owner stage below its square

**Classification:** Universal exact conditional theorem.

**Statement:** Eliminating candidate endpoints $x<p^2$ from the first-owner stage for prime $p$ leaves that stage’s first-owner set unchanged.

**Hypotheses / audit scope:** A complete least-prime-factor owner convention.

**Derivation / reported evidence:** Each such endpoint is excluded by the preceding square-activation theorem.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,11, p. 3,6–7.

#### PR-041-023 — Arithmetic-progression ray enumeration

**Classification:** Universal exact conditional theorem.

**Statement:** The radius indices satisfying a fixed residue ray $R\equiv r_0\pmod p$ are exactly $R=r_0+kp$ for integer $k$; physical interval clipping selects the finite admissible indices.

**Hypotheses / audit scope:** Integer residue $r_0$, positive modulus $p$, finite integer radius interval.

**Derivation / reported evidence:** Every congruent index differs by a multiple of $p$; conversely every progression index has the required residue.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §4, p. 3.

#### PR-041-024 — Exact first in-range ray hit

**Classification:** Universal exact conditional theorem.

**Statement:** For an integer interval $[a,b]$ and class $r_0\pmod p$, put $h=a+((r_0-a)\bmod p)$. The interval hits are $h,h+p,\ldots,h+kp\le b$.

**Hypotheses / audit scope:** Integers $a\le b$, modulus $p\ge1$.

**Derivation / reported evidence:** The least nonnegative residue increment produces the earliest index at least $a$ in the class.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §4, p. 3.

#### PR-041-025 — Exact clipped progression visit count

**Classification:** Universal exact conditional theorem.

**Statement:** With $h$ as above, the visit count is $0$ if $h>b$, and otherwise $1+\lfloor(b-h)/p\rfloor$.

**Hypotheses / audit scope:** Finite inclusive interval $[a,b]$ and congruence class modulo $p$.

**Derivation / reported evidence:** Count integral progression steps from the first admitted index through the upper endpoint.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §4, p. 3.

#### PR-041-026 — Safe duplicate-ray reduction

**Classification:** Universal exact conditional theorem.

**Statement:** When left/right rays are identical modulo $p$, replacing their two labels by one set-valued residue class preserves the hit-index union.

**Hypotheses / audit scope:** Ray-collision condition and set-valued hit counting.

**Derivation / reported evidence:** $A\cup A=A$ for the identical residue-class hit set $A$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,11, p. 3,7.

#### PR-041-027 — CRT product for paired raw-ray masks

**Classification:** Universal exact conditional theorem.

**Statement:** For a finite set $Q$ of distinct odd primes, the number of residue classes modulo $\prod_{p\in Q}p$ avoiding all paired raw rays is $\prod_{p\in Q}(p-\nu_p)$.

**Hypotheses / audit scope:** Fixed midpoint $M$, independent local classes modulo distinct odd primes.

**Derivation / reported evidence:** CRT bijects product residues with the product of local residue systems and factors the allowed-set cardinality.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,8, p. 3,5.


### First ownership, minimum merges, and segment invariants

#### PR-041-028 — Pairwise disjoint owner fibers

**Classification:** Universal exact conditional theorem.

**Statement:** For distinct primes $p\ne q$, $\{R:o_E(R)=p\}\cap\{R:o_E(R)=q\}=\varnothing$.

**Hypotheses / audit scope:** A fixed physical domain and owner function.

**Derivation / reported evidence:** The minimum of a nonempty prime-hit set is unique.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3,7, p. 3,5.

#### PR-041-029 — Owner-fiber partition of obstructed rows

**Classification:** Universal exact conditional theorem.

**Statement:** $\{R:I_E(R)\ne\varnothing\}=\bigsqcup_{p\ \mathrm{prime}}\{R:o_E(R)=p\}$.

**Hypotheses / audit scope:** Finite physical candidate universe with complete proper prime incidence.

**Derivation / reported evidence:** Every nonempty finite proper-hit set has one least prime, and each obstructed row is assigned to that owner.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3,7, p. 3,5.

#### PR-041-030 — Later stages preserve an assigned global minimum

**Classification:** Universal exact conditional theorem.

**Statement:** If an ascending stage enumeration has already found the least valid proper owner $p$ of a row, processing larger stages does not change $o_E(R)=p$.

**Hypotheses / audit scope:** Complete ascending inventory through $p$ and globally valid least-owner semantics.

**Derivation / reported evidence:** Every subsequent candidate owner is larger than $p$, so the minimum remains $p$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3,5, p. 3–4.

#### PR-041-031 — Minimum merge associativity

**Classification:** Universal exact conditional theorem.

**Statement:** $(a\sqcap b)\sqcap c=a\sqcap(b\sqcap c)$.

**Hypotheses / audit scope:** Any three owner labels or absent states $\bot$.

**Derivation / reported evidence:** Both sides return the least present label, or $\bot$ if all are absent.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

#### PR-041-032 — Minimum merge commutativity

**Classification:** Universal exact conditional theorem.

**Statement:** $a\sqcap b=b\sqcap a$.

**Hypotheses / audit scope:** Any two owner labels or absent states.

**Derivation / reported evidence:** Minimum on a totally ordered set is symmetric in its arguments.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

#### PR-041-033 — Minimum merge idempotence

**Classification:** Universal exact conditional theorem.

**Statement:** $a\sqcap a=a$.

**Hypotheses / audit scope:** Any owner label or absent state.

**Derivation / reported evidence:** Repeated contribution of the same owner leaves its minimum unchanged.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

#### PR-041-034 — Minimum merge identity

**Classification:** Universal exact conditional theorem.

**Statement:** $a\sqcap\bot=\bot\sqcap a=a$.

**Hypotheses / audit scope:** Any owner label or absent state.

**Derivation / reported evidence:** This is the declared neutral element of the owner-merge operation.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

#### PR-041-035 — Global owner from partial worker owners

**Classification:** Universal exact conditional theorem.

**Statement:** If workers collectively cover the complete proper prime-stage inventory and each returns the minimum owner it found, their minimum merge equals the global $o_E(R)$.

**Hypotheses / audit scope:** Complete stage coverage, valid proper-hit predicates, and owner-merge law.

**Derivation / reported evidence:** The minimum over a union of finite sets equals the minimum of the minima of its nonempty parts.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

#### PR-041-036 — Row-segment summary additivity

**Classification:** Universal exact conditional theorem.

**Statement:** For any row-wise additive quantity $w$, $\sum_{R\in\mathcal D}w(R)=\sum_i\sum_{R\in\mathcal D_i}w(R)$.

**Hypotheses / audit scope:** Finite disjoint segment partition $\mathcal D=\bigsqcup_i\mathcal D_i$.

**Derivation / reported evidence:** Disjoint finite-sum decomposition preserves the complete-domain count.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3,5, p. 3–4.

#### PR-041-037 — Owner-only and incidence-depth distinction

**Classification:** Universal exact conditional theorem.

**Statement:** $o_E(R)$ gives the least element of $I_E(R)$ when populated, while $d_E(R)=|I_E(R)|$ counts every proper prime incidence.

**Hypotheses / audit scope:** A physical row with at least one proper prime hit.

**Derivation / reported evidence:** A minimum and a cardinality are two different exact functions of the same incidence set.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§2–3, p. 2–3.


### Quotient/remainder execution and PrefixMask

#### PR-041-038 — Encoded Euclidean state

**Classification:** Exact mathematical definition.

**Statement:** For $B\ge1$ define $Q_B(x)=\lfloor x/B\rfloor$ and $r_B(x)=x-BQ_B(x)$ with $0\le r_B(x)<B$.

**Hypotheses / audit scope:** Integer $x$ and positive integer base $B$.

**Derivation / reported evidence:** The source uses the complete quotient/remainder pair as its exact encoding.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §6, p. 4.

#### PR-041-039 — Encoded-state round-trip

**Classification:** Universal exact arithmetic.

**Statement:** $x=BQ_B(x)+r_B(x)$.

**Hypotheses / audit scope:** Integer $x$ and $B\ge1$.

**Derivation / reported evidence:** Rearrange the definition of Euclidean remainder.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §6, p. 4.

#### PR-041-040 — Lexicographic order of encoded values

**Classification:** Universal exact conditional theorem.

**Statement:** $x<y\iff Q_B(x)<Q_B(y)$ or $[Q_B(x)=Q_B(y)\ \text{and}\ r_B(x)<r_B(y)]$.

**Hypotheses / audit scope:** Integers $x,y$ encoded with the same base $B\ge1$.

**Derivation / reported evidence:** Quotient bands of width $B$ do not overlap; within a band the remainder preserves order.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §6, p. 4.

#### PR-041-041 — Encoded-sum reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $\sum_i x_i=B\sum_iQ_B(x_i)+\sum_ir_B(x_i)$.

**Hypotheses / audit scope:** Finite family of integers encoded with common positive base $B$.

**Derivation / reported evidence:** Sum the individual round-trip equations term by term.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §6, p. 4.

#### PR-041-042 — Remainder-only divisibility query

**Classification:** Universal exact conditional theorem.

**Statement:** If $d\mid B$, then $x\bmod d=r_B(x)\bmod d$.

**Hypotheses / audit scope:** Positive integers $B,d$ with $d\mid B$.

**Derivation / reported evidence:** Reduce $x=BQ+r$ modulo $d$; the quotient term vanishes.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §6, p. 4.

#### PR-041-043 — Periodic allowed-set mask

**Classification:** Exact mathematical definition.

**Statement:** A finite-period mask $m:\mathbb Z_{\ge0}\to\{0,1\}$ with period $L\ge1$ satisfies $m(k+L)=m(k)$; its prefix count is $C(K)=\sum_{0\le k<K}m(k)$.

**Hypotheses / audit scope:** Nonnegative integer index and positive integer period.

**Derivation / reported evidence:** This instantiates the source’s PrefixMask periodic allow/forbid and exact prefix-rank representation.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§3,8, p. 3,5–6.

#### PR-041-044 — PrefixMask period-plus-remainder count

**Classification:** Universal exact arithmetic.

**Statement:** $C(K)=\lfloor K/L\rfloor C(L)+C(K\bmod L)$.

**Hypotheses / audit scope:** Periodic mask of period $L\ge1$ and $K\ge0$; prefix count $C$.

**Derivation / reported evidence:** Partition the prefix into complete periods and one final remainder prefix.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5–6.

#### PR-041-045 — Period-plus-remainder exactness for short intervals

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{k\in[a,b):m(k)=1\}=C(b)-C(a)$.

**Hypotheses / audit scope:** Periodic mask and integers $0\le a\le b$.

**Derivation / reported evidence:** Subtract two exact prefix counts, using the period-plus-remainder identity for each.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§8,11, p. 5–7.

#### PR-041-046 — Finite modular exclusions form a periodic mask

**Classification:** Universal exact conditional theorem.

**Statement:** The intersection of finitely many conditions excluding specified residue classes modulo positive integers $d_1,\ldots,d_m$ is periodic with period $L=\operatorname{lcm}(d_1,\ldots,d_m)$.

**Hypotheses / audit scope:** Finite modulus family; fixed excluded residue sets.

**Derivation / reported evidence:** Each residue predicate is invariant under translation by a common multiple of its modulus.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-047 — Full-period support plus prefix counting

**Classification:** Universal exact conditional theorem.

**Statement:** For a finite set of independent prime-modulus allowed residue systems, CRT determines $C(L)$ at product period $L$, and the prefix-remainder identity determines $C(K)$ for every $K\ge0$.

**Hypotheses / audit scope:** Distinct prime support and its resulting periodic mask.

**Derivation / reported evidence:** CRT gives the full-period population; the residue-prefix table gives exact short-window counts.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§7–8, p. 5–6.


### Affine paired owners and square/cube geometry

#### PR-041-048 — Distinct paired first-owner cofactors

**Classification:** Exact mathematical definition.

**Statement:** If the left endpoint has first prime owner $q$ and the right endpoint has first prime owner $s$, write $L_R=qa$ and $U_R=sb$ for integral cofactors $a,b$.

**Hypotheses / audit scope:** Composite endpoints, prime first owners $q,s$.

**Derivation / reported evidence:** These are the physical endpoint cofactor coordinates used by the paired-owner HPC line.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-049 — Paired-owner cofactor equation

**Classification:** Universal exact arithmetic.

**Statement:** $qa+sb=E$.

**Hypotheses / audit scope:** The paired-owner cofactor definitions and $L_R+U_R=E$.

**Derivation / reported evidence:** Substitute $L_R=qa$, $U_R=sb$ into the midpoint sum.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-050 — Distinct-owner Bézout solvability

**Classification:** Universal exact conditional theorem.

**Statement:** For distinct primes $q\ne s$, there exist integers $a_0,b_0$ with $qa_0+sb_0=E$.

**Hypotheses / audit scope:** Integer $E$, distinct prime owner labels $q,s$.

**Derivation / reported evidence:** $\gcd(q,s)=1$ and Bézout gives a solution for every integer $E$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-051 — Complete distinct-owner affine solution family

**Classification:** Universal exact conditional theorem.

**Statement:** If $qa_0+sb_0=E$ and $q,s$ are distinct primes, then every integer solution of $qa+sb=E$ has the unique form $a=a_0+st$, $b=b_0-qt$ with $t\in\mathbb Z$.

**Hypotheses / audit scope:** Distinct prime owner labels and one reference integer solution.

**Derivation / reported evidence:** Subtract the equations to get $q(a-a_0)=-s(b-b_0)$; coprimality implies $s\mid(a-a_0)$, yielding the parameter.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-052 — Affine rail conservation

**Classification:** Universal exact conditional theorem.

**Statement:** $q(a_0+st)+s(b_0-qt)=E$ for all integer $t$.

**Hypotheses / audit scope:** Reference solution $qa_0+sb_0=E$.

**Derivation / reported evidence:** The two $qst$ cross terms cancel.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-053 — Finite physical affine interval

**Classification:** Universal exact conditional theorem.

**Statement:** If physical endpoint bounds impose $L_{\min}\le qa\le L_{\max}$ and $U_{\min}\le sb\le U_{\max}$ with $q,s>0$, admissible $t$ on the affine rail lies in a finite integer interval.

**Hypotheses / audit scope:** Finite lower and upper endpoint bounds and the affine parameterization.

**Derivation / reported evidence:** Both cofactors are affine in $t$ with nonzero slopes; each pair of bounds restricts $t$ to an interval.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-054 — Exact least-owner cofactor test

**Classification:** Universal exact conditional theorem.

**Statement:** For prime $p$ and $x=pa$ with $a\in\mathbb Z_{>0}$, $\operatorname{LPF}(x)=p$ and $x$ composite iff $a\ge p$ and $\ell\nmid a$ for every prime $\ell<p$.

**Hypotheses / audit scope:** Prime $p$ and positive integer $a$.

**Derivation / reported evidence:** Proper least ownership requires $p^2\le x$, so $a\ge p$; smaller primes divide $x$ iff they divide $a$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§4,8, p. 3,5.

#### PR-041-055 — Affine first-owner exclusions are modular

**Classification:** Universal exact conditional theorem.

**Statement:** Under the preceding test and $a=a_0+st$, $b=b_0-qt$, excluding all smaller prime divisors of $a$ and $b$ yields finitely many modular residue restrictions on $t$.

**Hypotheses / audit scope:** Finite first-owner primes $q,s$ and bounded physical affine interval.

**Derivation / reported evidence:** Each divisibility test $\ell\mid(a_0+st)$ or $\ell\mid(b_0-qt)$ depends only on $t\bmod\ell$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §8, p. 5.

#### PR-041-056 — Cube-shell prime/semiprime truncation

**Classification:** Universal exact conditional theorem.

**Statement:** If $z\ge1$, $n\ge2$, $n<z^3$, and every prime factor of $n$ exceeds $z$, then $n$ has at most two prime factors counted with multiplicity: it is prime or semiprime.

**Hypotheses / audit scope:** Positive integer $n$, real $z\ge1$, declared post-cutoff prime-factor condition.

**Derivation / reported evidence:** Three prime factors each exceeding $z$ would have product exceeding $z^3$.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§7,11, p. 5,7.

#### PR-041-057 — Three bounded-wheel factorizations

**Classification:** Universal exact arithmetic.

**Statement:** $210=2\cdot3\cdot5\cdot7$, $2310=210\cdot11$, and $30030=2310\cdot13$.

**Hypotheses / audit scope:** The three wheel sizes named in the V3 source audit.

**Derivation / reported evidence:** Direct integer multiplication of the listed small primes.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §7, p. 5.


### Source-reported formal and finite validation

#### PR-041-058 — Compiled ray and first-owner execution infrastructure

**Classification:** Source-reported formal validation.

**Statement:** The reference reports formally implemented correspondence infrastructure for physical row/radius domains, progression/ray enumeration, proper incidence, and first ownership.

**Hypotheses / audit scope:** The accepted MURHPC/Lean kernel line summarized by the October 5 reference; reporting is at the family/interface level.

**Derivation / reported evidence:** The source’s formal-crossover milestones list these proof-facing objects and accepted infrastructure.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§2,7,9, p. 2,5–6.

#### PR-041-059 — Compiled minimum-owner and segment infrastructure

**Classification:** Source-reported formal validation.

**Statement:** The reference reports formal execution architecture for order-independent minimum-owner reduction and streamed/segmented summaries.

**Hypotheses / audit scope:** The documented HPC line and its segment/merge correspondence scope.

**Derivation / reported evidence:** Minimum-owner monoid and segment-summary laws are listed as proof-to-execution bridges.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §§2,5,9, p. 2,4,6.

#### PR-041-060 — Compiled PrefixMask and paired-domain infrastructure

**Classification:** Source-reported formal validation.

**Statement:** The source reports compiled PrefixMask query/index infrastructure and a paired-domain API handling row/radius, source-2, diagonal, and Goldbach domain details; paired-owner bounds/audit work is separately identified as an active Lean transfer.

**Hypotheses / audit scope:** The October 5 crossover checkpoint, without specific module hash or theorem identifiers in this PDF.

**Derivation / reported evidence:** Section 9 distinguishes existing query/domain packages from the paired-owner bounds/audit formalization direction.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §9, p. 6.

#### PR-041-061 — CL1 encoded-operation comparison

**Classification:** Source-reported finite-exact validation.

**Statement:** All $480$ encoded-operation checks in the recorded CL1 experiment matched the corresponding direct operations.

**Hypotheses / audit scope:** The finite CL1 run reported by the reference.

**Derivation / reported evidence:** The source reports exact agreement of encoded and direct arithmetic operation checks.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §6, p. 4.

#### PR-041-062 — Paired-owner V2 million-target audit

**Classification:** Source-reported finite-exact validation.

**Statement:** At $E=1{,}000{,}000$, the reported V2 audit covered $249{,}999$ rows, $167$ owner stages, and $27{,}889$ ordered owner pairs, with category counts $PP=5{,}402$, $PS=36{,}135$, $SP=31{,}558$, $SS=176{,}904$ and zero mismatches.

**Hypotheses / audit scope:** The stated V2 fixed target and recorded computational environment.

**Derivation / reported evidence:** The source reports this finite-exact row and owner-pair reconstruction.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §7, p. 5.

#### PR-041-063 — Exact V2 population checksum

**Classification:** Source-reported finite-exact validation.

**Statement:** $5{,}402+36{,}135+31{,}558+176{,}904=249{,}999$.

**Hypotheses / audit scope:** The four V2 categories at $E=1{,}000{,}000$ in the source audit.

**Derivation / reported evidence:** Direct addition independently confirms that the four reported categories exhaust the reported row count.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §7, p. 5.

#### PR-041-064 — Paired-owner V3 wheel-mask audit

**Classification:** Source-reported finite-exact validation.

**Statement:** All $5{,}472$ nonempty $SS$ owner-pair families were reconstructed with zero reported failures using wheel moduli $210$, $2310$, $30030$ and exact residual rules.

**Hypotheses / audit scope:** The stated finite V3 wheel-mask experiment.

**Derivation / reported evidence:** The source reports exhaustive reconstruction over the named nonempty family population.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §7, p. 5.

#### PR-041-065 — Small minimum-owner regression fixture

**Classification:** Source-reported finite-exact validation.

**Statement:** At $E=1042$ and $R=480$, $M=521$, $L_R=41$, $U_R=1001=7\cdot11\cdot13$; the right endpoint has proper hits $7,11,13$ and global first owner $7$.

**Hypotheses / audit scope:** Exact input $E=1042,R=480$.

**Derivation / reported evidence:** The source supplies the case and factorization; $521\pm480$ reproduces the endpoints and minimum owner.

**Source:** [S01](https://drive.google.com/file/d/1Qvh2S0w63RbhWvnHSf1Z8v17qYgoKjnK/view), §5, p. 4.

## Source and classification notes

This extraction uses the October 5 HPC crossover PDF as the source of record. Source-reported Lean validation entries retain the interface-level scope provided in that reference. Source-reported finite validations retain their fixed input populations and run labels. Exact arithmetic and conditional theorems state their hypotheses and derivations alongside each numbered record.

## Next manifest batch

Batch 042 — `5UP_LedgerLog_Project_Progress_Milestones_2026-10-05.pdf`.
