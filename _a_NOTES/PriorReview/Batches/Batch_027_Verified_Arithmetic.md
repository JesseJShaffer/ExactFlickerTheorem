# Batch 027 — Verified Arithmetic and Theorem Records

**LedgerLog manifest allocation:** 4 files, 94,077 bytes. **Source date:** 2026-10-11. **Project:** 5UP-MUR-Space.

## Scope and evidence classification

Every record below states the arithmetic assertion, precise domain, supporting derivation or source-reported verification, evidence class and source references. A source-reported Lean staged audit is not represented as a new Lean rebuild or main-kernel installation. Proposed Lean A1–A6 interfaces in S01 are preserved as proposals, while later A1–A6 staged acceptance in S04 is labeled by its later date. The hypothetical four-dimensional Goldbach coset embedding is not treated as established; ordinary sphere inversion itself is an exact mathematical identity. Source-reported Step 2R and A6 finite outputs are distinguished from this batch’s independent arithmetic checks.

**Distinct carriers:** Raw complete primorial residue classes, full-block integer populations, clipped odd physical MUR pairs, composite endpoint species (Role B), physical pair-products (Role A), owner/capacity cells and actual prime-pair witnesses carry separate predicates. The $E=16$ empty-witness subblock is an explicit counterexample to per-block strictness; it does not obstruct full-target identities or alter the accepted conditional bridges.

## Manifest source register

| ID | LedgerLog date | Source | Bytes | SHA-256 retrieved |
|---|---|---|---:|---|
| S01 | 2026-10-11 | [5UP_TrackA_Lean_Path_Primorial_Flicker_Exact_Populations_2026-10-11.md](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view) | 22,911 | `6932e1b06cc8d056fcbcaaaae6211d0d4f5932be7daba80d73cb54619b9ae094` |
| S02 | 2026-10-11 | [5UP_Primorial_Flicker_Witness_Spectrum_Revised_Research_Plan_2026-10-11.md](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view) | 16,861 | `23d29b4ff9c891964aedde90097bb882afc5ef73bca4898147f3e4d4d44c4c1f` |
| S03 | 2026-10-11 | [5UP_Geometric_Coset_Inversion_TrackA_A6_Research_Lean_Path_2026-10-11.ideas.json](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view) | 20,628 | `c05cf73e421a086e90d89b7d0d581048505149ae002262da1ed224e7943be801` |
| S04 | 2026-10-11 | [5UP_Geometric_Coset_Inversion_TrackA_A6_Research_Lean_Path_2026-10-11.md](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view) | 33,677 | `3bc23de86e62d995e55cca6884b78cbed822505493a63ef6871306560eed7aef` |

## Numbered evidence ledger

### A. Fixed-sum MUR physical geometry and arithmetic inverse

#### PR-027-001 — Odd physical lower-source carrier

**Statement/result.** $\mathcal L_M=\{L\in\mathbb N:3\le L\le M,\ L\equiv1\pmod2\}$.

**Scope/hypotheses.** Integer $M\ge3$ and target $E=2M\ge6$.

**Derivation/verification.** This is the source-defined physical odd endpoint range; both endpoints are then odd.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-002 — Radius carrier associated with odd lower endpoints

**Statement/result.** $\mathcal R_M=\{R\in\mathbb N:0\le R\le M-3,\ R\not\equiv M\pmod2\}$.

**Scope/hypotheses.** $M\ge3$.

**Derivation/verification.** Substitute $R=M-L$ into the lower-endpoint bounds and parity.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-003 — Physical-radius cardinality

**Statement/result.** $|\mathcal R_M|=\lfloor(M-1)/2\rfloor$.

**Scope/hypotheses.** $M\ge3$ and the complete odd physical carrier.

**Derivation/verification.** Count odd integers $L$ from $3$ through $M$ inclusively.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-004 — Endpoint reconstruction

**Statement/result.** $L=M-R$ and $U=M+R=E-L$.

**Scope/hypotheses.** $R\in\mathcal R_M$.

**Derivation/verification.** Substituting $R=M-L$ into $E-L=2M-L$ yields $U=M+R$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-005 — Fixed-sum identity

**Statement/result.** $L+U=2M=E$.

**Scope/hypotheses.** $R\in\mathcal R_M$.

**Derivation/verification.** Adding $M-R$ and $M+R$ cancels the radius.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-006 — Reflected endpoint order

**Statement/result.** $3\le L\le M\le U\le 2M-3$.

**Scope/hypotheses.** $R\in\mathcal R_M$.

**Derivation/verification.** Use $0\le R\le M-3$ in both endpoint formulas.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-007 — Physical endpoint parity

**Statement/result.** $L\equiv U\equiv1\pmod2$.

**Scope/hypotheses.** $R\in\mathcal R_M$.

**Derivation/verification.** As $L$ is odd and $U=2M-L$, its reflected partner is odd.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-008 — Full endpoint gap

**Statement/result.** $G:=U-L=2R$.

**Scope/hypotheses.** $R\in\mathcal R_M$; $R$ is the radius and $G$ is the full gap.

**Derivation/verification.** Subtract $M-R$ from $M+R$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-009 — Constant-sum product parabola

**Statement/result.** $C:=LU=(M-R)(M+R)=M^2-R^2$.

**Scope/hypotheses.** $R\in\mathcal R_M$.

**Derivation/verification.** Difference-of-squares expansion.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-010 — Product-discriminant equality

**Statement/result.** $E^2-4C=(U-L)^2=4R^2$.

**Scope/hypotheses.** $E=2M$, $R\in\mathcal R_M$.

**Derivation/verification.** Expand $4M^2-4(M^2-R^2)=4R^2$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-011 — Inclusive product envelope

**Statement/result.** $6M-9\le C\le M^2$.

**Scope/hypotheses.** $M\ge3$, $R\in\mathcal R_M$.

**Derivation/verification.** The expression $M^2-R^2$ decreases for $R\ge0$; $0\le R\le M-3$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-012 — Extremis product boundary

**Statement/result.** $L=3$, $R=M-3$, $U=2M-3$ and $C=3(2M-3)=6M-9$.

**Scope/hypotheses.** $M\ge3$; structural position, with primality evaluated separately.

**Derivation/verification.** Insert the smallest odd lower endpoint $L=3$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-013 — Midpoint diagonal

**Statement/result.** $R=0$ gives $(L,U,C)=(M,M,M^2)$, and $R=0\in\mathcal R_M$ precisely when $M$ is odd.

**Scope/hypotheses.** $M\ge3$.

**Derivation/verification.** The parity condition in the radius carrier decides diagonal admission.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-014 — Prime diagonal witness condition

**Statement/result.** $R=0$ is a prime-prime row exactly when $M$ is an odd prime.

**Scope/hypotheses.** $M\ge3$ with $R=0$ physical.

**Derivation/verification.** At the diagonal, the two endpoints equal $M$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-015 — Radius-to-product injection

**Statement/result.** $R_1,R_2\in\mathcal R_M$ and $M^2-R_1^2=M^2-R_2^2$ imply $R_1=R_2$.

**Scope/hypotheses.** Fixed $M\ge3$ and nonnegative radii.

**Derivation/verification.** Equality of nonnegative integer squares gives equality of their roots.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-016 — Integer-square inverse criterion

**Statement/result.** $C=M^2-R^2$ for a physical row iff $M^2-C$ is the square of some $R\in\mathcal R_M$.

**Scope/hypotheses.** Fixed $M\ge3$; integer $C$.

**Derivation/verification.** The forward direction is the parabola; conversely the specified physical $R$ recovers both endpoints.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-017 — Discriminant-square inverse criterion

**Statement/result.** A physical product satisfies $E^2-4C=(2R)^2$; an integer candidate satisfying this equality is physical when its reconstructed $R$ also obeys the odd-domain parity and range guards.

**Scope/hypotheses.** $E=2M\ge6$; integer $C$ with nonnegative discriminant.

**Derivation/verification.** Use $E^2-4C=4(M^2-C)$ and check $R\in\mathcal R_M$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-018 — Radius-square inverse for a product interval

**Statement/result.** If $C_{\rm lo}\le C\le C_{\rm hi}$ on the physical curve then $M^2-C_{\rm hi}\le R^2\le M^2-C_{\rm lo}$.

**Scope/hypotheses.** Fixed $M$, physical $(R,C)$; intersect product interval with $[6M-9,M^2]$.

**Derivation/verification.** Subtract inequalities from $M^2$, reversing their directions.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-019 — Product step in lower-endpoint coordinates

**Statement/result.** $C(L+d)-C(L)=d(2M-2L-d)$ for $C(L)=L(2M-L)$.

**Scope/hypotheses.** Integer $L,d$, with both points in the physical interval when interpreted as rows.

**Derivation/verification.** Expand $(L+d)(2M-L-d)-L(2M-L)$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-020 — Positive pair-product multiplicative depth

**Statement/result.** $\Omega(C)=\Omega(L)+\Omega(U)$.

**Scope/hypotheses.** Physical $L,U\ge3$ and total prime-factor multiplicity $\Omega$.

**Derivation/verification.** Prime valuations add under multiplication.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-021 — Role A semiprime witness equivalence

**Statement/result.** $\Omega(C)=2\iff \operatorname{Prime}(L)\land\operatorname{Prime}(U)$.

**Scope/hypotheses.** $C=LU$ is an actual physical fixed-sum row with $L,U>1$.

**Derivation/verification.** Each endpoint has multiplicative depth at least one; their sum is two exactly when both depths equal one.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-022 — Physical product distinctness

**Statement/result.** Distinct admissible $L$ at the same $E$ have distinct products $L(E-L)$.

**Scope/hypotheses.** $3\le L\le M$; only lower-oriented endpoints.

**Derivation/verification.** The map $L\mapsto R=M-L$ is injective and $R\mapsto M^2-R^2$ is injective.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-023 — Odd physical product depth floor

**Statement/result.** $3^{\Omega(C)}\le C\le M^2$.

**Scope/hypotheses.** $L,U\ge3$ odd physical endpoints; $C=LU$.

**Derivation/verification.** Every prime factor of an odd positive integer is at least three; multiply the $\Omega(C)$ factors and combine with the product envelope.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

### B. Primorial generator, raw first-owner and paired phase populations

#### PR-027-024 — Primorial frame reconstruction

**Statement/result.** $W_n=P_n\#=\prod_{i=1}^{n}P_i$, where $P_i$ is the $i$-th prime.

**Scope/hypotheses.** $n\ge1$; reference frame is a primorial.

**Derivation/verification.** Definition of primorial; it has exactly the first $n$ prime generators.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-025 — Prime-support cardinality of primorial

**Statement/result.** $|\{q:\operatorname{Prime}(q),q\mid W_n\}|=n$.

**Scope/hypotheses.** $n\ge1$.

**Derivation/verification.** The factors $P_1,\ldots,P_n$ are distinct primes.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-026 — Full Wave block Euclidean coordinates

**Statement/result.** Every integer $x\ge0$ uniquely has $x=jW+a$ with $j=\lfloor x/W\rfloor$ and $0\le a<W$.

**Scope/hypotheses.** $W\ge1$; especially $W=W_n$.

**Derivation/verification.** Euclidean division and uniqueness of quotient/remainder.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-027 — Raw generator-divisibility translation

**Statement/result.** $q\mid(jW+a)\iff q\mid a$.

**Scope/hypotheses.** $q$ divides the primorial frame $W$ and $j\ge0$.

**Derivation/verification.** Reduce $jW+a$ modulo $q$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-028 — Canonical first-dividing-generator classification

**Statement/result.** For $0\le a<W$, let $i$ be the smallest index with $P_i\mid a$ if it exists; otherwise classify $a$ as coprime to $W$.

**Scope/hypotheses.** Ordered prime generators of $W_n$.

**Derivation/verification.** A finite totally ordered set of dividing generator indices has a unique minimum; otherwise no generator divides the residue.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-029 — First-generator cell disjointness

**Statement/result.** Two distinct first-generator cells contain no common residue.

**Scope/hypotheses.** Generator-order classification on $0\le a<W_n$.

**Derivation/verification.** A residue has exactly one least dividing generator.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-030 — Complete frame first-owner partition

**Statement/result.** $W_n=\sum_{i=1}^{n}|\operatorname{FirstDiv}_{P_i}|+\varphi(W_n)$.

**Scope/hypotheses.** All residues $0\le a<W_n$; raw first-divisor cells and the coprime class.

**Derivation/verification.** The mutually disjoint cells and coprime class exhaust the finite residue frame.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-031 — Primorial coprime-residue count

**Statement/result.** $\varphi(W_n)=\prod_{i=1}^{n}(P_i-1)$.

**Scope/hypotheses.** $W_n$ is the product of $n$ distinct primes.

**Derivation/verification.** Totient multiplicativity on coprime prime factors, equivalently each local unit residue has $P_i-1$ choices.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-032 — Exact first-divisor residue mass

**Statement/result.** $|\operatorname{FirstDiv}_{P_i}|=\dfrac{W_n}{P_1\cdots P_i}\prod_{k<i}(P_k-1)$.

**Scope/hypotheses.** $1\le i\le n$ and complete residue frame of length $W_n$.

**Derivation/verification.** Each earlier prime has $P_k-1$ nonzero choices, generator $P_i$ has its one zero class, later primes have unrestricted classes; integer CRT class counting.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-033 — Full-period first-owner mass conservation

**Statement/result.** $\sum_i|\operatorname{FirstDiv}_{P_i}|=W_n-\varphi(W_n)$.

**Scope/hypotheses.** Complete primorial residue frame; raw generator incidence disjointified by first divisor.

**Derivation/verification.** Rearrange the complete partition cardinality identity.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-034 — No-frame classification

**Statement/result.** $\operatorname{NoFrame}(x)\iff\gcd(x,W_n)=1$.

**Scope/hypotheses.** Complete positive primorial block or residue phase.

**Derivation/verification.** Having no divisibility by any primorial prime is equivalent to being coprime to their product.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-035 — Complete-block raw periodicity

**Statement/result.** The number of residues divisible first by $P_i$, and the number coprime to $W_n$, are invariant under $x\mapsto x+jW_n$.

**Scope/hypotheses.** Complete blocks $[jW_n,(j+1)W_n)$ and fixed prime-generator inventory.

**Derivation/verification.** The translation preserves residues modulo each $P_i$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-036 — Proper-hit and prime-source equality distinction

**Statement/result.** $q\mid x$ is a proper composite obstruction only with $q<x$ when $q$ is prime and $x>1$.

**Scope/hypotheses.** Endpoint $x$ and a prime potential owner $q$.

**Derivation/verification.** The equality case $x=q$ is prime and must be retained as a possible endpoint witness.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-037 — Even target local paired-safe residue count

**Statement/result.** For odd prime $q$, the count of $a\bmod q$ with $a\not\equiv0$ and $E-a\not\equiv0$ equals $q-1$ when $q\mid E$, and $q-2$ otherwise.

**Scope/hypotheses.** Fixed integer even $E$ and odd prime modulus $q$.

**Derivation/verification.** The two forbidden classes $0$ and $E\bmod q$ coincide exactly when $q\mid E$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-038 — Parity generator paired-safe count

**Statement/result.** For even $E$, the modulus-two paired-safe restriction permits the unique odd residue class.

**Scope/hypotheses.** Even target $E$; both endpoints required odd.

**Derivation/verification.** $E-a$ has the same parity as $a$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-039 — Full-period raw paired-safe count

**Statement/result.** $H_W(E)=\prod_{\substack{q\mid W\\q>2}}(q-1\ \text{if }q\mid E;\ q-2\ \text{otherwise})$.

**Scope/hypotheses.** Even $E$ and primorial $W$ containing $2$; count residues $a\bmod W$ with neither endpoint divisible by any generator.

**Derivation/verification.** Independent local residue classes combine over pairwise coprime prime moduli; the factor for $2$ is one.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-040 — Raw paired-safe full-period positivity

**Statement/result.** $H_W(E)>0$ for every even $E$ and every primorial $W$ containing $2$.

**Scope/hypotheses.** Raw paired-safe residue count in a complete full period.

**Derivation/verification.** Each odd prime $q\ge3$ contributes at least $q-2\ge1$, and the parity factor equals one.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-041 — Residue block versus clipped physical set

**Statement/result.** $\{L:3\le L\le M,\ L\text{ odd}\}\cap[jW,(j+1)W)$ is a clipped subset of the complete translated residue block.

**Scope/hypotheses.** $E=2M\ge6$, $W\ge1$, $j\ge0$.

**Derivation/verification.** Intersect the complete period with the actual physical endpoint interval.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-042 — Paired-safe clipping counts as disjoint block intersections

**Statement/result.** $|\mathcal L_M\cap\operatorname{RawSafe}_W(E)|=\sum_j|\mathcal L_M\cap[jW,(j+1)W)\cap\operatorname{RawSafe}_W(E)|$.

**Scope/hypotheses.** Fixed $M,W$; finite union over blocks meeting $[3,M]$.

**Derivation/verification.** The half-open Wave blocks partition nonnegative integers disjointly; restrict each to the physical source carrier.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-043 — First-owner status may differ from raw phase

**Statement/result.** Raw residue classification of $x$ modulo $W$ remains unchanged under complete-block translation; proper endpoint ownership additionally tests $q<x$ and active factor/frontier hypotheses.

**Scope/hypotheses.** Complete Wave blocks and actual endpoint owner semantics.

**Derivation/verification.** The raw criterion is $q\mid x$; the proper criterion includes the integer endpoint and strict inequality $q<x$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

### C. GPF-root species, exponent signatures and global activation frontiers

#### PR-027-044 — Total and distinct prime depth

**Statement/result.** $\Omega(x)=\sum_{p\mid x}v_p(x)$ and $\omega(x)=|\{p\text{ prime}:p\mid x\}|$.

**Scope/hypotheses.** Integer $x\ge2$.

**Derivation/verification.** Uniqueness of prime factorization fixes finite support and all multiplicities.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-045 — Ordered exponent signature

**Statement/result.** $\lambda(x)$ is the nonincreasing list of positive prime valuations of $x$; its length is $\omega(x)$ and its sum is $\Omega(x)$.

**Scope/hypotheses.** $x\ge2$.

**Derivation/verification.** Sort the finite valuation multiset.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-046 — Fixed-GPF semiprime fiber

**Statement/result.** $\operatorname{FixedGPFSemiprimes}(p)=\{pq:q\text{ prime},\ q\le p\}$.

**Scope/hypotheses.** $p$ prime; includes $p^2$ and all $pq$ with $q<p$.

**Derivation/verification.** A product of two primes has largest prime factor $p$ exactly when its other factor is prime at most $p$.

**Evidence class.** Exact characterization; staged-Lean declaration source-reported

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-047 — Fixed-GPF semiprime cardinality

**Statement/result.** $|\operatorname{FixedGPFSemiprimes}(p)|=\#\{q\text{ prime}:q\le p\}$.

**Scope/hypotheses.** $p$ prime; unrestricted finite fiber, with no interval truncation.

**Derivation/verification.** The map $q\mapsto pq$ is injective over primes at most $p$; source reports staged v0.6.0 Lean acceptance.

**Evidence class.** Arithmetic derivation; source-reported staged Lean

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-048 — Canonical distinct-support selection at fixed GPF

**Statement/result.** The number of sets of $K$ distinct prime bases among $P_1,\dots,P_n$ containing $P_n$ is $\binom{n-1}{K-1}$.

**Scope/hypotheses.** $1\le K\le n$.

**Derivation/verification.** Choose the other $K-1$ bases from the preceding $n-1$ primes.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-049 — Positive exponent compositions

**Statement/result.** The number of positive integral exponent assignments on a fixed ordered support of $K$ bases summing to $L$ is $\binom{L-1}{K-1}$.

**Scope/hypotheses.** $L\ge K\ge1$.

**Derivation/verification.** Place $K-1$ bars among the $L-1$ spaces in a string of $L$ unit factors.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-050 — Exact fixed-GPF support-depth product count

**Statement/result.** $F(n,K,L)=\binom{n-1}{K-1}\binom{L-1}{K-1}$.

**Scope/hypotheses.** $n\ge1$, $1\le K\le n$, $L\ge K$; distinct integers of GPF exactly $P_n$, $\omega=K$, $\Omega=L$, without size/window clipping.

**Derivation/verification.** Independently choose the mandatory-root support and the positive exponent composition; unique factorization gives distinct products. Source S01 states this as a candidate Lean theorem.

**Evidence class.** Arithmetic combinatorial derivation; proposed Lean formalization

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-051 — Prime-power subfamily of fixed-GPF products

**Statement/result.** $F(n,1,L)=1$, represented by $P_n^L$.

**Scope/hypotheses.** $n\ge1$, $L\ge1$.

**Derivation/verification.** The mandatory root is the entire support, with its exponent forced to $L$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-052 — Squarefree fixed-GPF subfamily

**Statement/result.** $F(n,K,K)=\binom{n-1}{K-1}$.

**Scope/hypotheses.** $1\le K\le n$.

**Derivation/verification.** With $K$ factors and $K$ distinct primes, every exponent equals one.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-053 — Semiprime fixed-GPF species split

**Statement/result.** $F(n,1,2)=1$ (square) and $F(n,2,2)=n-1$ (distinct-prime products), totaling $n$.

**Scope/hypotheses.** $n\ge2$.

**Derivation/verification.** Evaluate the fixed-support-depth formula for $L=2$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-054 — Higher squarefree and repeated-depth separation

**Statement/result.** $\Omega(x)=\omega(x)$ iff the exponent signature consists entirely of ones; $\Omega(x)>\omega(x)$ iff some supported prime has exponent at least two.

**Scope/hypotheses.** $x\ge2$.

**Derivation/verification.** Every positive prime valuation is at least one; sum equals number of entries exactly when all equal one.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-055 — Global no-frame frontier

**Statement/result.** $F_n(\lambda)=\prod_{i=1}^{k}P_{n+i}^{e_i}$ for $\lambda=(e_1\ge\cdots\ge e_k\ge1)$.

**Scope/hypotheses.** Primorial $W_n=P_n\#$, $k\ge1$ and products whose prime support is disjoint from $W_n$ with exponent multiset $\lambda$.

**Derivation/verification.** Choose the smallest $k$ eligible primes above $P_n$ and assign larger exponents to smaller bases by swapping any inverted exponent/base pair.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-056 — No-frame prime-square frontier

**Statement/result.** $F_n((2))=P_{n+1}^{2}$.

**Scope/hypotheses.** Product of two identical primes above the largest primorial generator.

**Derivation/verification.** Specialize the global no-frame frontier to $k=1,e_1=2$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-057 — No-frame mixed semiprime frontier

**Statement/result.** $F_n((1,1))=P_{n+1}P_{n+2}$.

**Scope/hypotheses.** Two distinct prime bases above $P_n$.

**Derivation/verification.** The two least eligible distinct primes minimize the product.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-058 — No-frame prime-cube frontier

**Statement/result.** $F_n((3))=P_{n+1}^{3}$.

**Scope/hypotheses.** Prime cube with base outside the frame.

**Derivation/verification.** Apply the exponent-signature frontier with one entry $3$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-059 — No-frame squarelike three-factor frontier

**Statement/result.** $F_n((2,1))=P_{n+1}^2P_{n+2}$.

**Scope/hypotheses.** One repeated and one distinct prime outside the primorial support.

**Derivation/verification.** Assign exponent two to the smallest eligible prime.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-060 — No-frame squarefree triple frontier

**Statement/result.** $F_n((1,1,1))=P_{n+1}P_{n+2}P_{n+3}$.

**Scope/hypotheses.** Three distinct prime bases outside the primorial support.

**Derivation/verification.** Choose the three least eligible primes.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-061 — No-frame fourth power frontier

**Statement/result.** $F_n((4))=P_{n+1}^4$.

**Scope/hypotheses.** Prime power of total multiplicity four.

**Derivation/verification.** Apply the global frontier to singleton signature $(4)$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-062 — No-frame cubic-singleton fourth-depth frontier

**Statement/result.** $F_n((3,1))=P_{n+1}^3P_{n+2}$.

**Scope/hypotheses.** Exponent signature $(3,1)$ outside the frame.

**Derivation/verification.** Assign multiplicity three to the least eligible prime.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-063 — No-frame double-square fourth-depth frontier

**Statement/result.** $F_n((2,2))=P_{n+1}^2P_{n+2}^2$.

**Scope/hypotheses.** Exponent signature $(2,2)$ outside the frame.

**Derivation/verification.** Take the two least eligible bases.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-064 — No-frame squared-two-singletons frontier

**Statement/result.** $F_n((2,1,1))=P_{n+1}^2P_{n+2}P_{n+3}$.

**Scope/hypotheses.** Exponent signature $(2,1,1)$ outside the frame.

**Derivation/verification.** Choose the three least eligible bases and pair the largest exponent with the smallest base.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-065 — No-frame squarefree fourth-depth frontier

**Statement/result.** $F_n((1,1,1,1))=P_{n+1}P_{n+2}P_{n+3}P_{n+4}$.

**Scope/hypotheses.** Four distinct prime bases outside the frame.

**Derivation/verification.** Product minimized by four successive eligible primes.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-066 — Below-frontier exclusion

**Statement/result.** $x<F_n(\lambda)$ implies $x$ cannot have signature $\lambda$ while remaining coprime to $W_n$.

**Scope/hypotheses.** $x\ge2$, $\gcd(x,W_n)=1$, fixed finite signature $\lambda$.

**Derivation/verification.** By the proved minimality of $F_n(\lambda)$, every such product is at least its frontier.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-067 — Full block below activation

**Statement/result.** $(j+1)W_n\le F_n(\lambda)$ implies the entire block $[jW_n,(j+1)W_n)$ lies below the class frontier.

**Scope/hypotheses.** $j\ge1$ for the source positive-block sampling convention; integer primorial $W_n$.

**Derivation/verification.** Every $x$ in this half-open block satisfies $x<(j+1)W_n\le F_n(\lambda)$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-068 — Global-frontier Wave placement

**Statement/result.** $F_n(\lambda)=jW_n+\rho$ with $j=\lfloor F_n(\lambda)/W_n\rfloor$ and $\rho=F_n(\lambda)\bmod W_n$.

**Scope/hypotheses.** $W_n\ge1$.

**Derivation/verification.** Euclidean quotient/remainder division of the exact minimal integer.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-069 — Species-rollup conservation

**Statement/result.** For a disjoint named species $S$, its count equals the sum of its disjoint exact-exponent-pattern counts inside the same finite sample.

**Scope/hypotheses.** Fixed actual integer population, complete exponent-pattern refinement of the chosen species.

**Derivation/verification.** Unique exponent signature partitions each named class into disjoint pattern cells.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-070 — No-frame sparsity versus primality

**Statement/result.** $\gcd(x,W_n)=1$ restricts the prime support of $x$ to primes $>P_n$ but can include composite $x$.

**Scope/hypotheses.** $x>1$, primorial frame $W_n$.

**Derivation/verification.** Any supported prime $\le P_n$ would divide $W_n$ and the gcd; conversely products of larger primes are coprime.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

### D. Reflected Wave/Shear, owner transfer and cardinal conservation

#### PR-027-071 — Reflected primorial Wave endpoints

**Statement/result.** $L_j(a)=jW+a$ and $U_j(a)=E-jW-a$.

**Scope/hypotheses.** $W=P_n\#\ge2$, $0\le a<W$, $3\le L_j(a)\le M$.

**Derivation/verification.** Place the lower endpoint in its full Wave lift and reflect using the constant sum $E$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-072 — Paired Wave fixed-sum invariant

**Statement/result.** $L_j(a)+U_j(a)=E$.

**Scope/hypotheses.** Physical reflected Wave cell.

**Derivation/verification.** Sum the two expressions; block and residue terms cancel.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-073 — Incorporated-prime reflected residue transport

**Statement/result.** $L_j(a)\equiv a\pmod q$ and $U_j(a)\equiv E-a\pmod q$.

**Scope/hypotheses.** $q\mid W$ and the endpoint values are physically valid.

**Derivation/verification.** Since $jW\equiv0\pmod q$, the phases depend only on residue and target.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-074 — Zero-fiber left radius congruence

**Statement/result.** $q\mid(M-R)\iff R\equiv M\pmod q$.

**Scope/hypotheses.** Prime $q$ and physical $R$.

**Derivation/verification.** Rearrange $M-R\equiv0\pmod q$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-075 — Zero-fiber right radius congruence

**Statement/result.** $q\mid(M+R)\iff R\equiv-M\pmod q$.

**Scope/hypotheses.** Prime $q$ and physical $R$.

**Derivation/verification.** Rearrange $M+R\equiv0\pmod q$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-076 — Mirrored radius phases coincide criterion

**Statement/result.** The phases $R\equiv M$ and $R\equiv-M\pmod q$ coincide iff $q\mid2M$; for odd $q$ this is equivalent to $q\mid M$.

**Scope/hypotheses.** Prime $q$; $E=2M$.

**Derivation/verification.** Subtract the two residue representatives: $M-(-M)=2M$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-077 — Reflected Wave quotient transport

**Statement/result.** For $q\mid W$, $Q_q(L_j(a))=Q_q(a)+jW/q$ and $Q_q(U_j(a))=Q_q(E-a)-jW/q$.

**Scope/hypotheses.** Nonnegative integer endpoints and $E\ge a$; quotient $Q_q(x)=\lfloor x/q\rfloor$.

**Derivation/verification.** Split integral multiples of $q$ from the Euclidean quotient.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-078 — Raw higher-prime zero phase repetition

**Statement/result.** For $q\nmid W$, the condition $q\mid jW+a$ repeats as a congruence in $j$ with period $q$.

**Scope/hypotheses.** $q$ prime, $\gcd(q,W)=1$, fixed $a$.

**Derivation/verification.** The invertible residue of $W$ modulo $q$ yields $j\equiv-aW^{-1}\pmod q$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-079 — Higher-prime reflected complement phase

**Statement/result.** $q\mid(E-jW-a)\iff j\equiv(E-a)W^{-1}\pmod q$.

**Scope/hypotheses.** $q$ prime, $q\nmid W$ and fixed $E,a$.

**Derivation/verification.** Rearrange the upper zero condition and multiply by the inverse of $W$ modulo $q$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-080 — Higher-prime left/right phase coincidence

**Statement/result.** The two raw higher-prime zero-window phases coincide iff $q\mid E$.

**Scope/hypotheses.** $q$ prime, $q\nmid W$, fixed $a,E$.

**Derivation/verification.** Equate $-aW^{-1}$ and $(E-a)W^{-1}$; multiply by the unit $W$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-081 — Actual lifted coset includes block index

**Statement/result.** Two points with equal residue $a\pmod W$ may have different physical endpoints, cofactor quotients, and first-owner statuses.

**Scope/hypotheses.** Fixed residue $a$ but potentially different physically permitted lifts $j$.

**Derivation/verification.** The integer value $L=jW+a$ changes with $j$; only the incorporated-modulus residue constraints are invariant.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-082 — Block-index versus target-advance separation

**Statement/result.** At fixed $E$, $j\mapsto j+1$ changes a source by $W$; at fixed physical row index, $E\mapsto E+2$ changes midpoint $M$ by $1$.

**Scope/hypotheses.** Primorial Wave blocks and sequential even targets.

**Derivation/verification.** These are different operations on distinct coordinates; their effects follow directly from $L=jW+a$ and $E=2M$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-083 — Factorial-to-primorial block lift

**Statement/result.** If $A=\Gamma W$, then the factorial block source $x=XA+cW+a$ equals $(\Gamma X+c)W+a$.

**Scope/hypotheses.** $\Gamma\ge1$, $0\le c<\Gamma$, $0\le a<W$.

**Derivation/verification.** Distribute $A=\Gamma W$ and group the primorial-block index.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-084 — Factorial adjacent block is primorial lag-Γ

**Statement/result.** Under $A=\Gamma W$, the factorial advance $X\mapsto X+1$ with fixed $(c,a)$ advances the primorial block index by $\Gamma$.

**Scope/hypotheses.** Full-slot lift with $0\le c<\Gamma$.

**Derivation/verification.** The primorial index $j=\Gamma X+c$ becomes $j+\Gamma$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-085 — Raw phase versus canonical first ownership

**Statement/result.** For a finite actual endpoint $x>1$, the canonical proper first owner is its least prime divisor when $x$ is composite; raw congruence zero at $q=x$ is a self-prime phase, not a composite obstruction.

**Scope/hypotheses.** Complete proper-divisor horizon and prime generator ordering.

**Derivation/verification.** If $x$ is composite its least prime divisor is strictly below $x$; if $x$ is prime its only prime divisor equals $x$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-086 — First-owner disjoint blocked partition

**Statement/result.** $|\operatorname{Blocked}|=\sum_q|\operatorname{CanonicalOwner}_q|$.

**Scope/hypotheses.** Each actually blocked physical row is assigned one uniquely chosen first proper owner, using the same carrier and cutoff.

**Derivation/verification.** Uniqueness of the canonical owner makes the finite fibers pairwise disjoint and jointly exhaustive; S04 attributes the V58 physical owner-fiber version to a reviewed Lean source.

**Evidence class.** Finite-set derivation; source-reported kernel declaration

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-087 — Physical owner/witness partition

**Statement/result.** $|\operatorname{Eligible}|=|\operatorname{OwnerBlocked}|+|\operatorname{PrimePair}|$.

**Scope/hypotheses.** Complete proper obstruction horizon and the same finite physically eligible row set; prime pair means both endpoints prime.

**Derivation/verification.** Each eligible row either has a proper composite endpoint owner or has two prime endpoints; those alternatives are disjoint. S01 cites the existing restricted-frame theorem.

**Evidence class.** Arithmetic set partition; source-reported accepted Lean interface

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-088 — Track A restricted-frame strictness equivalence

**Statement/result.** $\operatorname{ownerMass}(t,z,J)<|\operatorname{prefixRows}(t,z,J)|\iff|\operatorname{ppRows}(t,J)|>0$.

**Scope/hypotheses.** Exact same $t,z,J$ and accepted RestrictedFrame v0.3.1 definitions/hypotheses; the source reports `ownerMass_lt_prefix_iff_pp_pos`.

**Derivation/verification.** Use the exact disjoint balance `ownerMass+pp=prefix` for finite natural cardinalities.

**Evidence class.** Source-reported accepted Lean theorem and arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-089 — Signed realized-state Flicker conservation

**Statement/result.** $|S_{j+1}|-|S_j|=|S_{j+1}\setminus S_j|-|S_j\setminus S_{j+1}|$.

**Scope/hypotheses.** Finite states compared on exactly matched physical slot identifiers.

**Derivation/verification.** Decompose both states into their common intersection plus unique gains/losses.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-090 — Symmetric-difference Flicker mass

**Statement/result.** $|S_j\triangle S_{j+1}|=|S_j\setminus S_{j+1}|+|S_{j+1}\setminus S_j|$.

**Scope/hypotheses.** Finite sets on one common slot universe.

**Derivation/verification.** The two one-sided differences are disjoint.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-091 — State growth after owner turnover

**Statement/result.** $|S_{j+1}|=|S_j|+|\operatorname{Recovery}|-|\operatorname{Loss}|$.

**Scope/hypotheses.** $\operatorname{Recovery}=S_{j+1}\setminus S_j$, $\operatorname{Loss}=S_j\setminus S_{j+1}$; finite common universe.

**Derivation/verification.** Rearrange the signed Flicker cardinality identity.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-092 — Square-frontier owner activation

**Statement/result.** A composite number with least prime divisor $q$ has size at least $q^2$.

**Scope/hypotheses.** $x$ composite, $q=\operatorname{LPF}(x)$.

**Derivation/verification.** Write $x=qb$; all prime factors of $b$ are at least $q$, hence $b\ge q$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

### E. Number-class minima, cube availability and geometric inversion

#### PR-027-093 — Cube rough-endpoint multiplicity cap

**Statement/result.** $x<(N+1)^3$, with every prime factor of $x$ greater than $N$, implies $\Omega(x)\le2$.

**Scope/hypotheses.** $x>1$, integer $N\ge1$; in source context $x\le2M-3$ and $2M<(N+1)^3$.

**Derivation/verification.** Three prime factors counted with multiplicity, each at least $N+1$, would yield $x\ge(N+1)^3$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-094 — Cube-safe species alternatives

**Statement/result.** A prime-factor-$N$-rough endpoint $x>1$ below the cubic threshold is either prime or semiprime (square or mixed).

**Scope/hypotheses.** No prime factor of $x$ at most $N$ and $x<(N+1)^3$.

**Derivation/verification.** The positive integer $\Omega(x)$ is at least one and at most two.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-095 — Joint cube-safe endpoint projection

**Statement/result.** Two endpoints satisfying the same cube roughness hypotheses lie in the four prime/semiprime status classes $PP,PS,SP,SS$.

**Scope/hypotheses.** Each endpoint $x>1$ is $N$-rough and less than $(N+1)^3$.

**Derivation/verification.** Take the Cartesian product of the two possibilities from the one-endpoint bound.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-096 — Certified physical product-class exclusion

**Statement/result.** $B_{\rm class}>M^2$ implies no physical pair product $C$ of that class occurs at target $E=2M$.

**Scope/hypotheses.** Independent certified minimum $B_{\rm class}$ for each number of the named class, and physical product envelope $C\le M^2$.

**Derivation/verification.** Otherwise the two inequalities $B_{m class}\le C\le M^2$ contradict strict greater-than.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-097 — Certified physical lower-endpoint exclusion

**Statement/result.** $B_L>M$ implies the named class cannot occupy the physical lower endpoint $L$.

**Scope/hypotheses.** Independent lower size bound $B_L$ on that endpoint class and $3\le L\le M$.

**Derivation/verification.** Any member would satisfy $B_L\le L\le M$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-098 — Certified physical upper-endpoint exclusion

**Statement/result.** $B_U>2M-3$ excludes the named class from the odd physical upper endpoint $U$.

**Scope/hypotheses.** Independent minimum $B_U$ for that endpoint class, complete odd physical carrier.

**Derivation/verification.** Use $U\le2M-3$ for each admitted physical radius.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-099 — Simultaneous paired class floor obstruction

**Statement/result.** $B_L+B_U>2M$ rules out an oriented pair with lower/upper class minima $B_L,B_U$.

**Scope/hypotheses.** Both bounds proved independently for their respective endpoint classes; fixed-sum physical pair.

**Derivation/verification.** Summing the endpoint minima gives $2M=L+U\ge B_L+B_U$, contradicting the strict inequality.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-100 — Odd physical cube support floor

**Statement/result.** Each $N$-rough composite endpoint has $x\ge(N+1)^2$.

**Scope/hypotheses.** $x$ composite and every prime divisor of $x$ exceeds $N$.

**Derivation/verification.** It contains at least two prime factors counted with multiplicity, each at least $N+1$.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-101 — Exact physical product versus generic numerical semiprime

**Statement/result.** The condition $\Omega(C)=2$ is equivalent to a Goldbach row only after imposing $C=L(E-L)$ for an allowed integer physical $L$.

**Scope/hypotheses.** Fixed even target $E$, odd endpoint guards and $L\le E/2$.

**Derivation/verification.** On a physical row the factorization $C=LU$ has two factors $>1$, so $\Omega(C)=2$ forces each prime; an arbitrary semiprime product may lack the required sum.

**Evidence class.** Exact arithmetic derivation

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-102 — Sphere-inversion map

**Statement/result.** $I_a(v)=a^2v/\|v\|^2$ for $v\in\mathbb R^4\setminus\{0\}$ and $a>0$.

**Scope/hypotheses.** Ordinary Euclidean 4-space; this is standard sphere inversion, separate from any proposed coset embedding.

**Derivation/verification.** Definition of Euclidean inversion in the sphere of radius $a$.

**Evidence class.** Exact Euclidean geometric definition

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-103 — Sphere inversion radial reciprocity

**Statement/result.** $\|I_a(v)\|=a^2/\|v\|$.

**Scope/hypotheses.** $v\ne0$, $a>0$.

**Derivation/verification.** Take norms of the positive scalar multiple $a^2v/\|v\|^2$.

**Evidence class.** Exact Euclidean geometric derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-104 — Sphere inversion involution

**Statement/result.** $I_a(I_a(v))=v$.

**Scope/hypotheses.** $v\ne0$, $a>0$.

**Derivation/verification.** Compute the inverted norm $a^2/\|v\|$, then substitute into the inversion formula twice.

**Evidence class.** Exact Euclidean geometric derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-105 — Sphere inversion fixed-point locus

**Statement/result.** $I_a(v)=v\iff\|v\|=a$.

**Scope/hypotheses.** $v\ne0$, $a>0$.

**Derivation/verification.** The scalar $a^2/\|v\|^2$ equals one exactly on the radius-$a$ sphere.

**Evidence class.** Exact Euclidean geometric derivation

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-106 — Sphere inversion interior/exterior swap

**Statement/result.** $\|v\|<a\iff\|I_a(v)\|>a$, and $\|v\|>a\iff\|I_a(v)\|<a$.

**Scope/hypotheses.** $v\ne0$, $a>0$.

**Derivation/verification.** Apply the reciprocal norm formula and multiply positive inequalities.

**Evidence class.** Exact Euclidean geometric derivation

**Sources.** [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-107 — Fixed-radius sphere dimension

**Statement/result.** $S^3(a)=\{v\in\mathbb R^4:\|v\|=a\}$ is the round three-sphere.

**Scope/hypotheses.** $a>0$.

**Derivation/verification.** It is one Euclidean norm equation in ambient dimension four; S04 uses this only as a proposed carrier for a future coset embedding.

**Evidence class.** Exact geometric definition; proposed application separately marked

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-108 — Disjoint image restriction for a future sphere classifier

**Statement/result.** If $\Phi:\mathcal R_M\to\mathbb R^4\setminus\{0\}$ were constructed, then $I_a(\Phi(R))=\Phi(R)\iff\|\Phi(R)\|=a$.

**Scope/hypotheses.** Any map into nonzero Euclidean vectors; independent of primality.

**Derivation/verification.** Apply the standard inversion fixed-point characterization to $\Phi(R)$.

**Evidence class.** Conditional geometric identity; existence and witness equivalence not asserted

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

### F. Source-reported staged formal checkpoint identities

#### PR-027-109 — Track A v0.5.1 product witness stage

**Statement/result.** The staged `TrackA_MURProductWitness_v0_5_1` package is reported with 14/14 compile and axiom reports accepted.

**Scope/hypotheses.** October 11 S01 host-stage evidence; staged only.

**Derivation/verification.** Source names its physical product envelope, diagonal prime and prime-product witness bridge; source-reported audit is used without independent Lean recompilation.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-110 — Track A v0.6.0 primorial/Flicker stage

**Statement/result.** The staged `TrackA_PrimorialPopulation_v0_6_0` and `TrackA_FlickerPhysicalBridge_v0_6_0` package is reported with 19/19 compile/axiom reports accepted.

**Scope/hypotheses.** October 11 S01 host-stage evidence; staged only.

**Derivation/verification.** S01 identifies fixed-GPF semiprime cardinality and raw/reflected/clipped Wave bridge as the accepted stage scope.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-111 — Track A A1 primorial population stage

**Statement/result.** The October 11 geometric checkpoint reports host staged Lean compile/axiom acceptance of A1 v0.7.0, covering exact primorial generator/residue/first-owner populations.

**Scope/hypotheses.** A1 reported in S04 and its paired S03 JSON; installation status separate.

**Derivation/verification.** Dated stage table and structured JSON record constitute source evidence; Lean was not rebuilt here.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-112 — Track A A2 species fiber stage

**Statement/result.** The checkpoint reports host staged Lean acceptance of A2 v0.7.1 for fixed-GPF species combinatorics and bounded species filtering.

**Scope/hypotheses.** A2 reported in the October 11 geometric checkpoint.

**Derivation/verification.** Use the versioned stage table; the fixed-GPF formulas are independently derivable as recorded above.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-113 — Track A A3 paired Wave stage

**Statement/result.** The checkpoint reports host staged Lean acceptance of A3 v0.7.2 for paired phases, physical clipping, proper source exceptions and radius association.

**Scope/hypotheses.** A3 reported in the October 11 geometric checkpoint.

**Derivation/verification.** The cited source inventory identifies A3’s exact geometric theorem scope.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-114 — Track A A4 owner/Flicker stage

**Statement/result.** The checkpoint reports host staged Lean acceptance of A4 v0.7.3 with 42 theorem/axiom reports covering proper ownership and realized-state Flicker accounting.

**Scope/hypotheses.** A4 reported stage; not identified as installed.

**Derivation/verification.** Take status and report count from the dated source status table.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-115 — Track A A5 conditional window-capacity stage

**Statement/result.** The checkpoint reports staged acceptance of A5 v0.7.4 ProofFix1 with 22 reports covering ES physical-window capacity/radius-owner and PEX depth interfaces.

**Scope/hypotheses.** Certified interfaces are conditional on their actual window and native source hypotheses.

**Derivation/verification.** Source-reported accepted staged module; no independent demonstration of a universal strict margin is inferred.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-116 — Track A A6 v0.8.0 conditional stage

**Statement/result.** The checkpoint reports staged acceptance of A6 v0.8.0 with 12 reports for aggregate accounting and a conditional strict-capacity gate.

**Scope/hypotheses.** Source-reported staged stage, October 11.

**Derivation/verification.** The accepted implication carries its strictness premise; it does not supply that premise.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-117 — Track A A6 v0.8.1 clipped bound stage

**Statement/result.** The checkpoint reports staged acceptance of A6 v0.8.1 with 8 reports for a physically clipped ES floor/capacity upper-bound interface.

**Scope/hypotheses.** October 11 source-reported staged module.

**Derivation/verification.** S04 records the clipped estimate and finite comparison separately from the universal strictness research target.

**Evidence class.** Source-reported staged Lean checkpoint

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-118 — Restricted frame certified lower-upper implication

**Statement/result.** $\operatorname{ownerMass}\le U<L\le|\operatorname{prefixRows}|\Longrightarrow|\operatorname{ppRows}|>0$.

**Scope/hypotheses.** Identical target, cutoff and physical frame $J$ in every term, and accepted restricted-frame identity.

**Derivation/verification.** Transitivity yields $\operatorname{ownerMass}<|\operatorname{prefixRows}|$; the accepted strictness equivalence implies a positive prime-pair count.

**Evidence class.** Conditional arithmetic theorem via source-reported accepted bridge

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-119 — Strict Goldbach bridge through positive paired frame

**Statement/result.** If an accepted physically complete frame satisfies its certified proper-owner strictness hypothesis, then its nonempty prime-pair cell supplies a Goldbach pair for that target.

**Scope/hypotheses.** All RestrictedFrame `FrameValid`, source/cutoff and membership conditions; $E=2M\ge6$.

**Derivation/verification.** A surviving row has two prime endpoints summing to $E$; S01 cites `goldbach_pos_of_frame_owner_bound`.

**Evidence class.** Source-reported conditional Lean bridge

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-120 — Complete-case canonical owner criterion

**Statement/result.** $\operatorname{Blocked}=\operatorname{Eligible}$ iff the eligible frame contains no unblocked prime-prime row.

**Scope/hypotheses.** Proper obstruction horizon complete and blocked/prime-pair disjoint partition on the same physical carrier.

**Derivation/verification.** From $\operatorname{Eligible}=\operatorname{Blocked}\sqcup\operatorname{PrimePair}$, saturation is equivalent to an empty survivor set.

**Evidence class.** Exact set-equivalence; source-reported Lean accounting

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-121 — Per-block witness noncoverage counterexample

**Statement/result.** For $E=16$, $M=8$, width $W=6$, the physical lower-source block $[3,6)$ gives prime pairs $(3,13)$ and $(5,11)$, while the next block $[6,12)$ contributes the physical row $(7,9)$, whose upper endpoint is composite.

**Scope/hypotheses.** Physical odd lower endpoints $3\le L\le8$; blocks interpreted as intersections with the lower-source range.

**Derivation/verification.** Directly enumerate $L\in\{3,5,7\}$ and check primality of endpoints; the second block contains zero prime-pair rows.

**Evidence class.** Explicit finite arithmetic counterexample; independently reproduced

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-122 — A6 finite audit accounting

**Statement/result.** $13{,}726=10{,}928+2{,}798$ physical visits decomposed into blocked owner rows and prime-pair witness rows.

**Scope/hypotheses.** October 11 S04 A6 v0.8.0 source-reported 400 target/frame cases.

**Derivation/verification.** Exact addition checks the reported finite aggregate partition; the 400 target/frame measurements are source-reported.

**Evidence class.** Source-reported finite audit; independently checked arithmetic sum

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

### G. Dated finite spectrum observations and independent bounded validations

#### PR-027-123 — Original target-spectrum finite scope

**Statement/result.** The archived Step 1 reference covers 998 even targets from $E=6$ through $E=2000$ and reports 26,550 physical pair comparisons.

**Scope/hypotheses.** S02 previous conventional-arithmetic finite reference, not an unbounded theorem.

**Derivation/verification.** The even-target count is $(2000-6)/2+1=998$; source records the distinct 26,550 comparison count.

**Evidence class.** Source-reported finite audit; target-range count independently derived

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-124 — Three-frame positive-block spectrum scope

**Statement/result.** The source reports 244,800 frame-position observations across primorial widths 30, 210, 2,310 and 96 positive blocks.

**Scope/hypotheses.** S02 archived, possibly overlapping integer populations between frames.

**Derivation/verification.** $(30+210+2310)\cdot96=244{,}800$; counts are frame-position observations rather than deduplicated integers.

**Evidence class.** Source-reported finite audit; scope arithmetic independently checked

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-125 — Width-30030 spectrum scope

**Statement/result.** The archived width-30,030 spectrum covers 720,720 frame positions over 24 blocks.

**Scope/hypotheses.** S02 source-reported finite sample.

**Derivation/verification.** $30{,}030\cdot24=720{,}720$.

**Evidence class.** Source-reported finite audit; scope arithmetic independently checked

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-126 — Finite spectrum class minima inside samples

**Statement/result.** The Step 2R.a reported audit identifies 18 minima present among 26 below-horizon patterns across the three-frame source, and 5 present among 11 below-horizon patterns in width-30030 source.

**Scope/hypotheses.** Archived finite sample and independent deterministic trial-division audit as reported by S02; no new replay of those CSV ledgers in this batch.

**Derivation/verification.** Source-reported reconciliation of pattern-frontier rows and the archived aggregates.

**Evidence class.** Source-reported finite audit

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-127 — Width-2310 depth-four pattern decomposition

**Statement/result.** For the frame $W=2310$, the reported $\Omega=4$ higher squarelike counts split as $(4):3$, $(3,1):35$, $(2,2):8$, $(2,1,1):73$, totaling 119.

**Scope/hypotheses.** S02 frame-position observations in its 96-block sample.

**Derivation/verification.** The source-reported disjoint signature counts sum $3+35+8+73=119$.

**Evidence class.** Source-reported finite audit; sum independently checked

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-128 — Width-2310 pattern frontier values

**Statement/result.** For $W=2310$ the theoretical minima for $(4),(3,1),(2,2),(2,1,1)$ are respectively 28,561; 37,349; 48,841; 54,587.

**Scope/hypotheses.** Next eligible primes above the frame maximum 11 are 13,17,19.

**Derivation/verification.** Compute $13^4$, $13^3\cdot17$, $13^2\cdot17^2$, and $13^2\cdot17\cdot19$.

**Evidence class.** Exact arithmetic derivation; finite-source minima confirmation reported

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-129 — Width-30030 depth-four pattern decomposition

**Statement/result.** For the frame $W=30030$, the reported $\Omega=4$ higher squarelike counts split as $(4):4$, $(3,1):68$, $(2,2):17$, $(2,1,1):219$, totaling 308.

**Scope/hypotheses.** S02 24-block width-30030 archived sample.

**Derivation/verification.** The source-reported disjoint signature counts sum $4+68+17+219=308$.

**Evidence class.** Source-reported finite audit; sum independently checked

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-130 — Width-30030 pattern frontier values

**Statement/result.** For $W=30030$ the theoretical minima for $(4),(3,1),(2,2),(2,1,1)$ are 83,521; 93,347; 104,329; 126,293.

**Scope/hypotheses.** Next eligible primes after 13 are 17,19,23.

**Derivation/verification.** Compute $17^4$, $17^3\cdot19$, $17^2\cdot19^2$, and $17^2\cdot19\cdot23$.

**Evidence class.** Exact arithmetic derivation; finite-source minima confirmation reported

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-131 — Width-210 excluded sample minimum

**Statement/result.** The $(2,2)$ no-frame minimum for $W=210$ is $11^2\cdot13^2=20{,}449$, exceeding the 96-block sample endpoint 20,370.

**Scope/hypotheses.** S02 width-210 positive-block sample $[210,97\cdot210)$.

**Derivation/verification.** Compute $97\cdot210=20{,}370$ and $20{,}449>20{,}370$; zero sample observations are consistent with the frontier.

**Evidence class.** Exact arithmetic derivation with source-reported sample boundary

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-132 — Independent physical-geometry verification

**Statement/result.** 998 midpoints $M=3,\ldots,1000$ supplied 249,500 distinct physical odd rows with exact endpoint sum, parabola, inverse-square, envelope, parity and prime-product equivalence checks passing.

**Scope/hypotheses.** Fresh independent Python trial-factor arithmetic; bounded $6\le E\le2000$.

**Derivation/verification.** Enumerate the carrier, compute both endpoints and $\Omega(LU)$, and directly verify all stated identities; companion audit records total.

**Evidence class.** Fresh independent finite verification

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-133 — Independent reflected zero-fiber verification

**Statement/result.** 1,497,000 prime/radius zero-fiber congruence checks passed.

**Scope/hypotheses.** All 249,500 physical rows for $M=3,\ldots,1000$ and six prime moduli 2,3,5,7,11,13.

**Derivation/verification.** Directly compare $q\mid(M\pm R)$ with the corresponding signed radius residue.

**Evidence class.** Fresh independent finite verification

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-134 — Independent primorial owner period verification

**Statement/result.** All 2,558 raw phase positions across $W=2,6,30,210,2310$ and 15 cumulative owner-stage checks agree with exact totient/first-divisor formulas.

**Scope/hypotheses.** Five successive primorial frames from one through five generators.

**Derivation/verification.** Enumerate residues, assign the least dividing generator, and compare with the integer product formula.

**Evidence class.** Fresh independent finite verification

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-135 — Independent full-period paired-safe verification

**Statement/result.** 50 complete raw paired-safe period configurations agree with the local-product formula $H_W(E)$.

**Scope/hypotheses.** Five primorial frames $W=2,6,30,210,2310$ and ten explicit even targets, separately enumerating residues.

**Derivation/verification.** Compare direct counts of residue classes with all prime-generator endpoint residues nonzero against the local product.

**Evidence class.** Fresh independent finite verification

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-136 — Independent fixed-GPF support-depth verification

**Statement/result.** 168 configurations of $(n,K,L)$ agree with $F(n,K,L)=\binom{n-1}{K-1}\binom{L-1}{K-1}$.

**Scope/hypotheses.** $1\le n\le7$, $1\le K\le n$, $K\le L\le8$.

**Derivation/verification.** Enumerate every prime support selection and positive exponent composition and deduplicate integer products.

**Evidence class.** Fresh independent finite verification

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view)

#### PR-027-137 — Independent no-frame frontier verification

**Statement/result.** 276 exponent-signature frontier configurations agree with the product of least eligible primes with descending exponents.

**Scope/hypotheses.** First four primorial frames and all nondecreasing exponent multisets of lengths 1–4 with entries 1–4; five eligible bases enumerated.

**Derivation/verification.** Enumerate eligible supports and all assignments; compare their minimum with $F_n(\lambda)$.

**Evidence class.** Fresh independent finite verification

**Sources.** [S02](https://drive.google.com/file/d/1DfaMbYa24g6S8lHtulXTBTmP2VtmWEXe/view)

#### PR-027-138 — Independent Wave/Shear transport verification

**Statement/result.** 11,867 finite reflected quotient/shear configurations agree with $Q_q(L_j)=Q_q(a)+jW/q$ and $Q_q(U_j)=Q_q(E-a)-jW/q$.

**Scope/hypotheses.** Even targets 100,1000,2024,2026; primorial frames 30,210; incorporated primes 2,3,5,7,11,13,17 where applicable; physically nonnegative reflected values.

**Derivation/verification.** Direct integer quotient and remainder computation in valid finite cases.

**Evidence class.** Fresh independent finite verification

**Sources.** [S01](https://drive.google.com/file/d/1NE7IJ1c5uQSk8JKaINGLctXRhQBn-4Ek/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

#### PR-027-139 — Companion geometric record byte correspondence

**Statement/result.** S03’s `companion_markdown.sha256` matches the actual SHA-256 of S04, and its stated companion size matches 33,677 bytes.

**Scope/hypotheses.** October 11 S03 JSON and S04 MD as retrieved in this batch.

**Derivation/verification.** Hash the retrieved S04 source and compare with the stored SHA-256 and byte length in S03.

**Evidence class.** Source-artifact integrity verification

**Sources.** [S03](https://drive.google.com/file/d/1CecYNjKXldKThnoMoz89esAWzGsdMcWI/view), [S04](https://drive.google.com/file/d/1PIRairhlXbjfCvuZ8Ez_XYC4--IRzd83/view)

## Independent verification and scope register

The following fresh computations use ordinary exact Python arithmetic and factorization, not a new Lean kernel build. Their purpose is to test the particular finite claims and adversarial boundary cases appearing in this batch; they do not promote source-reported proof stages or proposed A6 geometry to formal proofs.

| Independent check | Count |
|---|---:|
| `physical_rows` | 249,500 |
| `radius_zero_fiber_cases` | 1,497,000 |
| `wave_roundtrip_cases` | 748,500 |
| `midpoints` | 998 |
| `primorial_owner_stages` | 15 |
| `primorial_positions` | 2,558 |
| `paired_full_period_cases` | 50 |
| `gpf_species_configs` | 168 |
| `signature_frontier_cases` | 276 |
| `shear_quotient_cases` | 11,867 |
| `per_block_counterexamples` | 1 |
| `fixed_gpf_semiprime_configs` | 30 |

**Total recorded finite assertion cases/rows:** 2,510,963. **Status:** all passed.

The raw-step Step 2R archived CSV data and the staged A1–A6 Lean build logs were not replayed during this Batch 027 review; their dated source-reported evidence remains explicitly labeled. The exact primality classification of endpoints was independently rechecked for the 998 midpoint range in this batch.

**Evidence separation:** The A6 v0.8.0 400-case capacity/owner/witness receipts and the separate Step 2R 244,800/720,720 positions are historical finite measurements. The 4-dimensional $\Phi$ boundary/witness equivalence and a universal independently proved noncoverage condition remain proposed mathematical research goals.

**Next manifest batch:** 028.

---

**Record total:** 139. **Source count:** 4. **Manifest allocation:** 94,077 bytes.
