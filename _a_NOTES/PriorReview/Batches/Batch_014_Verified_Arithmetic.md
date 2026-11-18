# Batch 014 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / LedgerLog / ProjectReview  
**Batch:** 014 of 057  
**Manifest population:** 8 source files (5 Markdown, 3 JSON), 171,730 manifest-listed bytes  
**Source dates:** 2026-09-22 and 2026-09-23  
**Classification:** Exact arithmetic derivations, conditional finite-set identities, source-reported Lean compilation, and finite archival reconciliation.

## Source register

| Ref | LedgerLog source | Verified Drive location |
|---|---|---|
| S01 | `5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md` | [Source](https://drive.google.com/file/d/18sftGJias8CR0E6x0ENeL4XqHFi49gz8/view) |
| S02 | `5UP_Exponential_Modular_Space_Lean_Outline_2026-09-22.md` | [Source](https://drive.google.com/file/d/18gTpmTYMGFcUEpOW1au5J-yVhlBKtVG0/view) |
| S03 | `Ledger-Archive-Manifest-2026-09-23.json` | [Source](https://drive.google.com/file/d/1EtgHOl8F_41aGe1ieQaD-08r9D6ywP62/view) |
| S04 | `Ledger-Archive-Index-2026-09-23.md` | [Source](https://drive.google.com/file/d/1RYZBvJsZoSQRf_4bivfLz_7pxZjcv5lV/view) |
| S05 | `5UP_FiberSpace_OmegaMUR_Sweep_Checkpoint_2026-09-23.json` | [Source](https://drive.google.com/file/d/1KnvhWxH2tAPWtWbRlXVlFJ0Kwtq9dYAW/view) |
| S06 | `5UP_FiberSpace_OmegaMUR_Sweep_Checkpoint_2026-09-23.md` | [Source](https://drive.google.com/file/d/1Z6A_3ZYz7TWuyoxT8P1hNwzh2SaspC0m/view) |
| S07 | `IDEA_5UP_UnitModular_Arithmetic_JointOwner_PostMerge_2026-09-23.json` | [Source](https://drive.google.com/file/d/1wacVwyHZlWXi8_GxBhLrXF_t0cHcWc5Y/view) |
| S08 | `5UP_UnitModular_Arithmetic_Matching_PostMerge_Branch_Checkpoint_2026-09-23.md` | [Source](https://drive.google.com/file/d/1yDHtTdrcq4NbyFZywgNiVbMgLFVxlmgP/view) |

## Definitions and scope

**Integer/factorial lane:** `n≥2` is an integer ceiling, `d` a positive modulus, `k` a tested integer, `F_n=n!`, and `Z(k)` its divisibility/zero-residual support over `2≤d≤k`. The threshold primorial `n#` is the product of primes at most `n`.

**Affine lane:** `N` is an integer value, `B>1` the base, `a>0` the affine core (source S02 uses `M` for this core), `e>0` the depth and `0≤C<B` the offset. The affine carrier is `X=N−C=aB^e`. An owner prime is `p`.

**Physical lane:** `E=2M`, `M≥3` for pair-cell coverage, `R∈midpointParitySpace M`, `(x,y)=(M−R,M+R)`, prime stages `p`, paired-owner labels `(p,q)`, and cofactor labels `(z,w)` with `x=pz`, `y=qw`. Distinct raw modular obstruction, proper obstruction, first obstruction, and endpoint first owners retain their source-defined predicates.

**Sweep lane:** `J` is a finite set of distinct odd primes, `τ_p∈{M,−M}⊆ZMod p` is a distinct local ray value, and `ν_p=|{M,−M}⊆ZMod p|`. A vertical affine offset takes the form `R=aB^e+C`.

**Evidence tags:** `ARITHMETIC` = directly established via exact integer/finite-set reasoning; `SOURCE-REPORTED LEAN` = the cited ledger reports a named theorem in a successful local kernel build; `FINITE AUDIT` = a specified finite inventory or logged result. Source-reported Lean entries are tied to the dated source/log checkpoint.


## A. Factorial anchors, reverse signatures and prime-generator reconstruction


### PR-014-001 — Factorial common reset

**Result.** For every `1≤d≤n`, `d | n!`.


**Domain.** Integers `n≥1` and `1≤d≤n`.


**Derivation or evidence.** The factor `d` is one of the factors in `n!=1·2···n`.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-002 — Common-anchor abstraction

**Result.** `CommonAnchor(A,n) :⇔ ∀d∈[2,n], d|A`; `CommonAnchor(n!,n)` holds.


**Domain.** `n≥2`, `A=n!`.


**Derivation or evidence.** Apply the common-reset divisor identity to each `d` in the defining interval.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-003 — Reverse factorial residue

**Result.** `n!−k ≡ −k (mod d)`.


**Domain.** `0≤k≤n`, `1≤d≤n`, integer congruence; natural subtraction agrees with integer subtraction under `k≤n!`.


**Derivation or evidence.** Subtract `k` from the congruence `n!≡0 (mod d)`.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-004 — Reverse zero-support equality

**Result.** `d|(n!−k) ⇔ d|k`.


**Domain.** `0≤k≤n`, `1≤d≤n`.


**Derivation or evidence.** The two integers are additive negatives modulo `d`, and zero is invariant under additive negation.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-005 — General common-anchor reverse support

**Result.** `d|(A−k) ⇔ d|k`.


**Domain.** `d≥1`, `d|A`, `0≤k≤A`.


**Derivation or evidence.** Since `A≡0 (mod d)`, `A−k≡−k (mod d)`; equivalence follows from zero-residue classification.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-006 — Full quotient–residual coordinate

**Result.** `C(k,d)=(⌊k/d⌋, k mod d)` satisfies `k=d⌊k/d⌋+(k mod d)`.


**Domain.** `k≥0`, `d≥1`.


**Derivation or evidence.** Euclidean division with `0≤k mod d<d`.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-007 — Terminal coordinate

**Result.** `C(k,k)=(1,0)`.


**Domain.** `k≥2`.


**Derivation or evidence.** Use `k=k·1+0` with remainder zero.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-008 — Divisor support equals zero support

**Result.** `Z(k)={d:2≤d≤k, d|k}={d:2≤d≤k, k mod d=0}`.


**Domain.** `k≥2`.


**Derivation or evidence.** Euclidean divisibility criterion.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-009 — Singular-terminal-zero characterization

**Result.** `Z(k)={k} ⇔ k` is prime.


**Domain.** `k≥2`.


**Derivation or evidence.** Every prime has exactly its own divisor in `[2,k]`. Every composite has a proper nonunit divisor `d<k`, producing an additional support position.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-010 — Reverse-factorial primality predicate

**Result.** `Prime(k) ⇔ ∀d∈[2,k), (n!−k) mod d ≠ 0`.


**Domain.** `n≥k≥2`; all quantified `d` are positive.


**Derivation or evidence.** Replace each reverse-support condition by `d|k` through the reverse-divisor equivalence and apply the proper-divisor characterization.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-011 — Arithmetic prime-generator set

**Result.** For `G_n={k∈[2,n]: Z(k)={k}}`, `G_n={p∈[2,n]:Prime(p)}`.


**Domain.** `n≥2`.


**Derivation or evidence.** Extensional equality follows from the singular-terminal-zero primality equivalence for every member.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-012 — Derived primorial product

**Result.** `∏_{k∈G_n}k = n#`.


**Domain.** `n≥2`, `n#=∏_{p≤n, Prime(p)}p`.


**Derivation or evidence.** The two finite index sets are extensionally equal by the arithmetic generator characterization.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-013 — Factorial square-free radical

**Result.** `rad(n!)=n#`.


**Domain.** `n≥2`, `rad` defined as the product of distinct prime divisors.


**Derivation or evidence.** A prime divides `n!` exactly when it is at most `n`, so both products have identical prime factors, each appearing once.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-014 — Reverse-residue reflection

**Result.** For `r=k mod d`, `(n!−k) mod d` is `0` if `r=0` and `d−r` if `0<r<d`.


**Domain.** `n≥k≥0`, `1≤d≤n`.


**Derivation or evidence.** The reverse residue is the canonical representative of `−r` modulo `d`.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-015 — Anchor pullback reconstruction

**Result.** If `x=A−k`, then `C(A−x,d)=C(k,d)`.


**Domain.** `0≤k≤A`, `d≥1`.


**Derivation or evidence.** The pullback integer equals `k` by subtraction, so quotient and remainder agree termwise.


**Evidence class:** ARITHMETIC. **Sources:** S01.


### PR-014-016 — LCM common reset

**Result.** `lcm(1,2,…,n) | n!`.


**Domain.** `n≥1`.


**Derivation or evidence.** Each `d≤n` divides `n!`; the least common multiple of these integers divides every common multiple.


**Evidence class:** ARITHMETIC. **Sources:** S01.


## B. Affine quotient tower, exact depth and quotient-band arithmetic


### PR-014-017 — Canonical affine value

**Result.** `N=aB^e+C` and `X=N−C=aB^e`.


**Domain.** `B>1`, `a>0`, `e>0`, `0≤C<B`, `B∤a`.


**Derivation or evidence.** Definition of the canonical affine relation and its carrier.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-018 — Canonical affine residue

**Result.** `N mod B=C`.


**Domain.** Canonical affine hypotheses.


**Derivation or evidence.** Since `B|aB^e` for `e≥1`, the remainder of `N` equals the remainder of `C`, which lies in `[0,B)`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-019 — Affine offset uniqueness

**Result.** Two canonical representations of the same `N` and `B` have the same `C`.


**Domain.** Fixed `N,B`, offsets in `[0,B)`.


**Derivation or evidence.** Each offset equals the unique canonical remainder `N mod B`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-020 — Recursive quotient formula

**Result.** `Q_B^(j)(N)=⌊N/B^j⌋`.


**Domain.** `N≥0`, `B≥1`, `j≥0`, recursive quotient iteration `Q^(0)=N`, `Q^(j+1)=⌊Q^(j)/B⌋`.


**Derivation or evidence.** Induction using nested natural-number division.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-021 — Cumulative residual/divisibility bridge

**Result.** `[∀j<k, Q_B^(j)(X) mod B=0] ⇔ B^k|X`.


**Domain.** `X≥0`, `B>1`, `k≥0`.


**Derivation or evidence.** The successive zero base-`B` digits are equivalent to divisibility by the corresponding power; use repeated Euclidean division.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-022 — Exact quotient scale depth

**Result.** `HasExactScaleDepth(B,X,e) ⇔ B^e|X ∧ B^(e+1)∤X`.


**Domain.** `X>0`, `B>1`, `e≥0`; exact depth means first `e` quotient residuals zero and the depth-`e` residual nonzero.


**Derivation or evidence.** Apply the zero-prefix divisibility equivalence at `e` and `e+1`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-023 — Affine-carrier exponent depth

**Result.** For `X=aB^e` with `B∤a`, the exact depth of `X` at base `B` equals `e`.


**Domain.** Canonical affine hypotheses.


**Derivation or evidence.** `B^e|X`; `B^(e+1)|X` would force `B|a`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-024 — Locked residue under base divisibility

**Result.** `p|B ⇒ aB^e+C≡C (mod p)`.


**Domain.** Prime `p`, `e>0`.


**Derivation or evidence.** `p` divides the powered base term.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-025 — Locked residue under core divisibility

**Result.** `p|a ⇒ aB^e+C≡C (mod p)`.


**Domain.** Prime `p`, `e≥0`.


**Derivation or evidence.** `p` divides the full affine core term.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-026 — Copime exponent-orbit prerequisites

**Result.** `p∤B` and `p∤a` imply that `B` and `a` are units modulo `p`.


**Domain.** Prime `p`.


**Derivation or evidence.** A nonzero residue modulo a prime is invertible.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-027 — Affine source obstruction equation

**Result.** `p|aB^e+C ⇔ B^e≡−C·a⁻¹ (mod p)`.


**Domain.** Prime `p`, `p∤aB`.


**Derivation or evidence.** Multiply the source divisibility congruence by the modular inverse of `a`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-028 — Affine complementary obstruction equation

**Result.** `p|E−(aB^e+C) ⇔ B^e≡(E−C)·a⁻¹ (mod p)`.


**Domain.** Prime `p`, `p∤aB`, integer `E`.


**Derivation or evidence.** Rearrange the paired source congruence and multiply by `a⁻¹` modulo `p`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-029 — Exponent-orbit period

**Result.** If `B^e=u` is soluble modulo prime `p` for one exponent `e₀`, its nonnegative integer solutions are exactly `e≡e₀ (mod ord_p(B))`.


**Domain.** Prime `p`, `p∤B`, fixed nonzero target residue `u`, and a witness `e₀`.


**Derivation or evidence.** In the multiplicative subgroup generated by `B`, equality `B^e=B^e₀` holds exactly for exponents congruent modulo the order.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-030 — Exponent-orbit pair-intersection criterion

**Result.** Congruences `e≡a (mod m)` and `e≡b (mod n)` have a common integer solution iff `a≡b (mod gcd(m,n))`.


**Domain.** `m,n≥1`.


**Derivation or evidence.** Classical generalized Chinese remainder theorem.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-031 — Quotient-band membership

**Result.** `⌊N/m⌋=q ⇔ ⌊N/(q+1)⌋<m≤⌊N/q⌋`.


**Domain.** `N≥0`, `q≥1`, `m≥1`.


**Derivation or evidence.** Rewrite `q≤N/m<q+1` as `qm≤N<(q+1)m` and apply integer floors.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-032 — Quotient-band cardinality

**Result.** `|{m≥1:⌊N/m⌋=q}|=⌊N/q⌋−⌊N/(q+1)⌋`.


**Domain.** `N≥0`, `q≥1`.


**Derivation or evidence.** Count the consecutive integers in the band interval.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-033 — Quotient-band residual

**Result.** Within quotient band `q`, `N mod m=N−qm`.


**Domain.** `m≥1`, `⌊N/m⌋=q`.


**Derivation or evidence.** Euclidean division identity.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-034 — Quotient-band residual step

**Result.** Within a fixed band `q`, increasing the modulus from `m` to `m+1` decreases the residual by `q`.


**Domain.** `m,m+1` both in the quotient-`q` band.


**Derivation or evidence.** The expressions `N−qm` and `N−q(m+1)` differ by `q`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-035 — Terminal quotient-one band

**Result.** `N/2<m≤N ⇒ C(N,m)=(1,N−m)`.


**Domain.** `N>0`, `m` positive integer.


**Derivation or evidence.** The quotient is one throughout the interval and subtraction gives the remainder.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-036 — Paired affine coset equation

**Result.** For a physical offset `R=aB^e+C`, `R≡±M (mod p) ⇔ B^e≡(±M−C)a⁻¹ (mod p)`.


**Domain.** Prime `p`, `p∤aB`, fixed sign/target residue.


**Derivation or evidence.** Substitute the affine offset into the paired physical obstruction congruence.


**Evidence class:** ARITHMETIC. **Sources:** S02.


### PR-014-037 — Fixed-exponent core congruence

**Result.** `a≡(±M−C)B⁻ᵉ (mod p)`.


**Domain.** Prime `p`, `p∤B`, a fixed exponent `e`, and `aB^e+C≡±M (mod p)`.


**Derivation or evidence.** Multiply by the inverse of `B^e` modulo `p`.


**Evidence class:** ARITHMETIC. **Sources:** S02.


## C. Collision-normalized horizontal Omega-MUR CRT


### PR-014-038 — Physical offset parity and endpoint

**Result.** `R∈midpointParitySpace(M) ⇔ R≤M−3 ∧ R mod 2≠M mod 2`, with `R≥0`.


**Domain.** Physical midpoint `M≥3`.


**Derivation or evidence.** The checkpoint quotes the compiled midpoint-parity characterization.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S05, S06.


### PR-014-039 — Paired raw obstruction residues

**Result.** `p|(M−R) ⇔ R≡M (mod p)`; `p|(M+R) ⇔ R≡−M (mod p)`.


**Domain.** Integer midpoint and offset; prime `p`; arithmetic where physical subtraction is defined.


**Derivation or evidence.** Rearrange each divisibility condition modulo `p`.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-040 — Odd-prime ray collision

**Result.** `M≡−M (mod p) ⇔ p|2M ⇔ p|M`.


**Domain.** Odd prime `p`.


**Derivation or evidence.** Equality of the two residues is equivalent to `p|2M`; cancellation of `2` applies modulo an odd prime.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-041 — Exact local ray count

**Result.** `ν_p=|{M,−M}⊆ZMod p|=1` when `p|M` and `2` otherwise.


**Domain.** Odd prime `p`.


**Derivation or evidence.** The two values coincide exactly in the preceding collision case.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-042 — Distinct horizontal state cardinality

**Result.** `|Ω_H(M,J)|=∏_{p∈J}ν_p`.


**Domain.** Finite set `J` of pairwise distinct odd primes; horizontal vectors choose one distinct residue in `{±M}` at each prime.


**Derivation or evidence.** Finite independent choice functions are counted by the product of their coordinate-set cardinalities.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-043 — Physical fixed parity residue

**Result.** The condition `R mod 2≠M mod 2` selects one residue class `c₂(M)` modulo `2`.


**Domain.** Integer midpoint and parity-valid physical offset.


**Derivation or evidence.** There are exactly two residues modulo `2`.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-044 — Parity-folded horizontal CRT modulus

**Result.** `Q_J=2∏_{p∈J}p`.


**Domain.** Finite set of pairwise distinct odd primes `J`.


**Derivation or evidence.** The modulus `2` and the distinct odd primes are pairwise coprime, so their product is the CRT period.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-045 — One class per horizontal ray vector

**Result.** Every selected parity residue and vector `(τ_p)_{p∈J}` determines a unique congruence class modulo `Q_J`.


**Domain.** Finite distinct odd-prime `J` and `τ_p∈{±M}`.


**Derivation or evidence.** Apply the Chinese remainder theorem to the pairwise-coprime moduli `2` and all `p∈J`.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-046 — Distinct vectors yield distinct CRT classes

**Result.** Two distinct normalized horizontal state vectors give distinct residue classes modulo `Q_J`.


**Domain.** Same hypotheses as previous record.


**Derivation or evidence.** A differing coordinate produces distinct reductions modulo its associated prime.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-047 — Horizontal intersection as union of classes

**Result.** The parity-valid raw `J`-fold obstruction set is the union of its selected CRT classes, each intersected with the physical interval `0≤R≤M−3`.


**Domain.** `M≥3`, finite distinct odd-prime `J`.


**Derivation or evidence.** Every simultaneous choice of forbidden residues is exactly one CRT class; restrict the union to the source-defined midpoint interval.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-048 — Exact interval count by classes

**Result.** The number of parity-valid raw `J`-fold hits equals the sum, over normalized horizontal states, of the count of offsets in its distinct CRT residue class intersected with `[0,M−3]`.


**Domain.** `M≥3` and `J` as above.


**Derivation or evidence.** The normalized CRT classes are pairwise disjoint, so their finite-set cardinalities add.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-049 — Per-class interval upper bound

**Result.** A single residue class modulo `Q_J` contributes at most `⌊(M−3)/Q_J⌋+1` offsets in `[0,M−3]`.


**Domain.** `M≥3`, `Q_J≥1`.


**Derivation or evidence.** Distinct members of one class differ by at least `Q_J`; count steps in the interval.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-050 — Coarse collision-sensitive joint bound

**Result.** `I_J^raw≤(∏_{p∈J}ν_p)(⌊(M−3)/Q_J⌋+1)`.


**Domain.** `M≥3`, finite set `J` of distinct odd primes; `I_J^raw` counts parity-valid raw simultaneous hits.


**Derivation or evidence.** Combine disjoint normalized-class counting with the per-class interval upper bound.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-051 — Physical proper-intersection inclusion

**Result.** The intersection of proper physical stage-obstruction sets indexed by `J` is contained in the corresponding parity-valid raw `J`-fold CRT obstruction set.


**Domain.** Proper stage hits require a zero-residue condition on at least one endpoint for each `p∈J`.


**Derivation or evidence.** Proper endpoint divisibility is a refinement of raw divisibility; finite-set inclusion gives the cardinality comparison.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-052 — Collision-normalized local divisor phase

**Result.** If `p|M`, the unique local forbidden ray is `R≡0 (mod p)`; if `p∤M`, the forbidden rays are the distinct residues `M` and `−M`.


**Domain.** Odd prime `p`.


**Derivation or evidence.** Substitute the local ray collision criterion into the residue set.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


## D. Dependent vertical exponent fibers and generalized CRT


### PR-014-053 — Vertical affine offset

**Result.** `R=aB^e+C` with `B>1`, `a>0`, `e>0`, and `0≤C<B` supplies a well-defined residue for each prime coordinate.


**Domain.** Integer affine parameters with the stated domain.


**Derivation or evidence.** Ordinary polynomial/exponential modular evaluation.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-054 — Base-locked vertical state

**Result.** `p|B ⇒ aB^e+C≡C (mod p)` for every `e>0`.


**Domain.** Prime `p`, base-locked coordinate.


**Derivation or evidence.** Every positive power of `B` is divisible by `p`.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-055 — Core-locked vertical state

**Result.** `p|a ⇒ aB^e+C≡C (mod p)` for every `e≥0`.


**Domain.** Prime `p`, core-locked coordinate.


**Derivation or evidence.** The affine core term is divisible by `p`.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-056 — Locked coordinate full exponent fiber

**Result.** When a locked coordinate has `C≡τ_p (mod p)`, every admissible exponent satisfies the associated horizontal residue equation.


**Domain.** `p|aB`; target residue `τ_p` and `e>0`.


**Derivation or evidence.** The affine residue is constantly `C` in a locked regime.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-057 — Locked coordinate empty exponent fiber

**Result.** When a locked coordinate has `C≢τ_p (mod p)`, its exponent-solution set is empty.


**Domain.** `p|aB`; target residue `τ_p` and `e>0`.


**Derivation or evidence.** The affine residue is constantly `C` in a locked regime.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-058 — Orbit target equation

**Result.** `aB^e+C≡τ_p (mod p) ⇔ B^e=(τ_p−C)a⁻¹` in `ZMod p`.


**Domain.** Prime `p`, `p∤aB`.


**Derivation or evidence.** Move `C` to the right and multiply by the inverse of `a`.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-059 — Periodic orbit fiber

**Result.** If the orbit equation has one solution `e₀`, all solutions satisfy `e≡e₀ (mod ord_p(B))`, and every such exponent is a solution.


**Domain.** Prime `p`, `p∤aB`, fixed target and existing solution `e₀`.


**Derivation or evidence.** Equal powers in the finite cyclic subgroup generated by `B` are characterized by the multiplicative order.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-060 — Periodic-coordinate pairwise CRT condition

**Result.** `e≡e_p (mod d_p)` and `e≡e_q (mod d_q)` are compatible iff `e_p≡e_q (mod gcd(d_p,d_q))`.


**Domain.** Positive multiplicative-order moduli `d_p,d_q`.


**Derivation or evidence.** Generalized CRT criterion.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-061 — Finite periodic congruence compatibility

**Result.** A finite family of periodic congruences admits a common integer exponent exactly when each pair of residues agrees modulo the gcd of its moduli.


**Domain.** Finite family of positive moduli and residues.


**Derivation or evidence.** Generalized CRT for a finite set of congruences.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-062 — Combined vertical period

**Result.** For a compatible finite family, the common solutions form one residue class modulo `lcm_{p∈J_active} ord_p(B)`.


**Domain.** Finite set of active periodic constraints; one common witness.


**Derivation or evidence.** Differences between solutions are exactly common multiples of every order, hence multiples of their least common multiple.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


### PR-014-063 — Empty-component propagation

**Result.** A vertical system containing an empty locked or orbit component has an empty simultaneous exponent-solution set.


**Domain.** Finite conjunction of per-prime exponent constraints.


**Derivation or evidence.** The intersection of sets including the empty set is empty.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-064 — Unrestricted-component reduction

**Result.** An unrestricted vertical coordinate leaves the solution set of the remaining coordinates unchanged.


**Domain.** Finite intersection of per-prime exponent constraints.


**Derivation or evidence.** Intersection with the admissible exponent universe is the original solution set.


**Evidence class:** ARITHMETIC. **Sources:** S06.


### PR-014-065 — Dependent horizontal–vertical sweep state

**Result.** The exact combined state is an indexed union `Σ_{h∈Ω_H(M,J)}VerticalFiber(h)`; each fiber uses the target residues of its own horizontal state.


**Domain.** The checkpoint’s fixed finite horizontal state family and per-state exponent constraints.


**Derivation or evidence.** A solution is a pair consisting of a selected horizontal residue vector and an exponent satisfying that vector’s congruences.


**Evidence class:** ARITHMETIC. **Sources:** S05, S06.


## E. Physical MUR pair matching, first-owner cells and cofactor identities


### PR-014-066 — Physical paired endpoint sum

**Result.** `x=M−R`, `y=M+R` and `x+y=2M`.


**Domain.** `R∈midpointParitySpace M`, `M≥3`.


**Derivation or evidence.** Add the two endpoint expressions.


**Evidence class:** ARITHMETIC. **Sources:** S07, S08.


### PR-014-067 — Physical pair offset injectivity

**Result.** `(M−R₁,M+R₁)=(M−R₂,M+R₂) ⇒ R₁=R₂`.


**Domain.** Admissible physical offsets at fixed midpoint `M`.


**Derivation or evidence.** Equality of the second coordinates gives `M+R₁=M+R₂`; cancellation yields equality.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-068 — Proper paired obstruction rule

**Result.** At prime stage `p`, a zero-residue endpoint hit is proper when `p` is strictly smaller than the endpoint it divides.


**Domain.** Source-defined physical stage and admissible paired endpoints.


**Derivation or evidence.** Proper-hit semantics reported by Gate G and the post-merge checkpoint; endpoint-equality corrections remain a distinct class.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-069 — Stage raw-hit reconciliation

**Result.** `|Raw_p|=|New_p|+|Prior_p|+|End_p|`.


**Domain.** A physical odd obstruction stage `p` in the Gate G definitions.


**Derivation or evidence.** The ledger partitions each raw stage hit into its source-defined new, previously obstructed, and endpoint-correction components.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-070 — Disjoint first-hit obstruction union

**Result.** `Blocked=⨆_p New_p` and `|Blocked|=Σ_p|New_p|`.


**Domain.** Finite active physical odd stage family.


**Derivation or evidence.** Each blocked physical offset has one least properly obstructing active stage; the first-hit sets partition the blocked union.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-071 — Global raw-incidence ledger

**Result.** `Σ_p|Raw_p|=|Blocked|+Σ_p|Prior_p|+Σ_p|End_p|`.


**Domain.** Finite active physical odd stages with proper endpoint conventions.


**Derivation or evidence.** Sum the stage partition and replace the first-hit sum by the disjoint blocked-union cardinality.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-072 — Prior-hit same/cross disjoint split

**Result.** `Prior_p=SamePrior_p ⊔ CrossPrior_p` and `|Prior_p|=|SamePrior_p|+|CrossPrior_p|`.


**Domain.** Source-defined canonical current endpoint and earlier obstruction endpoint.


**Derivation or evidence.** The cited `UnitModularV82OwnerOverlapBridge` reports the two-branch disjoint partition.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-073 — Four-term refined stage ledger

**Result.** `|Raw_p|=|New_p|+|SamePrior_p|+|CrossPrior_p|+|End_p|`.


**Domain.** Physical odd stage `p` in the integrated source.


**Derivation or evidence.** Substitute the disjoint same/cross split into the three-term stage ledger.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-074 — Actual candidate pair partition

**Result.** `CandidatePairs(M)=BlockedPairs(M) ⊔ MatchedPairs(M)`.


**Domain.** Source-defined finite physical pair population, `M≥3`.


**Derivation or evidence.** The integrated `arithmeticCandidatePairs_eq_blocked_union_matched` theorem classifies actual candidate pairs into the two source-defined disjoint classes.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-075 — Matched arithmetic prime endpoint criterion

**Result.** Within the physical candidate population, a matched pair has two prime endpoints, and a candidate with two prime endpoints is matched.


**Domain.** `M≥3`, source-defined physical pair population.


**Derivation or evidence.** Integrated arithmetic pair matching uses the Gate G proper-obstruction correspondence and primality certification.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-076 — Matched-pair/Goldbach count equality

**Result.** `|MatchedPairs(M)|=|goldbachSet(M)|`.


**Domain.** `M≥3` with the source’s ordered physical candidate and diagonal conventions.


**Derivation or evidence.** Reported Lean theorem `arithmeticMatchedPairs_card_eq_goldbach`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-077 — Matched-pair existence equivalence

**Result.** `MatchedPairs(M)` is nonempty iff the corresponding modular physical certificate exists.


**Domain.** `M≥3`, source-defined certificate predicate.


**Derivation or evidence.** Reported Lean theorem `arithmeticMatchedPairs_nonempty_iff_modularCertificate`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-078 — Individual endpoint first owners

**Result.** Every actual endpoint `x≥2` has a unique least integer divisor `p≥2`, and likewise every `y≥2` has its unique owner `q`.


**Domain.** Actual physical candidate endpoints at fixed `M`.


**Derivation or evidence.** Well-order the finite nonunit divisors; least divisors are unique. This is the owner predicate used by the integrated branch.


**Evidence class:** ARITHMETIC. **Sources:** S07, S08.


### PR-014-079 — Finite joint-owner cell definition

**Result.** `C_{p,q}(M)={(x,y)∈CandidatePairs(M):FirstOwner(x,p)∧FirstOwner(y,q)}`.


**Domain.** `M≥3`; `p,q` labels in `[2,2M]`.


**Derivation or evidence.** Direct predicate-defined finite subset of actual candidate pairs.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-080 — Joint-owner cell disjointness

**Result.** `(p,q)≠(r,s) ⇒ C_{p,q}(M)∩C_{r,s}(M)=∅`.


**Domain.** `M≥3`, finite actual candidate pairs.


**Derivation or evidence.** An endpoint has one first owner; simultaneous membership implies both owner labels coincide. Reported `jointOwnerPairSet_disjoint`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-081 — Full joint-owner partition

**Result.** `CandidatePairs(M)=⨆_{2≤p,q≤2M}C_{p,q}(M)`.


**Domain.** `M≥3`, physical candidate pair universe as in the integrated module.


**Derivation or evidence.** Every endpoint has a first owner in the finite label interval; disjointness is the preceding record. Reported `allJointOwnerPairs_eq_candidates`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-082 — Owner–cofactor endpoint factorization

**Result.** Within `C_{p,q}(M)`, `x=pz` and `y=qw` for positive integer cofactors `z,w`.


**Domain.** `M≥3`, existing joint-owner cell member `(x,y)`.


**Derivation or evidence.** First owner divisibility yields exact positive quotients.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-083 — Paired cofactor target equation

**Result.** `pz+qw=2M`.


**Domain.** Existing joint-owner cell member with endpoint cofactors `x=pz`, `y=qw`.


**Derivation or evidence.** Substitute the endpoint factorizations into `x+y=2M`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-084 — Unit cofactor and prime endpoint

**Result.** For an endpoint whose first owner is `p`, `z=1 ⇔ x=p ⇔ x` is prime.


**Domain.** `x≥2`, `p` the least nonunit divisor of `x`, `x=pz`.


**Derivation or evidence.** `z=1` means the endpoint equals its least divisor; such an integer is prime. Conversely a prime is its own least nonunit divisor.


**Evidence class:** ARITHMETIC. **Sources:** S08.


### PR-014-085 — Joint-owner matching criterion

**Result.** For an existing cell member, `Matched(x,y) ⇔ z=1∧w=1 ⇔ (x,y)=(p,q)`.


**Domain.** `M≥3`, `(x,y)∈C_{p,q}(M)` and its source-defined cofactors.


**Derivation or evidence.** Apply the individual endpoint prime/cofactor equivalences. Reported `jointOwnerPair_matched_iff_both_cofactors_one`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-086 — Final joint-owner filtered union

**Result.** `MatchedPairs(M)=⋃_{(p,q)∈jointOwnerIndices(M)}{(x,y)∈C_{p,q}(M):(x,y)=(p,q)}`.


**Domain.** `M≥3`, indexed physical cells.


**Derivation or evidence.** Reported terminal Lean theorem `FiveUP.UnitModular.arithmeticMatchedPairs_eq_jointOwner_diagonal_union`; equality filters each cell by its ordered owner-label pair.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-087 — Lower-owner cofactor reconstruction

**Result.** For lower endpoint `x=pz`, complementary endpoint `y=2M−pz`, and physical offset `R=M−pz`.


**Domain.** Physical pair with `x+y=2M`; first owner `p` and cofactor `z`.


**Derivation or evidence.** Solve the paired sum and lower offset equations for `y` and `R`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-088 — Same-endpoint divisibility transfer

**Result.** For a prime `r` distinct from owner prime `p`, `r|pz ⇔ r|z`.


**Domain.** `r,p` distinct primes; `x=pz`.


**Derivation or evidence.** Euclid’s lemma and `r∤p` allow cancellation of the owner prime.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-089 — Opposite-endpoint complement residue

**Result.** `r|(2M−pz) ⇔ pz≡2M (mod r)`.


**Domain.** Positive integer modulus `r`, physical endpoint `2M−pz≥0`.


**Derivation or evidence.** Rearrange the complement divisibility congruence.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-090 — Shared endpoint divisor implies target divisor

**Result.** `r|x ∧ r|y ⇒ r|2M`.


**Domain.** Paired endpoints `x+y=2M`.


**Derivation or evidence.** Any divisor of two integers also divides their sum.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-091 — Owner complement exclusion

**Result.** `p|x ∧ p∤2M ⇒ p∤y`.


**Domain.** Prime owner `p`, pair sum `x+y=2M`.


**Derivation or evidence.** If `p|y` also held, divisibility of the sum would yield `p|2M`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-092 — Equal joint-owner target constraint

**Result.** If `FirstOwner(x,p)` and `FirstOwner(y,p)` then `p|2M`.


**Domain.** Actual pair with both endpoint first owners equal to `p`.


**Derivation or evidence.** Both endpoints are divisible by `p`; apply the shared-divisor target identity.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-093 — Complement reflection involution

**Result.** For admissible endpoint positions, `f(x)=2M−x` satisfies `f(f(x))=x`.


**Domain.** `0≤x≤2M` and integer subtraction.


**Derivation or evidence.** Evaluate `2M−(2M−x)=x`; the post-merge module applies this reflection to finite endpoint sets.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


## F. Reproducible finite provenance and source-reported Lean checkpoints


### PR-014-094 — Finite archive reconciliation population

**Result.** The archive index reports `119` reviewed Markdown Library records, `17` previously represented records and `102` additional Library records, grouped into `92` distinct archived contents.


**Domain.** The 2026-09-23 reconciliation snapshot.


**Derivation or evidence.** The index explicitly records the counts; the 92-row manifest contains exactly 92 unique content SHA-256 entries and 102 `library_ids` associations.


**Evidence class:** FINITE AUDIT. **Sources:** S03, S04.


### PR-014-095 — Archive manifest unique raw content

**Result.** The manifest contains 92 entries with 92 distinct raw `sha256` values.


**Domain.** The 2026-09-23 archive-manifest JSON population.


**Derivation or evidence.** Exact equality of the record count and cardinality of the SHA-256 field set in the manifest.


**Evidence class:** FINITE AUDIT. **Sources:** S03.


### PR-014-096 — Archive associated Library-record cardinality

**Result.** `Σ_{archived content} |library_ids|=102`.


**Domain.** The 92-entry archive manifest.


**Derivation or evidence.** Integer sum of the lengths of all manifest `library_ids` arrays.


**Evidence class:** FINITE AUDIT. **Sources:** S03.


### PR-014-097 — Archive content date distribution

**Result.** The 92 unique archived contents are distributed by assigned date as: `2026-09-09`: 16, `2026-09-10`: 1, `2026-09-11`: 2, `2026-09-12`: 1, `2026-09-13`: 2, `2026-09-15`: 40, `2026-09-16`: 10, `2026-09-17`: 3, `2026-09-18`: 6, `2026-09-19`: 1, `2026-09-21`: 3, `2026-09-22`: 7.


**Domain.** The 2026-09-23 manifest’s `date` fields.


**Derivation or evidence.** Exact frequency table over the 92 manifest entries.


**Evidence class:** FINITE AUDIT. **Sources:** S03.


### PR-014-098 — Compiled full physical V3 checkpoint

**Result.** The source reports a successful full-project build of `9375` jobs for `FiberSpace-Sept23_V3`.


**Domain.** The September 23 Omega-MUR checkpoint and named full log `FiberSpace-Compile-Sept23-V3-0400.txt`.


**Derivation or evidence.** Date-stamped source-reported Lean/Lake build completion; the log is identified in the checkpoint.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S05, S06.


### PR-014-099 — Compiled focused I3 aggregate checkpoint

**Result.** The source reports `LPFAffineI3Aggregate.lean` compiled successfully with `9023` jobs.


**Domain.** The same September 23 focused build checkpoint.


**Derivation or evidence.** The ledger records the module name and terminal successful job count.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S05, S06.


### PR-014-100 — Compiled I2/I3 and Bonferroni lane

**Result.** The source reports compiled physical finite Bonferroni, affine residue/intersection counts, two-prime I2 aggregates, and collision-sensitive triple I3 aggregates.


**Domain.** The named active lane through `LPFAffineI3Aggregate`.


**Derivation or evidence.** The V3 checkpoint identifies the compiled module chain and reports the successful full-project build.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S05, S06.


### PR-014-101 — Gate G checkpoint

**Result.** The source reports successful `UnitModularMURAdapter.lean` compilation with `9013` jobs and the raw/new/prior/endpoint ledger theorem using ordinary Lean foundations.


**Domain.** The Director-provided September 22 Gate G local Lean log as described in the September 23 checkpoint.


**Derivation or evidence.** Source-recorded completion and displayed axiom class `propext, choice, Quot.sound`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-102 — Stage II integration checkpoint

**Result.** The source reports `UnitModularFiberSpaceIntegration.lean` completed at `9014` jobs and four integration contracts.


**Domain.** September 23 branch chronology; focused local build.


**Derivation or evidence.** Reported successful compiler result and theorem names `integration_stage_contract`, `integration_physical_contract`, `integration_pie_contract`, `integration_goldbach_pos_iff`.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-103 — Stage III owner-overlap checkpoint

**Result.** The source reports `UnitModularV82OwnerOverlapBridge.lean` completed at `9028` jobs.


**Domain.** September 23 local branch chronology.


**Derivation or evidence.** Recorded successful compilation and owner-fiber capacity axiom audit in the checkpoint.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-104 — Arithmetic pair matching checkpoint

**Result.** The source reports `UnitModularArithmeticPairMatching.lean` completed at `9029` jobs.


**Domain.** September 23 local branch chronology.


**Derivation or evidence.** The post-merge checkpoint lists module, job count and representative finite-set theorems.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-105 — Complementary divisibility checkpoint

**Result.** The source reports `UnitModularComplementaryDivisibility.lean` completed at `9031` jobs.


**Domain.** September 23 local target build.


**Derivation or evidence.** The post-merge checkpoint lists the completed module and representative shared-target/cofactor congruence results.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-106 — Complementary reflection checkpoint

**Result.** The source reports `UnitModularComplementaryOwnerMatching.lean` completed at `9032` jobs.


**Domain.** September 23 local target build.


**Derivation or evidence.** The post-merge checkpoint lists the completed finite reflected-endpoint theorem package.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S08.


### PR-014-107 — Joint-owner cofactor terminal checkpoint

**Result.** The source reports the joint-owner package compiled through a terminal `9033`-job target build.


**Domain.** September 23 local joint-owner/cofactor branch.


**Derivation or evidence.** Recorded successful completion and final filtered union theorem using ordinary Lean foundations.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-108 — Primary premerge checkpoint

**Result.** The source reports the main FiberSpace pre-merge build completed successfully with `9333` jobs.


**Domain.** `FiberSpace-Compile-Sept23-PreMerge.txt`, September 23 source checkpoint.


**Derivation or evidence.** The cited branch record includes a direct Drive link to the build log.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-109 — Primary postmerge checkpoint

**Result.** The source reports the eight arithmetic/integration modules integrated into the primary kernel and the post-merge build completed successfully with `9353` jobs.


**Domain.** `FiberSpace-Sept23_V2-PostMerge`, log `FiberSpace-Compile-Sept23-PostMerge.txt`.


**Derivation or evidence.** The report states that all eight module names were replayed and the terminal axiom checks displayed ordinary Lean foundations.


**Evidence class:** SOURCE-REPORTED LEAN. **Sources:** S07, S08.


### PR-014-110 — Pinned integration Mathlib revision

**Result.** The post-merge manifest records Mathlib Git revision `2f3d8f63005779e9d708eb9adf3feca54aa24ceb`.


**Domain.** Source-reported primary `FiberSpace-Sept23_V2-PostMerge` dependency manifest.


**Derivation or evidence.** Recorded dependency revision in paired IDEA JSON and checkpoint; the earlier V8.2 manifest reports revision `83bde34a7519c937fb5070c1016923d55b5e42ae`.


**Evidence class:** FINITE AUDIT. **Sources:** S07, S08.


### PR-014-111 — Eight source-module SHA-256 registry

**Result.** The post-merge IDEA JSON records byte sizes and SHA-256 digests for exactly eight promoted Lean source modules.


**Domain.** `modules_promoted` collection in the paired post-merge IDEA JSON.


**Derivation or evidence.** The manifest includes the eight promoted module names, sizes and full digest strings; a deterministic source identity register is transcribed below.


**Evidence class:** FINITE AUDIT. **Sources:** S07.


### Promoted-module source digest register (S07)

| Promoted source file | Bytes | Source-reported SHA-256 |
|---|---:|---|
| `UnitModularFiberSpaceIntegration.lean` | 3803 | `60927354fca61cec880d94306e1b2e6eb55dfa93f33c227c3db600b1151b910b` |
| `UnitModularV82OwnerOverlapBridge.lean` | 9004 | `2c5aeeeffeb8fb3f97d51a8eda82d57d9e3a9db59e066bb0de5dbe6b834e134a` |
| `UnitModularArithmeticPairMatching.lean` | 10636 | `c4df8eb2286d286beb34bb6d83162f78f3cf3dc713e9da4cd42dcf0153c19455` |
| `UnitModularComplementaryOwnerCofactor.lean` | 6119 | `3110914b6a9bd1454d9f9926395025adc0c5a0fda6c922c1b9fb474e88d916f9` |
| `UnitModularComplementaryDivisibility.lean` | 6029 | `b86a900dcf31748b3f0cf85da2b5a5abef067302e53c9849e095e977e2eff08c` |
| `UnitModularComplementaryOwnerMatching.lean` | 7591 | `d0baa71c30461f3e12875521b458ab1d82eafb49671b9c20fa3888bdfd014d6c` |
| `UnitModularJointOwnerPartition.lean` | 4466 | `30300cb3c08bb4e36e43a44d5a1bfd1b2401de340cd68404695db435c3f5935e` |
| `UnitModularJointOwnerCofactor.lean` | 9496 | `b3a050c1f0c11542e54eb3db373fcc3de01b5cb0df4bc8c67121e177d47361e9` |

## Record accounting

**Batch 014 extracted records:** 111. Every record states its domain, derivation or source-reported evidence, and source identifiers from the eight-file batch register. All mathematics is quantified at the scope of its source theorem or direct finite arithmetic derivation.


**Record scopes:** arithmetic identities apply under their displayed hypotheses; Lean labels reference the dated local kernel reports; finite inventory counts apply to the fixed September 23 archive snapshot.

