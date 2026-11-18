# Batch 096 — Reflected CRT Prefixes, Absolute Phase Bounds, and Monotone Owner Cancellation
**2026-10-15 | 5UP-MUR-Space / V69 Track B–C–BC–F | Source-preserving arithmetic research checkpoint**

**Scope:** 7 carried-forward, SHA-256-matched original datasets; 1,188 modular profile targets; 32 independent scalar/reflection target reconstructions; 32 exact-rational certificates; 4 finite large-scale reciprocal diagnostics; 52 numbered findings. Originals were not modified. No Lean build was performed.

## Executive finding: eliminate the need to assume signed phase cancellation

Batch 095 isolated signed physical-prefix discrepancy Δ as the gap between the exact tail incidence B and the baseline 2TΣ1/q. Batch 096 decomposes Δ by individual primes and derives an **absolute-error plus same-endpoint overlap** certificate. The q-level errors are frequently biased in the same direction, making naive cancellation hypotheses unreliable. Nevertheless, an absolute-error lower bound, compensated by exact second overlap, was positive for every target in the 1,188-target sample. These are finite data, not a universal estimate.

For even E≥6, put z=⌈E^(1/3)⌉, H=⌊√(E−3)⌋, S_z(E) the paired small-sieve survivors on the odd interior half-carrier a>z, 3≤a≤E/2, b=E−a; T=|S_z|. All divisibility below uses **proper** divisibility q|x with q<x. Let Q={q prime:z<q≤H}.

For each q∈Q, define B_q as the number of proper q-divisor hits across both endpoints of all pairs in S_z, counting each endpoint once. Set B=Σ_q B_q, let D count pairs of distinct q,r∈Q dividing the **same** composite endpoint, and let SS count surviving pairs with both endpoints composite. As each endpoint <E< (z+1)^3, it has at most two distinct q∈Q hits. Then

$$\boxed{G=T-B+D+SS,\qquad G\ge T-B+D.}$$

Define the exact rational per-prime physical phase error, its L1 budget and the ideal main term:

$$\varepsilon_q=B_q-\frac{2T}{q},\qquad \mathcal L=\sum_{q\in Q}|\varepsilon_q|,\qquad A=T\left(1-2\sum_{q\in Q}\frac1q\right).$$

Since Σ ε_q≤Σ|ε_q|, **the new universal sufficient certificate is**

$$\boxed{\quad A+ D>\mathcal L\quad\Longrightarrow\quad G>0.\quad}$$

It is independent of an input Goldbach pair census: T, B_q and D are computed by modular divisibility on the physical candidate carrier. It is not, by itself, a universal proof because the strict inequality remains unproved for arbitrary E.

## Three exact structural lemmas

### 1. Reflection transfers two-sided tail incidences to one scalar interval

Let V_z be the symmetric **oriented** set of odd integers x in [a_min,E−a_min] for which neither x nor E−x has a proper small-prime divisor ≤z. Reflection x↔E−x is a bijection of V_z. Let d=1 if E/2 is odd and belongs to V_z, otherwise d=0. Then

$$|V_z|=2T-d.$$

For q∈Q, let J_q=#{x∈V_z:q|x, q<x} and d_q=1 only if the admitted odd diagonal x=E/2 is properly divisible by q. Then

$$\boxed{B_q=J_q+d_q.}$$

This equality is exact regardless of whether q|E. The second term is necessary: the diagonal contributes both endpoint hits in B_q but occurs once in the symmetric scalar carrier. B096 independently verified the formula for every q of each of 32 selected targets, including E=50 (diagonal 25+25, q=5 gives J=1, d_q=1, B_q=2).

### 2. First-tail-owner peeling has a monotone raw capacity margin

For a survivor pair s, let m(s) be the total number of proper tail-prime endpoint incidences. At a prime stage q, remove every currently remaining pair hit by q, along with all its remaining tail incidences. No removed pair has an earlier q hit (it survived earlier stages). Therefore

$$\boxed{[T_{\rm next}-B_{\rm next}]-[T_{\rm prev}-B_{\rm prev}]=\sum_{s\,\text{newly removed}}(m(s)-1)\ge0.}$$

At the last tail stage, all composites have an LPF at most H and so T_final=G and B_final=0. Thus

$$\boxed{G-(T_z-B_z)=\sum_{s\in S_z\setminus G}(m(s)-1)=D+SS.}$$

This gives an exact owner-assignment interpretation of the second-overlap and double-endpoint compensation. It does **not** itself prove G>0; its strength is that an independently established positive margin is preserved by later owner stages.

### 3. Positive baseline eventually follows from a classical theorem

**Outside mathematical context, not established by the historical files:** Mertens’s theorem on reciprocals of primes says Σ_{p≤x}1/p=log log x+M+o(1). Since z∼E^(1/3) and H∼E^(1/2),

$$\boxed{2\sum_{z<q\le H}\frac1q=2\log(3/2)+o(1)=0.8109302162\ldots+o(1).}$$

Hence the ideal coefficient tends to 1−2log(3/2)=0.1890697838…>0. This proves positivity for all sufficiently large E, but gives no explicit cutoff and no physical-prefix error bound. Finite small E and a universal bound for the absolute phase L1 remain separate tasks.

## Finite numerical evidence — independently checked, not all-target closure

| E | T | B | D | SS | G | A ideal | L1 phase error | A−L1 | A−L1+D |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 50 | 4 | 2 | 0 | 1 | 3 | 2.40 | 0.40 | 2.00 | 2.00 |
| 182 | 9 | 8 | 2 | 2 | 5 | 3.41 | 3.68 | -0.27 | 1.73 |
| 286 | 11 | 4 | 2 | 1 | 10 | 7.31 | 0.31 | 7.00 | 9.00 |
| 10,006 | 195 | 145 | 31 | 11 | 92 | 59.54 | 21.27 | 38.27 | 69.27 |
| 99,330 | 4,627 | 3,698 | 822 | 415 | 2,166 | 1,287.45 | 358.45 | 929.00 | 1,751.00 |
| 100,000 | 1,714 | 1,363 | 310 | 147 | 808 | 476.92 | 144.15 | 332.77 | 642.77 |
| 100,002 | 3,068 | 2,480 | 547 | 284 | 1,419 | 853.66 | 269.06 | 584.61 | 1,131.61 |
| 480,002 | 4,956 | 4,227 | 855 | 586 | 2,170 | 1,212.44 | 500.00 | 712.44 | 1,567.44 |
| 1,000,000 | 12,837 | 11,224 | 2,177 | 1,608 | 5,398 | 2,689.02 | 1,093.03 | 1,595.99 | 3,772.99 |

Across 1,188 sample targets (E from 6 to 1,000,000, densely selected at the low end), the uncompensated A>L1 inequality was true at 1,187 targets, with sole failure at E=182 (exact rational bound −3/11, actual T−B=1). The compensated A+D>L1 inequality was true at **1,188/1,188**. The independent scalar audit covered 32 selected targets, and exact Fraction arithmetic covered 32.

**No universal prime-phase cancellation:** E=99,330 has all 50 tail q-phase errors strictly positive, so Σ|ε|=Σ ε and no cross-q cancellation occurs. At E=1,000,000, 138 q phases are positive and five negative; the absolute net-to-L1 ratio is ≈0.9844 (little cancellation). The primary scan observed mixed positive and negative phase signs at 999 targets and 30 with all nonzero-tail q phases positive. Universal claims that these errors *must* cancel are therefore false.

**Rational edge case:** at E=182 the uncompensated L1 lower bound is exactly −3/11; adding D=2 gives **19/11>0** without assuming cancellation. All 32 selected exact-rational compensated certificates were positive.

### Prime reciprocal finite diagnostics, different from the proof

| E | z | H | 2Σ1/q | 1−2Σ1/q |
|---:|---:|---:|---:|---:|
| 1,000,000 | 100 | 999 | 0.790525852 | 0.209474148 |
| 100,000,000 | 465 | 9,999 | 0.793346921 | 0.206653079 |
| 10,000,000,000 | 2,155 | 99,999 | 0.804505323 | 0.195494677 |
| 1,000,000,000,000 | 10,000 | 999,999 | 0.808536305 | 0.191463695 |

The four large-scale reciprocals were evaluated by a new sieve of primes ≤1,000,000; they are not finite Goldbach verifications. Only the limiting statement follows from the **classical external theorem**.

## Verified audit scopes and accounting

| Audit | Targets | Counted instrumented predicate/identity evaluations | Outcome |
|---|---:|---:|---|
| Primary modular masks, q-phase and first-striker telescope | 1,188 | 221,985,043 | PASS; 1,097 source comparisons |
| Independent scalar trial division, reflected census, sampled stage recomputation | 32 | 52,560,191 | PASS |
| Exact rational L1 and second-overlap bounds | 32 | 2,789 | PASS |
| Finite reciprocal prime sums | 4 | 1,078,503 | PASS |
| **Combined** | Heterogeneous populations | **275,626,526** | **Zero unexpected failures** |

**Counting caveat:** the combined figure counts explicitly indexed modular predicate positions (including vectorized NumPy operations), repeated scalar divisibility evaluations, source equality checks and finite sieve cells. These are *not* independent theorem proofs or individually kernel-checked Lean steps. The independent audit uses a separate scalar implementation with its own primality sieve, and the exact rational audit uses Fraction rather than floating comparisons.

## Source custody: seven carried-forward originals

All seven original datasets are unchanged: each local copy matches the exact SHA-256 and byte size recorded in Batch 095. Only S03 was directly used for new row-value comparisons; the other six were checked for custody and cited as the earlier data lineage, **not** counted as freshly reprocessed row-level audits.

| Ref | Original Drive file | Bytes | SHA-256 | B096 status |
|---|---|---:|---|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | custody / B095 context |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | custody / B095 context |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | source comparison: 1,097 interior targets |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | custody / B095 context |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` | custody / B095 context |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` | custody / B095 context |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | custody / B095 context |

Related prior checkpoint: [Batch 095 Verified Arithmetic](https://drive.google.com/file/d/14aKQ5RfSql7LxDE0xB3Vhve6md4BLqY1/view). It is a contextual source, not included among the seven original-file custody hashes.

## Lean theorem sequence for Sol — schematic, uncompiled

```lean
-- Replace names and finite-carrier interfaces with those actually in FiberSpaceCombined.
-- No axioms or sorry accepted in closure kernel.
-- All Q sums are rational. q proper-hit counts are natural.

-- source: exact mirrored two-endpoint incidence counted as one
-- reflected x interval plus explicit diagonal term.
theorem tail_reflection (E q : ℕ) :
  tailIncidence E q = symmetricProperDivisible E q + diagonalExtra E q := by
  ...

-- source: each eliminated paired candidate has >=1 remaining tail hit.
theorem capacity_margin_monotone (E : ℕ) (q : ℕ) :
  currentT E (nextStage q) - currentB E (nextStage q) >=
  currentT E (stage q) - currentB E (stage q) := by
  ...

-- per-prime discrepancy is a computable rational count, not an assumed asymptotic.
def phaseError (E q : ℕ) : ℚ :=
  (tailIncidence E q : ℚ) - 2 * (survivorCount E : ℚ) / q
def phaseL1 (E : ℕ) : ℚ :=
  ∑ q ∈ primeTail E, |phaseError E q|
def mainTerm (E : ℕ) : ℚ :=
  (survivorCount E : ℚ) * (1 - ∑ q ∈ primeTail E, 2 / (q : ℚ))

theorem compensated_absolute_phase_certificate (E : ℕ)
  (h : phaseL1 E < mainTerm E + (sameEndpointSecondOverlap E : ℚ)) :
  0 < goldbachPairCount E := by
  -- use exact G = T-B + D + SS and triangle inequality.
  ...
```

The schematic `capacity_margin_monotone` uses ℤ for signed differences in a real Lean implementation (natural subtraction is truncated); the displayed natural subtraction above is for orientation only. The actual theorem should cast to ℤ/ℚ, and the `...` placeholders mean **this is not compiled Lean code**.

### Remaining independent task — mathematically decisive

Produce a universally valid arithmetic bound on the **absolute physical-prefix q-phase budget**, without using prime-pair counts, strong enough to prove

$$\boxed{\sum_{q\in Q}\left|B_q-2T/q\right| <T\left(1-2\sum_{q\in Q}1/q\right)+D.}$$

The Mertens asymptotic establishes eventual main-term positivity, not this inequality. If it fails for some E, the signed exact condition or the stronger SS compensation can still hold; a failure of the sufficient inequality is not a Goldbach counterexample. Do not conclude otherwise. A proof to infinity requires a genuine uniform phase-budget inequality (or a different independent strict bound), plus finite base cases.

## Numbered source-linked and derived findings
**Evidence codes:** S=source custody/statement; M=universal derived arithmetic lemma; F=finite verified computation; X=external established mathematical theorem; R=recommended next formalization, not a theorem. Every finite assertion is scoped to the tested sample.

#### PR-096-001 · S
Seven original dataset files are preserved with unchanged SHA-256 from Batch 095. | Basis: S01–S07.

#### PR-096-002 · S
Original cube-depth target table distinguishes total and interior carriers. | Basis: S03.

#### PR-096-003 · S
Interior physical carrier imposes the strict small-prime cutoff a>z. | Basis: S03.

#### PR-096-004 · S
The source explicitly separates PP, PS, SP and SS populations. | Basis: S03.

#### PR-096-005 · S
Earlier CRT owner proxy has a different target range from the cube-depth table. | Basis: S02,S03.

#### PR-096-006 · S
Owner-capacity and exclusive-coverage detailed files are separate sieve stages. | Basis: S05,S06.

#### PR-096-007 · S
Only S03 was freshly source-compared at row level in this batch. | Basis: S03.

#### PR-096-008 · M
The tail horizon H=⌊√(E−3)⌋ covers an odd interior composite endpoint’s least prime factor. | Basis: Derived from E, z, H.

#### PR-096-009 · M
A cube-depth survivor endpoint has no prime divisor ≤z. | Basis: Derived from small-sieve definition.

#### PR-096-010 · M
Each composite endpoint surviving cube-depth has at most two distinct proper tail prime factors. | Basis: Derived from (z+1)^3>E.

#### PR-096-011 · M
Each composite endpoint surviving cube-depth has at least one proper tail prime factor q≤H. | Basis: Derived from least-prime-factor bound.

#### PR-096-012 · M
Endpoint-incidence count B=Σ_q B_q counts the two ends separately. | Basis: Definition.

#### PR-096-013 · M
D counts duplicate prime hits on one endpoint, never duplicates across endpoints. | Basis: Definition.

#### PR-096-014 · M
SS counts composite–composite survivors once per complementary pair. | Basis: Definition.

#### PR-096-015 · M
The exact paired species identity is G=T−B+D+SS. | Basis: Proof via endpoints.

#### PR-096-016 · M
A universal sufficient capacity certificate is T−B+D>0. | Basis: M-015.

#### PR-096-017 · M
Physical per-prime phase error ε_q=B_q−2T/q is rational and exact. | Basis: Definition.

#### PR-096-018 · M
The signed discrepancy Δ=Σ ε_q is exact. | Basis: M-017.

#### PR-096-019 · M
The absolute phase budget L1=Σ|ε_q| bounds Δ above. | Basis: Triangle inequality.

#### PR-096-020 · M
The compensated absolute certificate A+D>L1 implies G>0. | Basis: M-015,M-019.

#### PR-096-021 · M
Reflection maps the low endpoint to the upper endpoint on the symmetric scalar carrier. | Basis: Involution x↔E−x.

#### PR-096-022 · M
The oriented symmetric carrier size is |V|=2T−d with diagonal indicator d. | Basis: M-021.

#### PR-096-023 · M
For each tail q the exact incidence is B_q=J_q+d_q. | Basis: M-021,M-022.

#### PR-096-024 · M
If the diagonal is not an odd admissible position, d_q=0 for every q. | Basis: Definition.

#### PR-096-025 · M
E=50 midpoint 25+25 requires the explicit +1 diagonal correction for q=5. | Basis: M-023.

#### PR-096-026 · M
A first-tail-owner stage removes candidates with at least one q incidence. | Basis: Definition.

#### PR-096-027 · M
Deleting a candidate of remaining multiplicity m changes T−B by m−1≥0. | Basis: Counting.

#### PR-096-028 · M
The raw capacity margin T−B is monotone as prime-owner stages advance. | Basis: M-027.

#### PR-096-029 · M
After all q≤H stages, T=G and B=0 exactly. | Basis: M-011.

#### PR-096-030 · M
The stage-gain telescope is D+SS exactly. | Basis: M-015,M-029.

#### PR-096-031 · X
Prime-reciprocal Mertens theorem gives Σ_{p≤x}1/p=log log x+M+o(1). | Basis: Classical external theorem.

#### PR-096-032 · X
For cube/square cutoffs 2Σ_{z<q≤H}1/q→2log(3/2). | Basis: M-031.

#### PR-096-033 · X
The asymptotic ideal margin coefficient tends to 1−2log(3/2)>0. | Basis: M-032.

#### PR-096-034 · F
1,188 sample targets were modular-profile audited through E=1,000,000. | Basis: Primary audit.

#### PR-096-035 · F
1,097 target summaries matched the original interior capacity table. | Basis: S03.

#### PR-096-036 · F
32 targets were reconstructed independently with scalar trial division and reflection. | Basis: Secondary audit.

#### PR-096-037 · F
32 selected compensated bounds were verified with exact Fractions. | Basis: Rational audit.

#### PR-096-038 · F
1,187 of the 1,188 targets satisfy A>L1. | Basis: Primary audit.

#### PR-096-039 · F
The only tested A>L1 failure is E=182 with bound exactly −3/11. | Basis: Primary + rational.

#### PR-096-040 · F
At E=182, the same-endpoint second overlap D=2 raises the exact certificate to 19/11. | Basis: Primary + rational.

#### PR-096-041 · F
The compensated bound A+D>L1 holds at all 1,188 sampled targets. | Basis: Primary audit.

#### PR-096-042 · F
At E=99,330 all 50 tail-prime phase errors are positive: no cross-prime sign cancellation. | Basis: Primary + secondary.

#### PR-096-043 · F
At E=1,000,000, 138 q phases are positive and only five negative. | Basis: Primary audit.

#### PR-096-044 · F
The E=1,000,000 ratio |Δ|/L1 is about 0.9844, indicating weak sign cancellation. | Basis: Primary audit.

#### PR-096-045 · F
Mixed signed phases occur at 999 sampled targets. | Basis: Primary audit.

#### PR-096-046 · F
Nonzero-tail q-phase errors are all positive at 30 sampled targets. | Basis: Primary audit.

#### PR-096-047 · F
The independent stage rechecking found no decreasing T−B stage. | Basis: Secondary audit.

#### PR-096-048 · F
Four large finite prime-reciprocal sums were calculated through E=10^12 without a Goldbach scan. | Basis: Prime harmonic audit.

#### PR-096-049 · R
Formalize the single-interval reflection lemma with explicit diagonal correction in Lean. | Basis: M-023.

#### PR-096-050 · R
Formalize T−B stage monotonicity using ℤ or ℚ (not truncated natural subtraction). | Basis: M-028.

#### PR-096-051 · R
Seek a uniform L1 phase budget with second-overlap compensation, not automatic cancellation. | Basis: M-020.

#### PR-096-052 · R
Pair the eventually positive ideal main term with an explicit finite cutoff and base-case proof. | Basis: M-033.

