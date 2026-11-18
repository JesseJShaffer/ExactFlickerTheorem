# Batch 081 — Verified Arithmetic and Lean Revision Review
**5UP-MUR-Space · Initial Testing / Unorganized Downloads independent review · 15 October 2026**

## Scope and custody
This batch reviews **23 distinct Drive source occurrences**, comprising 9 historical Lean revisions, 5 TXT/Markdown reviews, 1 Python FFT source, 5 companion JSON/CSV files, and 3 PDFs. It records **42 numbered, source-linked findings**. The 23 source occurrences include two byte-identical revision pairs; each is retained as an occurrence for provenance. Source folders were read-only.

The comparison baseline is Batch 080 and the V69 kernel review in `ProjectReview/Batches`. The status vocabulary distinguishes (i) universal arithmetic identities; (ii) historical Lean statements with explicit hypotheses and source proof bodies; (iii) finite results independently reproduced; and (iv) source-reported numerical or proposed bounds.

## Principal universal arithmetic identities
For every odd prime `p≥3`, the local correlation identity is

\[\left(1-\frac1{(p-1)^2}\right)\left(1-\frac1p\right)^2=1-\frac2p.\]

At `p=2`, the baseline, independent square, and correction are `1/2`, `1/4`, and `2`, respectively. A paired prime p divides the even target `2k` exactly when p divides k; then the local forbidden residues coincide and the number of survivors in `ZMod p` increases from `p−2` to `p−1`. These identities hold for every admissible p and k, without a finite bound. The local formula transfers directly into the Track BC/V69 correlated-capacity layer.

For the finite correction product `C(k)` used in the historical sources, the exact implication for **all integers k≥131** is

\[C(k)\ge\frac{131}{100}\quad\Longrightarrow\quad 13k\le10(k-1)C(k).\]

Its proof is `131(k−1)≥130k ⇔ k≥131`. The separate Lean source `CorrectionProductBound-old` gives the symbolic prefix/tail product bound as a theorem depending on its imported tail library. Together with the signed boundary-defect inequality these form a **conditional** lower-cardinality bridge in `CorrectionThreshold (1).lean`.

## Finite validation results
- Independent vector/FFT audit: **415,477 checks**, zero failures; k=2..100,000, plus exact-rational small cases and CRT residue checks.
- Independent pure-standard-library audit: **5,009 checks**, zero failures; direct prime pair enumeration and exact rational arithmetic for k=2..1000, plus 60-chunk source receipt validation.
- Combined audit checks: **420,486 PASS**. The original 15-million-midpoint experiment is recorded as a historical receipt; the present recheck independently reproduces the 100,000-midpoint prefix and all source exception rows.
- Boundary exceptions in the original dataset and reproduced prefix: `k=4,6,9,49` (E=8,12,18,98). Correction threshold exceptions: `k=2,5,6,7,13`. All remaining k=2..100,000 pass the respective displayed finite tests.
- The historical summary covers `k=2..15,000,000` in **60 consecutive chunks**, with 200 retained worst-case records. Original source reports four boundary failures and five correction failures for this full scope.

## Numbered theorem, proof, method, and source findings
### PR-081-001 — Exact local correlation factor
**Status:** universal. **Sources:** [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S07](https://drive.google.com/file/d/1NIunJwFJnY1xsSJ7igrVP-2_CtO4qZfH/view), [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view).
For every odd prime p, `(1-2/p) = (1-1/(p-1)^2)(1-1/p)^2`. Clearing denominators proves the identity for all p≥3. This is a universal identity linking the paired sieve to independent endpoint factors.

### PR-081-002 — Exceptional factor at two
**Status:** universal. **Sources:** [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S07](https://drive.google.com/file/d/1NIunJwFJnY1xsSJ7igrVP-2_CtO4qZfH/view).
The source distinguishes the prime 2: baseline correlated factor `1/2`, independent paired factor `1/4`, correction factor `2`. The same exact factorization holds at 2.

### PR-081-003 — Resonance raises local survival
**Status:** universal. **Sources:** [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view).
For odd prime p dividing 2k, the two excluded residues coincide, raising survival from `(p-2)/p` to `(p-1)/p`. The exact boost is `(p-1)/(p-2)`.

### PR-081-004 — Finite generator membership
**Status:** universal. **Sources:** [S02](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view), [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view).
The source probe activates p at `p²≤2k`. The applicable generator set is therefore `primeGenerators(k)={p prime:p²≤2k}`, including p=2 for k≥2.

### PR-081-005 — Baseline-to-correlated dominance
**Status:** universal conditional on definitions. **Sources:** [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S07](https://drive.google.com/file/d/1NIunJwFJnY1xsSJ7igrVP-2_CtO4qZfH/view).
Nonnegative local survival factors permit multiplication of pointwise lower bounds: the baseline product is at most the target-specific correlated density. This is recorded by `baselineDensity_le_correlatedDensity`.

### PR-081-006 — Correction product identity
**Status:** universal. **Sources:** [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view).
For every finite generator set, the baseline density equals `localCorrectionProduct(k) * ∏(1-1/p)^2`. This is factor multiplication of the universal local formula.

### PR-081-007 — Odd prime correction decreases
**Status:** universal. **Sources:** [S02](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view), [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view).
Each odd correction factor `1-1/(p-1)^2` lies strictly between 0 and 1. Adding odd primes lowers the finite correction product, while the special factor at two stays 2.

### PR-081-008 — Prefix through 127
**Status:** Lean source theorem. **Sources:** [S02](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view).
The old product-bound Lean source splits a fixed prime prefix through 127 from the active tail, identifies disjoint sets, and factors the enlarged product. Its imported `CorrectionProductTail` supplies the analytic tail dependencies.

### PR-081-009 — Global rational lower product target
**Status:** Lean source theorem. **Sources:** [S02](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view).
`localCorrectionProduct_ge_131_div_100` states `131/100 ≤ product(k)` for every k≥2, invoking the certified prefix and symbolic tail imported by the source. This is a fully explicit arithmetic proposition in the historical Lean source.

### PR-081-010 — Threshold reduction at k=131
**Status:** universal conditional. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view), [S02](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view).
If `product(k)≥131/100` and k≥131, then `13k≤10(k−1)product(k)`. Proof: `131(k−1)≥130k` is exactly k≥131.

### PR-081-011 — Boundary-defect bridge
**Status:** conditional Lean consumer. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view).
`h_pair_bridge_of_defect_ge_131` supplies `convergentGoldbachLimit(k) ≤ |goldbachSet(k)|` from the boundary-defect hypothesis and k≥131, with the product bound furnished by the earlier module.

### PR-081-012 — Product certificate retains explicit inputs
**Status:** Lean dependency. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view).
The threshold consumer references `goldbachBoundaryDefect`, `correlatedGoldbachMain`, and the previously imported `h_pair_bridge_of_correction_and_defect`. Their actual definitions determine how source conditions connect to the physical carrier.

### PR-081-013 — Order-sensitive sum bridge
**Status:** conditional Lean consumer. **Sources:** [S03](https://drive.google.com/file/d/1CvsI1tplwhOWnHn7nLyzvmw7mDn9F38j/view), [S04](https://drive.google.com/file/d/1gwrYtbKmUJsX1iCuZm8c4I_BGgk7M8vc/view), [S05](https://drive.google.com/file/d/1LTGRYAL6fBgJCbwdFyprAm1isYS1ln_1/view).
The historical `GoldbachStep1Conditional` defines a sorted generator list and keeps equality between `sumInverseDensity` and `listSum` as the named hypothesis `h_sum_bridge`.

### PR-081-014 — Positive telescope product
**Status:** universal conditional. **Sources:** [S05](https://drive.google.com/file/d/1LTGRYAL6fBgJCbwdFyprAm1isYS1ln_1/view).
Given that sum bridge, `1-sumInverseDensity = ∏(1-1/p)` is positive for prime generators p≥2. The proof uses finite multiplication of positive terms.

### PR-081-015 — Positive pair bridge
**Status:** conditional Lean consumer. **Sources:** [S05](https://drive.google.com/file/d/1LTGRYAL6fBgJCbwdFyprAm1isYS1ln_1/view), [S09](https://drive.google.com/file/d/1DeE2xdBsKpLecnCpp-sixP5cReEj_RCE/view).
The historical `goldbach_verified_conditional` invokes a second explicit hypothesis comparing the prime-pair cardinality with a positive squared product. Positivity of the integer cardinality follows.

### PR-081-016 — Lean revision duplicate custody
**Status:** source comparison. **Sources:** [S03](https://drive.google.com/file/d/1CvsI1tplwhOWnHn7nLyzvmw7mDn9F38j/view), [S04](https://drive.google.com/file/d/1gwrYtbKmUJsX1iCuZm8c4I_BGgk7M8vc/view), [S05](https://drive.google.com/file/d/1LTGRYAL6fBgJCbwdFyprAm1isYS1ln_1/view).
`GoldbachStep1Conditional (1)` and `(2)` are byte-identical. The `(3)` copy revises explicit casts and a list-induction `change` step while retaining the two mathematical bridge hypotheses.

### PR-081-017 — LocalSurplus duplicate custody
**Status:** source comparison. **Sources:** [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S07](https://drive.google.com/file/d/1NIunJwFJnY1xsSJ7igrVP-2_CtO4qZfH/view).
`LocalSurplus (1)` and `(2)` are byte-identical. The imported `PairedBridge` is a visible dependency and all product-comparison declarations have proof bodies at source level.

### PR-081-018 — PairedObstruction minFac revision
**Status:** Lean revision. **Sources:** [S08](https://drive.google.com/file/d/1B10HOQmq5YRmwZlRSVu_4XSMJ_RegMCo/view).
The `(1)` version expands the composite `minFac` upper bound into explicit `Nat.minFac_le` and inequivalence steps. Its prime-obstruction bridge still requires endpoint positivity and square-root cutoff guards.

### PR-081-019 — Goldbach revision inventory
**Status:** Lean revision. **Sources:** [S09](https://drive.google.com/file/d/1DeE2xdBsKpLecnCpp-sixP5cReEj_RCE/view).
`Goldbach (1)` retains the inverse-density telescope and ordered sum comparison. Version comparison is tracked by SHA rather than silently merging theorem types.

### PR-081-020 — Historical Lean source status
**Status:** static scan. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view), [S02](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view), [S03](https://drive.google.com/file/d/1CvsI1tplwhOWnHn7nLyzvmw7mDn9F38j/view), [S04](https://drive.google.com/file/d/1gwrYtbKmUJsX1iCuZm8c4I_BGgk7M8vc/view), [S05](https://drive.google.com/file/d/1LTGRYAL6fBgJCbwdFyprAm1isYS1ln_1/view), [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S07](https://drive.google.com/file/d/1NIunJwFJnY1xsSJ7igrVP-2_CtO4qZfH/view), [S08](https://drive.google.com/file/d/1B10HOQmq5YRmwZlRSVu_4XSMJ_RegMCo/view), [S09](https://drive.google.com/file/d/1DeE2xdBsKpLecnCpp-sixP5cReEj_RCE/view).
Source scans show zero custom `axiom` declarations and zero `sorry` tokens in the nine reviewed Lean revisions; receiving-kernel compilation and imported module axioms remain separate verification milestones.

### PR-081-021 — Boundary probe method
**Status:** method. **Sources:** [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view).
The research script constructs prime-pair counts by convolution, includes the diagonal prime midpoint, and tests `13 G(2k)≥10 C_main(k)` with the target-specific correlated density.

### PR-081-022 — Recorded 15-million-midpoint domain
**Status:** historical empirical. **Sources:** [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view), [S16](https://drive.google.com/file/d/1565KDkoF4alpiLxP2FX2ZZd5Jl6JbcD7/view), [S20](https://drive.google.com/file/d/1vb9w37CFurSDq0SUOzjI_ii_Mb2PJa-2/view).
The source summary records a 15,000,000-midpoint FFT run covering even targets through 30,000,000, with 60 contiguous chunk records. The report preserves its run receipt as historical finite evidence.

### PR-081-023 — Four reported boundary exceptions
**Status:** finite independently replicated. **Sources:** [S17](https://drive.google.com/file/d/15yRQrKYGlFK48fkouc6uIBGJFhni8aWS/view).
The source CSV identifies exactly k=4,6,9,49 (even targets 8,12,18,98) where `13 G−10 C_main` is negative. These values are independently reproduced by finite exact arithmetic.

### PR-081-024 — Five reported correction-threshold exceptions
**Status:** finite independently replicated. **Sources:** [S18](https://drive.google.com/file/d/150m2zziSz6Q_TLzFdMkWfc8ETNnjfEtW/view).
The separate source CSV identifies k=2,5,6,7,13 where `10(k−1)product(k)<13k`. These values are independently reproduced by finite exact arithmetic.

### PR-081-025 — Independent FFT prefix check
**Status:** finite independently replicated. **Sources:** [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view), [S17](https://drive.google.com/file/d/15yRQrKYGlFK48fkouc6uIBGJFhni8aWS/view), [S18](https://drive.google.com/file/d/150m2zziSz6Q_TLzFdMkWfc8ETNnjfEtW/view).
A fresh 100,000-midpoint convolution and factor scan matches both exception lists exactly; the original FFT producer was separate.

### PR-081-026 — Independent exact rational check
**Status:** finite independently replicated. **Sources:** [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view), [S17](https://drive.google.com/file/d/15yRQrKYGlFK48fkouc6uIBGJFhni8aWS/view), [S18](https://drive.google.com/file/d/150m2zziSz6Q_TLzFdMkWfc8ETNnjfEtW/view).
An independent rational calculation with direct prime-pair counting through k=1200 reproduces both exception lists, including the p=2 factor and target-resonance boosts.

### PR-081-027 — Rounding and precision custody
**Status:** finite numerical. **Sources:** [S16](https://drive.google.com/file/d/1565KDkoF4alpiLxP2FX2ZZd5Jl6JbcD7/view).
The source run reports maximum FFT integer-rounding residual about 2.3283×10^-10 at k≤15,000,000. The fresh k≤100,000 prefix run reports maximum residual about 1.8190×10^-12.

### PR-081-028 — Worst-case records and chunks
**Status:** finite dataset structure. **Sources:** [S19](https://drive.google.com/file/d/1YR5bUDkWLYLuQ-BEg9BhmkwDBeZ52yZf/view), [S20](https://drive.google.com/file/d/1vb9w37CFurSDq0SUOzjI_ii_Mb2PJa-2/view).
The 200 retained worst-case records are sorted by actual/main ratio. The 60 chunk intervals partition k=2..15,000,000 consecutively; exception totals agree with the source CSVs.

### PR-081-029 — Historical 663 crossing context
**Status:** source-reported research. **Sources:** [S21](https://drive.google.com/file/d/1skSF_9HQ4jGzdPLiMgr4myzHP2QZsDwp/view).
The 45-page discussion reports a numerically located geometric-squeeze crossing at k=663 using a dense-regime safety buffer. This is kept with its modeled Lemma A/B assumptions for the next proof-bound comparison.

### PR-081-030 — Dense-margin finite safety buffer
**Status:** source-reported finite. **Sources:** [S14](https://drive.google.com/file/d/1iGMBfHq61ICpmNv5TB43WVH4Opjymu2d/view), [S21](https://drive.google.com/file/d/1skSF_9HQ4jGzdPLiMgr4myzHP2QZsDwp/view).
The dense-bound research text reports an observed undercount 72.4993 on 49,994 shells and proposes a +74 buffer for that tested range. The mathematical all-k extension has a named analytic inequality target.

### PR-081-031 — Historical CRT counterexample: coincident roots
**Status:** universal formula + example. **Sources:** [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view).
The 10-page audit gives p=3, midpoint M=3: local roots ±M collide, leaving p−1=2 surviving residues rather than p−2=1. The independent CRT test reproduces the general rule.

### PR-081-032 — Physical interval versus primorial period
**Status:** mathematical scope. **Sources:** [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view), [S23](https://drive.google.com/file/d/1yXmRQNcZK4L-HGtYLuQxMdsiL-M-vFQk/view).
The audit distinguishes exact complete-period CRT survivor counts from their placement in a finite physical interval. A complete primorial period can exceed the target domain by many orders of magnitude.

### PR-081-033 — Rough semiprime counterexample
**Status:** finite counterexample. **Sources:** [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view).
The audit documents E=74, midpoint 37, radius 12, endpoints 25 and 49: both can survive a cube-root rough sieve while both remain composite. Sector separation retains these cases explicitly.

### PR-081-034 — Prime self-divisor correction
**Status:** finite counterexample. **Sources:** [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view).
The source audit records E=14: a naïve product-divisibility sieve rejects the valid pair (3,11) when 3 divides its own endpoint. Proper ownership retains this genuine witness.

### PR-081-035 — Natural subtraction under modular periods
**Status:** universal arithmetic caution. **Sources:** [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view).
`M²−R²` in naturals truncates whenever R>M, so a periodic identity should use `ZMod` or integer arithmetic, with the physical carrier retaining explicit interval bounds.

### PR-081-036 — Parity and paired geometry
**Status:** method integration. **Sources:** [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view), [S23](https://drive.google.com/file/d/1yXmRQNcZK4L-HGtYLuQxMdsiL-M-vFQk/view).
The source audit and Brun discussion emphasize distinct conditions: CRT periodic roughness is exact, while two-prime positivity requires a physical, same-target lower bound strong enough to beat semiprime sectors.

### PR-081-037 — Sieve weighting alternatives
**Status:** historical method. **Sources:** [S23](https://drive.google.com/file/d/1yXmRQNcZK4L-HGtYLuQxMdsiL-M-vFQk/view).
The Brun discussion covers Bonferroni truncation, Selberg square weights, smooth cutoff strategies, and the parity barrier. These are alternative methods for bounding the proper-owner union and residual.

### PR-081-038 — Historical Lean review distinction
**Status:** historical review. **Sources:** [S10](https://drive.google.com/file/d/1jbayxc3_XmrluBHExtPEiaIH_EUz_fSP/view), [S11](https://drive.google.com/file/d/1oycpsen00OlxUPRczc0twrZ25AyWKrPu/view), [S12](https://drive.google.com/file/d/1bzHz4ffoG0sp2CGgvAUQ6piJ_jCdhI82/view), [S13](https://drive.google.com/file/d/1ST_PLOdpc9aekbQpE8wAIaMPj0yZMWmh/view).
The adversarial and CRT-review texts record finite `decide` tactics, explicit `sorry` snippets in proposed CRT bridges, and source-level interpretations. These are retained as documentation of earlier proof directions.

### PR-081-039 — Verified direct prime pair counts
**Status:** finite independently replicated. **Sources:** [S17](https://drive.google.com/file/d/15yRQrKYGlFK48fkouc6uIBGJFhni8aWS/view), [S18](https://drive.google.com/file/d/150m2zziSz6Q_TLzFdMkWfc8ETNnjfEtW/view).
The second independent audit uses trial division to count every unordered prime pair for k=2..1000; its exact rational thresholds agree with the historical exception lists.

### PR-081-040 — All-target formal endpoint definitions
**Status:** project relationship. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view), [S08](https://drive.google.com/file/d/1B10HOQmq5YRmwZlRSVu_4XSMJ_RegMCo/view), [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view).
The exact identities should be transported to V69 with one consistently defined physical carrier (including midpoint resonance) and one consistent prime self-divisor exception policy.

### PR-081-041 — V69 bilateral algebraic closure consumer
**Status:** project synthesis. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view), [S06](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view), [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view).
For aligned carrier definitions, the V69 review records `G+H+B*=|Q*|+J`. This gives the closure gate `|Q*|+J≥H+B*+1` when its independent physical placement estimates are established.

### PR-081-042 — Recommended next Lean modules
**Status:** project recommendation. **Sources:** [S01](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view), [S15](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view), [S22](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view), [S23](https://drive.google.com/file/d/1yXmRQNcZK4L-HGtYLuQxMdsiL-M-vFQk/view).
Prioritize the V69 local-factor adaptor, stage-placed CRT remainder, semiprime compensation, and independent physical margin theorem; then attach the proven margin to V69D all-target/eventual-plus-finite consumers.

## Version and source integrity register
| Key | Drive source | Bytes | SHA-256 (first 16) | Category |
|---|---|---:|---|---|
| S01 | [CorrectionThreshold (1).lean](https://drive.google.com/file/d/1X27YYp1UH9h96eRg0Kk0_yl4zbenb7at/view) | 2,574 | `b4d3629f3bfbae0f` | Lean: threshold |
| S02 | [CorrectionProductBound-old.lean](https://drive.google.com/file/d/1mwxmz12WOMQadXoCVhmGbDXojVREVVEu/view) | 6,891 | `aa6baada171fe97c` | Lean: product bound |
| S03 | [GoldbachStep1Conditional (1).lean](https://drive.google.com/file/d/1CvsI1tplwhOWnHn7nLyzvmw7mDn9F38j/view) | 4,441 | `41f7f03eef40c77d` | Lean: revision |
| S04 | [GoldbachStep1Conditional (2).lean](https://drive.google.com/file/d/1gwrYtbKmUJsX1iCuZm8c4I_BGgk7M8vc/view) | 4,441 | `41f7f03eef40c77d` | Lean: byte duplicate |
| S05 | [GoldbachStep1Conditional (3).lean](https://drive.google.com/file/d/1LTGRYAL6fBgJCbwdFyprAm1isYS1ln_1/view) | 4,726 | `f7b839c97688780b` | Lean: revised explicit casts |
| S06 | [LocalSurplus (1).lean](https://drive.google.com/file/d/1sXCReTAT8kKaYPk5pf-XIS89gIXskTyW/view) | 7,151 | `98a1c8d34d511053` | Lean: revision |
| S07 | [LocalSurplus (2).lean](https://drive.google.com/file/d/1NIunJwFJnY1xsSJ7igrVP-2_CtO4qZfH/view) | 7,151 | `98a1c8d34d511053` | Lean: byte duplicate |
| S08 | [PairedObstruction (1).lean](https://drive.google.com/file/d/1B10HOQmq5YRmwZlRSVu_4XSMJ_RegMCo/view) | 5,942 | `d7ac3615833dfa66` | Lean: minFac boundary fix |
| S09 | [Goldbach (1).lean](https://drive.google.com/file/d/1DeE2xdBsKpLecnCpp-sixP5cReEj_RCE/view) | 8,193 | `359ba477235431e0` | Lean: density telescope revision |
| S10 | [Adversarial Review.txt.md](https://drive.google.com/file/d/1jbayxc3_XmrluBHExtPEiaIH_EUz_fSP/view) | 5,679 | `5eb9e5c4e531ee35` | review: shell finite Lean |
| S11 | [Adv-REviewer-2_0.txt](https://drive.google.com/file/d/1oycpsen00OlxUPRczc0twrZ25AyWKrPu/view) | 23,364 | `1554991623cf5bcb` | review: adversarial 2 |
| S12 | [Advs-Review-PArt 3.txt](https://drive.google.com/file/d/1bzHz4ffoG0sp2CGgvAUQ6piJ_jCdhI82/view) | 6,000 | `40b006b3615489a1` | review: sieve assumptions |
| S13 | [Advs-Review-PArt 4.txt](https://drive.google.com/file/d/1ST_PLOdpc9aekbQpE8wAIaMPj0yZMWmh/view) | 17,988 | `38385eb8be37f5ff` | review: CRT bridge |
| S14 | [Improving Dense Margin Proof Bounds.txt](https://drive.google.com/file/d/1iGMBfHq61ICpmNv5TB43WVH4Opjymu2d/view) | 7,389 | `b4e2af197b38a509` | research: dense margin |
| S15 | [boundary_defect_fft_probe.py](https://drive.google.com/file/d/1VhQw0JFiDgIAql94ecAdOYNsL5docQZC/view) | 12,544 | `2ebb6ea3495102b1` | Python: FFT source |
| S16 | [boundary_defect_probe_summary.json](https://drive.google.com/file/d/1565KDkoF4alpiLxP2FX2ZZd5Jl6JbcD7/view) | 650 | `e08e8699ec5e71cf` | receipt: FFT summary |
| S17 | [boundary_defect_probe_boundary_failures.csv](https://drive.google.com/file/d/15yRQrKYGlFK48fkouc6uIBGJFhni8aWS/view) | 420 | `27f1091b217e5d17` | data: boundary exceptions |
| S18 | [boundary_defect_probe_correction_failures.csv](https://drive.google.com/file/d/150m2zziSz6Q_TLzFdMkWfc8ETNnjfEtW/view) | 253 | `1e0a996a6a11e53b` | data: correction exceptions |
| S19 | [boundary_defect_probe_worst_cases.csv](https://drive.google.com/file/d/1YR5bUDkWLYLuQ-BEg9BhmkwDBeZ52yZf/view) | 20,041 | `104906d22c76e9d0` | data: worst 200 |
| S20 | [boundary_defect_probe_chunk_summary.csv](https://drive.google.com/file/d/1vb9w37CFurSDq0SUOzjI_ii_Mb2PJa-2/view) | 4,124 | `879ca2dcb9aab760` | data: 60 chunks |
| S21 | [Pursuing an Unconditional Prime Proof.pdf](https://drive.google.com/file/d/1skSF_9HQ4jGzdPLiMgr4myzHP2QZsDwp/view) | 593,413 | `150f1cb8b82b89a0` | PDF: 45-page research transcript |
| S22 | [FiveUP_Proof_Audit.pdf](https://drive.google.com/file/d/1y7pF7FNlXGcyYt5288clMWPKytJ71r-l/view) | 104,582 | `7f590438ad96086d` | PDF: 10-page independent audit |
| S23 | [Limits of Brun's Combinatorial Sieve.pdf](https://drive.google.com/file/d/1yXmRQNcZK4L-HGtYLuQxMdsiL-M-vFQk/view) | 246,316 | `486a93f8477a6cc2` | PDF: 13-page sieve discussion |

## Proof and methods architecture connecting Batch 081 to V69
1. **Track A / L1 arithmetic interface:** keep `minFac`, prime self-divisor properness, midpoint parity, and the exact `ZMod` two-root/collapsed-root statements. These are universal finite algebraic lemmas.
2. **Track B / LocalSurplus:** port the correlation-factor equality and product monotonicity. Preserve the distinction between a periodic expected CRT product and the count on the physically placed interval.
3. **Track C / first ownership:** replace raw multi-owner incidence by disjoint least-owner fibers and maintain a separate semiprime sector, using the source E=74 example as a regression.
4. **Track BC / paired carrier:** connect the source finite product and target-divisor boost with V69 aligned carrier definitions before applying capacity comparisons. Explicit resonance and diagonal handling belong here.
5. **Track F / signed discrepancy:** use Bonferroni/first-owner remainder controls to seek an independently proved, placement-sensitive strict bound over all k; compare with the historical `13G−10main` dataset.
6. **V69D finite + infinite closure consumer:** promote certified arithmetic estimates into a universal `qFloor+jFloor≥bCap+1` statement or eventual-plus-finite package. Keep every imported theorem hypothesis and `#print axioms` receipt in the handoff.

### Suggested Lean declaration sequence
```lean
-- Signatures are targets for adapting to the receiving V69 kernel.
theorem correlated_factor_odd (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) : ... := by ...
theorem correlated_roots_card (M p : ℕ) (hp : Nat.Prime p) : ... := by ...
theorem local_product_exact (k : ℕ) : ... := by ...
theorem correction_threshold_131 (k : ℕ) (hk : 131 ≤ k) (hprod : ...) : ... := by ...
theorem physical_interval_remainder_control (M z : ℕ) : ... := by ...
theorem v69_strict_placement_certificate (M : ℕ) (hM : 3 ≤ M) : ... := by ...
```
The ellipses are intentional interface placeholders. Exact types should be copied from the pinned FiberSpace receiving kernel once the new source branch is staged.

## Recommended next step — Batch 082
Review the next group of mathematical argument files and experiment code in Unorganized Downloads, especially remaining proof-audit variants, LPF residual probes, and physical placement tests. Carry the nine small-k exceptions and the E=74 / E=14 regression examples forward. Treat duplicate revisions as one mathematical source and distinct file occurrences for custody.

## Evidence and scope notes
The 15-million-midpoint FFT output, the historical k=663 crossing, and the finite dense-error buffer are preserved as source-reported experimental findings. The present independent numerical scope is k≤100,000 with an additional exact-rational audit through k=1200. Historical Lean source declarations are cataloged by theorem type and proof body; receiving-host compilation and dependency axiom reports can be attached in the next kernel integration stage.

**Research originals remain unchanged.**
