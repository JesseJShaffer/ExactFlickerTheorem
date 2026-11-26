# 5UP / OMC / MUR — Prime-Gap First-Incidence Research v1

**Date:** 2026-11-21  
**Scope:** Current `ExactFlickerTheorem` kernel, especially `LimitsAndBounds/PrimeGaps`, plus original `research/rank2_spatial_gap_bound` v07/v08 research files and the existing 5UP OMC/Rust locator.  
**Work performed:** Source inspection, mathematical derivation, retrospective predictor diagnostics, finite exact-owner experiment, independent arithmetic checks, seven regression test families. This is **not** a new world-record gap discovery and **not** a Lean build of a new module.

## 1. Source-to-consumer ledger

| Producer/source | Mathematical content | Proposed or existing consumer |
|---|---|---|
| `LimitsAndBounds/PrimeGaps/MaxPrimeGapGenerator.lean` | `smallRootSurvivorSetRQ`, `rawFutureStrikeBudgetTQ`, `rq_minus_tq_certifies_prime_survivors` (rigorous lower bound) | finite prime-bearing-window certificate, OMC rank filter |
| `LimitsAndBounds/PrimeGaps/MaxNextPrimeGap.lean` | `post_cube_root_omega_ge_three_empty`; `cube_root_cofactor_automatic_primality`; scoped subcubic species collapse | sharpen `R_Q-T_Q` into equality below the cubic frontier |
| `LimitsAndBounds/PrimeGaps/MaxNextPrimeGapInjectivity.lean` | `rough_odd_composite_lpf_injOn_short_cell` and antitone odd-cofactor spacing | disjoint owner stage and short-cell bound |
| `PrimePulseGenerator` / `PrimeProgressionPnPlusOneRules.lean` | first proper strike, `P(n+1)` wave/prime generation | reference prime generation and exact endpoint resolution |
| `FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean` and `BurauGapRepresentation.lean` | time-division rails, gap spectrum, clock relations | optional phase features/rank weights; not a primality certificate by themselves |
| `research/rank2_spatial_gap_bound/07_first_incidence_burau_capacity_predictor.py` | zero-fiber first-incidence extraction, Binet/Lucas and desynchronization model | experimental search scale prediction |
| `research/rank2_spatial_gap_bound/08_gate1_w210_analytic_vs_hl_audit.py` | W210/W2310 interior counts + Gate-1 model; maximal-tail model | separate exact-width forecast and at-least-width forecast |
| `Python/5UP_OMC_Squarorial_RecordGap_Locator_v2.py` and native Rust engine in older Python workspace | phase ranking, bitmask composite strikes, large-coordinate candidate filtering | future integration of exact-width mask and full owner credit |

Source-path names are from the user's exact kernel folder. The original Lean theorems were read, but no local Lean toolchain was available to compile a new source addition.

## 2. Definitions: three different objectives

Let `p` be a prime and `g>=4` even.

- **Exact-width first incidence**: `F(g) = min {p : p and p+g consecutive primes}`.
- **First gap of width at least g**: `F_≥(g) = min {p : nextPrime(p)-p ≥ g}`.
- **Maximal record**: a gap that is strictly greater than every previous consecutive-prime gap.

Do not conflate the first two. An earlier width-14 gap (113 to 127) does **not** prevent the later width-10 gap (139 to 149) from being the first *exact-width-10* gap.

For odd p and even g, the exact-width exclusion condition is the pointwise taut but computationally useful identity

`¬GapExactly(p,g) ↔ Composite(p) ∨ Composite(p+g) ∨ (∃ odd prime r, p<r<p+g)`

where `Composite` here means not prime for `p>=3` (no unit exception). The two endpoint predicates and the interior-prime witness are separately decidable by the existing OMC/FTDM machinery.

## 3. Model prediction audit

From the saved original 94-width v08 file (`x_scan=100,000,000`), errors are `ln(actual start) − ln(predicted start)`:

| Model | MAE, log units | Negative errors |
|---|---:|---:|
| Classical comparison | 1.1541 | 7 / 94 |
| 5UP W210 typical | 0.5131 | 44 / 94 |
| 5UP W2310 typical | 0.5037 | 48 / 94 |
| 5UP W210 maximal-tail | 1.0301 (on all 94 widths, not its intended max-only subset) | 10 / 94 |

**Critical correction:** `N_≥g(X)=1` is an expected-event crossing, **not** a rigorous first-incidence lower floor. In ten instances the true first occurrence is *earlier* than the nominal maximal-tail crossing. The gaps are 12, 14, 18, 34, 72, 112, 114, 132, 148, 210.

As an exploratory, retrospective holdout, the error envelope learned only from the 30 smallest gap widths contained 63/64 of the subsequent widths for W210 typical and W2310 typical, and 61/64 for W210 maximal-tail. The exception to the fixed W210 typical envelope was width 166. This **is not a universal interval guarantee**, nor an independent chronological prediction test. For genuine prospective search use broad logarithmic search bands and periodically evaluate held-out widths.

Among the eight archived high-scale examples, four (widths 34, 72, 112 and 148) have starts below 1e8 and are therefore inside the finite scan; only widths 222, 282, 540, 1854 have starts above 1e8. Do not treat all eight as independent out-of-sample examples.

## 4. The new exact subcubic identity

Let `I=[lo,hi]∩odd`, and define `R_Q(I)` exactly as `smallRootSurvivorSetRQ`: odd `n>=3` with no proper prime hit from `q<=Q` (`q^2<=n` and `q|n`). Let `q_next` be the least prime strictly larger than `Q`, and let `T_Q(I)` be the existing raw future strike sum over all *prime* `Q<q<=floor(sqrt(hi))`.

**Claim (provable from existing producers):** If `q_next^3 > hi` and all future owner stages are included, then

`# odd primes in I = |R_Q(I)| − T_Q(I)`.

Reasoning ledger:

1. Every composite `n∈R_Q` has `LPF(n)>=q_next` (the earlier proper owners were screened).
2. `q_next^3>hi>=n` forces `Ω(n)<=2` by the kernel's `post_cube_root_omega_ge_three_empty`.
3. Therefore a surviving composite has the form `n=q*r` with primes `q<=r`, or `q²`; its unique *proper* future strike `q²<=n` is at `q=LPF(n)`. The larger prime `r>q` cannot be a square-root-bounded proper strike.
4. Future strike sets are pairwise disjoint; their sum equals the composite cardinality. The exact prime indicator is the remaining survivor set.

For earlier Q, `R_Q−T_Q` remains a lower bound. It can be positive before the subcubic identity becomes applicable, but **the bound still requires a complete certified upper budget for all unprocessed owners**. A fixed cap below `sqrt(hi)` without an independently proved tail bound gives no valid prime certificate.

## 5. Exact finite computational result

Tested odd coordinates: `1,000,001 ... 1,003,999` (2000 odd coordinates). Every active prime ray through `floor(sqrt(1,004,000))` was included. Independent odd integer trial-divisor checks were performed *as a verification oracle*, not as the ranking/hunting engine.

**At Q=100**, `q_next=101` and `101³=1,030,301>1,004,000`:

- `|R_Q| = 481`
- `T_Q = 176`
- `|R_Q|−T_Q = 305`, exactly matching 305 independently checked odd primes
- Raw multiple future strike locations: 0 (the predicted disjoint regime)

**At Q=71**, `q_next=73` (NOT subcubic):

- `|R_Q| = 510`
- Raw future strike mass `T_Q = 209`, so rigorous conservative margin `301`
- OMC bitwise-OR union cardinality `205`, overlap credit `209−205=4`, exact prime count `510−205=305`
- `2` physical positions received more than one raw future-owner hit
- Target width `74`: all `1965` overlapping odd interior windows of length `36` have a strictly positive conservative margin; a full odd-composite run of the required length is therefore excluded within the tested interval
- Target width `72`: a full interior run exists; independent scan locates a gap of 72, `1,001,839→1,001,911`
- Among the tested Q stages, prime `71` is the smallest cutoff whose **raw** future-strike margin certifies all 74-gap interiors. This is an accounting-frontier result, **not** proof that scanning owner primes can stop at 71. The future raw budget was still evaluated through `sqrt(hi)`.

**Scope of exclusion:** No prime gap with width ≥74 can have its *entire required interior 36-odd-composite run* inside `[1,000,001, 1,003,999]`. The result does not certify a first occurrence at another coordinate, nor cover a gap whose required interior crosses the tested range boundary.

## 6. OMC-specific identity and implementation

The raw future strike budget is a *sum of hits*, so distinct prime channels striking the same physical coordinate cause overcount. OMC `u8` bitwise OR records the **union of physically struck positions** instead; `popcount` removes the collisions automatically.

For all future owners through the square-root frontier, without any cube-frontier assumption,

`#odd primes in I = |R_Q(I)| − popcount( futureOwnerMask OR on R_Q )`.

This is an exact finite sieve identity. The original `R_Q-T_Q` remains valuable *as an upper-bound-only arithmetic certificate*: if it is positive, we certify a prime even if we do not resolve/retain all physical owners individually. Its strength can be sharpened by a proved lower bound on overlap credits or by exact targeted GPF/cofactor resolution.

The research script carries both scalar multiplicity accounting and a **true packed u8-per-30 OMC OR mask** (when Q≥5), checking that u8 popcount equals its direct union count. The next compiled target is a Rust version of this owner-union mask within the existing phase-ray engine; retain exact LPF ownership and GPF quotient information separately in the audit ledger.

## 7. Practical research priorities

**P1 — exact-width exclusion in Lean (first-incidence correctness):** Build a clean `GapExactly` predicate, a complement characterization, and the exact-width `NoPriorGap` theorem. The current finite Python replay recovers first occurrences `g=10→p=139`, `g=12→p=199`, and `g=34→p=1327`. This does not demand an asymptotic uniform theorem and can be added directly beside `MaxPrimeGapGenerator.lean`.

**P2 — upgrade the proved RQ/TQ bridge to a *subcubic equality*:** Reuse `post_cube_root_omega_ge_three_empty` and the existing `rq_minus_tq_certifies_prime_survivors`. Prove pairwise disjoint future-strike owner fibers and then `card_biUnion_eq_sum` for the subcubic domain. No `sorry`, `decide`, `native_decide`, or new axioms.

**P3 — raw-vs-OR gap certificate:** Define physical OR bitmap of the future q-hit sets and prove `|RQ| − |future union| = primeCount`. Provide a bitpack/popcount correspondence theorem for 8 residues per 30-wheel as a computation refinement. No use of species amplitudes as substitute for physical cardinalities.

**P4 — high-scale bounded-cap safety:** Retain separate flags for `owner_horizon_complete`, `subcubic_complete`, `endpoint_certified`, `interior_composite_proofs_complete`, `first_known_vs_proven_first`. Do not silently call a survivor prime when cutoff <sqrt(hi), nor call a reported database record proven first just because it has a smaller starting prime.

**P5 — compare models prospectively:** Keep both W210/W2310 typical exact-width event rates and maximal-tail rate, then use bounded `D_Q` and LPF/GPF owner union to rank physically searchable corridors. Hold out independent sizes/dates/regions to measure true gains rather than fitting or selecting only archived successful records.

**P6 — SQL record semantics:** The public Prime Gap List documents `ismax=1` (maximal), `isfirst='F'` (exhaustively established first occurrence), and `gapcert` (endpoint/interior certificate status) separately. The older `allgaps.sql` is useful for prioritization but its blank `isfirst` entries must never be called mathematically proven first occurrences.

## 8. Test instructions (Python 3.10+ standard library)

Place `5UP_FirstIncidence_ExactOwner_Research_v1.py`, `test_5UP_FirstIncidence_ExactOwner_Research_v1.py`, and the original archived `v08_gate1_w210_all_gaps.csv` in the same directory.

```bash
python3 test_5UP_FirstIncidence_ExactOwner_Research_v1.py
python3 5UP_FirstIncidence_ExactOwner_Research_v1.py \
  --dataset v08_gate1_w210_all_gaps.csv \
  --lo 1000000 --hi 1004000 --gap 74 --cutoff 71 \
  --exact-width 10 --exact-last-start 139 \
  --output-dir 5up_first_incidence_research
```

All **seven** regression tests passed on the present finite reference run. The script writes `research_results.json` and `gap_window_owner_margins.csv`.

### Resource and validity notes

- This is a finite **research reference**, not a high-scale world-record search engine. It uses the 5UP P(n+1)/210 prime generator, native arithmetic, ray updates and optional independent verification.
- Generating every prime through `sqrt(10^20) = 10^10` is not feasible for this Python reference. The existing compiled Rust engine should use bounded phase rank, GPF quotient bands and certified targeted prime/composite tests without claiming a complete owner screen when one is absent.
- `--owner-cap < sqrt(hi)` intentionally produces `INCOMPLETE_OWNER_HORIZON`, not a certification, regardless of how favorable the partial bitmask appears.
- The archived v08 model error correction does not negate the useful mathematical phase counts. Its phase counts are exact; its expected waiting-time rate is heuristic.

## 9. Verified results / assumptions / transitions ledger

| State | Item |
|---|---|
| **Verified from current Lean source** | RQ−TQ lower-bound theorem; subcubic `Ω≤2`; short-cell distinct LPF; square-root cofactor rule |
| **Verified in the finite Python tests** | 94-width error summary; ten tail-model lower-floor counterexamples; 305 prime count; Q=71 positive margin; 4 overlap credits; 74-gap exclusion on stated physical interval; first width 10/12/34 occurrences |
| **Math derivation needing Lean installation** | Subcubic **equality** `primeCount = |RQ|−TQ` and OR/popcount formula as reusable theorem interfaces |
| **Empirical model, not a theorem** | First-incidence expected-event forecasts; log-error envelopes; Fibonacci/Lucas timing gears as search rankings |
| **Open high-scale dependency** | Rigorous low-cost bound on prime owner contributions beyond a fixed capped q at very large X |
| **Not claimed** | New prime gap record; global first occurrence for arbitrary g; world-scale runtime speedup; new Lean compilation |

## 10. External sources for record classification

- Prime Gap List: https://primegap-list-project.github.io/
- Field semantics (`isfirst`, `ismax`, `gapcert`): https://primegap-list-project.github.io/modern-format/
- Current table listing (checked 2026-11-21): https://primegap-list-project.github.io/lists/
