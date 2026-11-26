# 5UP First-Incidence Ranking v2.2 — Squariorial and Pseudoprime Offsets

**Research status:** executable finite experiment, no new Lean proof and no unconditional prime-gap exclusion theorem. Extends v2.1/v2.1a without altering those scripts.

## Actual kernel definitions used

Source homes in `ExactFlickerTheorem`:

- `FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.lean`: `squareorialLighthouse N = primorial(N)^2`; separately `horizonGradedSquariorial N = primorial(N) * ∏_{q prime, q²≤N} q²`, and `horizonGradedCubeorial N = horizonGradedSquariorial N * ∏_{q prime, q³≤N} q³`.
- `ExactSpecies/PseudoExactSpeciesDefinitions.lean`: `PseudoSpecies9` (`PS_UNIT`, `PS_PA`, `PS_PB`, `PS_SQ`, `PS_C`, `PS_P_SQ`, `PS_P_C`, `PS_SQ_C`, `PS_P_SQ_C`). Presence flags use `j` (including SQ/C shared sources) instead of just `j0`.
- `ExactSpecies/PseudoRSC_canonicalDefinitions.lean`: `pseudoRankModelA = k+B+2ℓ`; `pseudoRankModelB = k+ℓ+[B+ℓ>0]`.
- `ExactSpecies/FourRailPrimeSpecies.lean`: `P_Lower={2,3,5}`; above that, raw rails `R1,R5,R7,R11` by residue mod 12. Character `χ4=+1` on `R1,R5`, `-1` on `R7,R11`.

The numeric horizon `N` for each wheel is one integer below its *next* prime: for `W=210`, `N=10`. Thus its horizon squariorial is **7560**, full squareorial is **44100**, and horizon cubeorial is **60480**. These anchors are intentionally not conflated. In particular, `χ4(n+W)=-χ4(n)` on odd `n` when `W≡2 mod4`, whereas `χ4(n+7560)=χ4(n)`.

## Features computed *before* prime labels

For each odd starting candidate `p`, even target width `g`, and W-coprime endpoints:

1. Exact W-prefix-safe open interior; union of two external owner-phase strikes `q1,q2`; `D_after_q1q2`; unsigned and signed `χ4` struck counts.
2. **Physical Catalan** finite moment `∑_{n struck} χ4(n)/n²`, rescaled by `p²` for numerical comparison. This is not identical to the raw `χ4` sum.
3. Signed midpoint offsets to both the **horizon squariorial** and **full squareorial**, and the horizon cubeorial coordinate. Return periods `q^e/gcd(A,q^e)` for `e=1,2,3`.
4. Nearest signed offsets to odd whole-square events, odd prime-square events, odd prime-cube events, odd prime-fifth-power events; counts of those events strictly inside `(p,p+g)`.
5. Raw nested `q1²/q2²` and `q1³/q2³` divisibility hits on the existing struck positions. **These are not extra composite kills** and are not confused with a whole-square or prime-square event.
6. Starting and ending `χ4` and starting prime-candidate raw mod-12 rail. The rail classification of an arbitrary candidate does not assert that it is prime.

**Only after the scores are frozen**, the script consults the separately generated exact `P(n+1)` prime population to determine which candidates were real first-occurrence prime-gap starts. Selected genuine gaps receive an independent full `PseudoSpecies9`/Model A/Model B factor audit of odd interior positions. The pseudo-species labels are *not* used to rank candidates.

## Finite test

Command:

```sh
python3 test_5UP_Primorial_Squariorial_PseudoOffset_Ranker_v2_2.py
python3 5UP_Primorial_Squariorial_PseudoOffset_Ranker_v2_2.py \
  --scan-limit 500000 --gaps 34 72 112 \
  --stages 30 210 2310 30030 \
  --out-dir v2_2_results
```

- All **eight** regression-test families pass, including exact source-clock periods, stage-10 anchors, five-power shared pseudo-species, odd-square spacing, OMC union and `χ4` consistency, and tie-neutral score evaluation.
- The original native `P(n+1)` prime generator returns **41,538** primes through 500,000.
- Three physical first occurrences: gap 34 at `1327`, gap 72 at `31397`, gap 112 at `370261`. Only **10** of the 12 wheel/width combinations contain their first start after the selected wheel's stage and square-onset floor.
- **60** stage-by-score recall measurements: 12 combinations × five models.
- The ranker never uses prime labels to compute scores. The scores are **prespecified exploratory weights**, not fitted or optimized.

### Expected first-incidence retrieval within scored top fractions

These are sums of expected recalls over the **10 eligible stage-width cases**, not independent discoveries. Equal scores receive uniform tie fractions rather than being broken by small starting coordinates (which would unfairly favor the first occurrence).

| Score ablation | Expected hits among top 1% | among top 5% | among top 10% |
| --- | ---: | ---: | ---: |
| Unsigned two-wave OMC | 0.061 | 1.305 | 2.642 |
| OMC + physical Catalan | 0 | 1 | 2 |
| OMC + squariorial offsets | 0 | 3 | 3 |
| OMC + pseudoprime offsets | 0 | 3 | 4 |
| OMC + all three | 0 | 3 | 4 |

This is **not evidence of generalizable predictive improvement**: there are only three independent first-occurrence widths, repeated across four nested stages, and none of the augmented scores recovers a first occurrence in the top 1%. Relative scores can also be sensitive to the untrained fixed weights.

### Concrete pseudo-species decoding, actual first-incidence interiors

| Gap | Starting prime | Odd interior slots | PseudoSpecies9 counts |
| --- | ---: | ---: | --- |
| 34 | 1327 | 16 | `PS_PB`:13, `PS_C`:1, `PS_P_SQ`:2 |
| 72 | 31397 | 35 | `PS_PB`:26, `PS_P_C`:2, `PS_P_SQ`:7 |
| 112 | 370261 | 55 | `PS_PB`:44, `PS_P_SQ`:9, `PS_P_C`:2 |

These are exact post-hoc factorizations of finite interior positions; they do not imply the predictive model had access to their labels. The v2.2 `first_incidence_pseudo9_audit.json` gives individual factor lists, signed offsets and ranks.

## Main conclusions and next experiment

The added offsets are implemented, benchmarkable, and source-aligned. Some combinations improve top-5% recall in this tiny sample; others fail. The best next test is **scale-held-out scanning of many gap widths**, separately stratified by `g mod4`, the four prime-candidate rails, and pseudo-power onset windows. Keep the unsigned OMC deficit as the rigorous occupancy state, the Catalan moment as signed analytic data, and the graded/full squareorial and pseudo-species positions as additional timing coordinates.

For an HPC implementation, replace Python per-offset loops with cached W-prefix positions, bitwise OR masks, and sparse pseudo-power event indices. Do **not** treat an arbitrary square-depth divisibility hit as a pure square or as an independent new composite strike. Further rigorous first-occurrence claims still require a finite exhaustive earlier-range certificate or a proved uniform exclusion bound.
