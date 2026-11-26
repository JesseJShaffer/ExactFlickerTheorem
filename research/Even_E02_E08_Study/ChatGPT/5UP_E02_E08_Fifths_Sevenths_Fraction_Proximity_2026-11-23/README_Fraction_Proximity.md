# 5UP — Exact PA–PA Fraction Proximity: Fifths and Sevenths

**Date:** 2026-11-23. **Scope:** full E02 and E08 mod-12 families, 1,500,000 even targets in 1,000,000 < E ≤ 10,000,000. This is not a power-only or special-species subset.

## Exact definitions

For E=2M, a strict unordered Goldbach pair has prime endpoints (p,E−p) with 3 ≤ p < M. For q=5 or 7, and j=1,…,q−1, the lower-prime fractional landmark is p≈jM/q and its **radius** landmark is r≈(q−j)M/q. The nearest-pair displacement is d=|q p−jM|/q (exact integer numerator). Near-within-W counts use the exact inequality |q p−jM|≤qW.

Four independent notions of preference must be distinguished: (1) mean physical distance to the nearest pair; (2) fraction of targets having a pair within ±25 or ±50 integer positions; (3) number of PA–PA hits within the window; (4) candidate-prime rank to first hit. (1)-(3) concern physical proximity; (4) concerns search work excluding prime-bitmap construction.

## Findings

1. **Physical proximity favors smaller j.** For fifths, pooled mean distance is about 62.66 at p=M/5 versus 67.94 at p=4M/5. For sevenths it is about 61.13 at p=M/7 versus 67.94 at p=6M/7. E02 and E08 differ much less than this fraction gradient.
2. **Prime-candidate rank reverses that ordering.** The highest j has the best mean rank in every mod-30 and mod-42 lane measured. The lower-p endpoint is more spatially crowded with primes, but the upper complement changes its conditional success rate as j increases.
3. **q-divisibility is the largest modular effect.** q=5: E mod30=20 has about 39.45% of targets with a PA–PA pair within ±25 of M/5, versus ~30–32% in other lanes. q=7: E mod42=14 has about 37.43%, versus ~30–34% elsewhere. These are actual PA–PA hits, not coprime-chord estimates.
4. **The source of much of that improvement is local capacity.** In the 5|E lane, the mean number of mod-30 eligible slots within ±25 of M/5 is 6.8 versus around 5.1 (or 4.8) outside the resonant lane. For 7|E the corresponding mod-42 counts are about 7.29 versus 6.07 (or 5.71). This matches the q−1 versus q−2 allowed residues under phase coalescence. The real PA–PA counts follow that supply change closely; this is not yet evidence of an independent angular enrichment.
5. **Multiple-fraction nearest-hit success is not a fair cross-q preference score without adjustment:** q=7 offers six fraction landmarks whereas q=5 offers four, so it has more opportunities to fall near at least one marked location.

## Source verification

Both prior q=5 and q=7 files contained 1,666,665 rows, joined exactly by E,M,family; the high-scale filter retains 1,500,000. Every recorded winning p and reflected E−p was independently checked against an exact prime sieve. The nearest-pair numerator, midpoint radius, and both modular-lane keys were checked for each input row. A **second independent local-window enumeration** checked all 1.5 million targets, every fraction, and every mod-30/42 lane, counting all prime–prime hits in the ±25 and ±50 windows and their eligible mod-6q positions. **Zero disagreement** between first-hit existence within ±25 and direct exact-window occupancy.

## Residual geometry

For high-prime pairs in E02/E08, p≡1 mod6. Therefore Δ(q,j)=q p−jM satisfies Δ≡q−jM (mod 6q). Stepping E→E+12 changes M→M+6 and shifts this residual by −6j (mod 6q), yielding a seven-step cycle for q=7 or a five-step cycle for q=5. With the Cayley coordinate θ=arctan(r/M), the fractional ray θ_j=arctan(1−j/q) and a true pair deviates by Δ/(qM). This is an exact coordinate identity, **not** a theorem guaranteeing a hit at that position.

## Files

- `fraction_proximity_by_lane_1M_to_10M.csv`: each E02/E08 × mod30/42 lane × fraction; nearest-pair distances and source ranks.
- `fraction_window25_50_exact_hit_masses.csv`: all actual PA–PA hits and modularly eligible positions in ±25 and ±50 windows.
- `preferred_fractions_by_lane_1M_to_10M.csv`: best fractional landmark by median physical distance, mean source rank, and near-25 frequency (kept separately).
- `per_target_closest_fraction_frequency_by_lane.csv`: which fraction is nearest to some actual prime pair for each target, and percent with any marked fraction within 25.
- `fraction_proximity_pooled_by_family.csv`: fraction-level aggregates across residue lanes.
- `resonant_vs_nonresonant_fraction_comparison.csv`: q|E control versus q∤E by each fraction.
- `analyze.cpp` and `window25_50_audit.cpp`: reproducible exact-C++ aggregation and independent direct-window verification (requires zlib for original q=7 gzip input).

Original full per-target source data are stored outside this small summary package to avoid copying hundreds of megabytes. No Lean kernel was changed.
