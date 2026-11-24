#!/usr/bin/env python3
"""Finite first-incidence ranking and guarded forest gap certificates."""

import argparse
import json
from collections import defaultdict
from math import isqrt
from pathlib import Path
from runpy import run_path

import numpy as np


CARRIERS = {
    "odd": (2, 1),
    "R+ mod 6": (6, 1),
    "R- mod 6": (6, 5),
    "R1 mod 12": (12, 1),
    "R5 mod 12": (12, 5),
    "R7 mod 12": (12, 7),
    "R11 mod 12": (12, 11),
}
WHEEL = 210
REFINED_WHEEL = 30030


def sieve(limit):
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    for source in range(2, isqrt(limit) + 1):
        if prime[source]:
            prime[source * source :: source] = False
    return prime


def guarded_ray(step, onset, lo, hi):
    """Index multiples of step on the odd carrier at or beyond onset."""
    first = (max(lo, onset) + step - 1) // step * step
    if first % 2 == 0:
        first += step
    return slice((first - lo) // 2, (hi - lo) // 2 + 1, step)


def shadow_arrays(hi, absorb_through, sources):
    lo = 3
    slots = (hi - lo) // 2 + 1
    sources = [p for p in sources if p > 2]
    available = np.ones(slots, dtype=bool)
    base = available.copy()
    refined = available.copy()
    raw = np.zeros(slots, dtype=np.int16)
    path = np.zeros_like(raw)
    star = np.zeros_like(raw)

    for source in sources:
        ray = guarded_ray(source, source**2, lo, hi)
        if source <= absorb_through:
            available[ray] = False
        else:
            raw[ray] += 1
        if WHEEL % source == 0:
            base[ray] = False
        if REFINED_WHEEL % source == 0:
            refined[ray] = False

    tail = [source for source in sources if source > absorb_through]
    if tail:
        center = tail[0]
        for left, right in zip(tail, tail[1:]):
            path[guarded_ray(left * right, right**2, lo, hi)] += 1
        for source in tail[1:]:
            star[guarded_ray(center * source, source**2, lo, hi)] += 1

    # Each forest bounds the raw union on its own. At each address its credit
    # is bounded by the number of active sources minus one when there is a hit.
    best_credit = np.maximum(path, star)
    assert np.all(best_credit <= np.maximum(raw - 1, 0))
    shadows = {
        "open_210": base,
        "open_30030": refined,
        "raw_margin": np.where(available, 1 - raw, 0),
        "path_credit": np.where(available, path, 0),
        "star_credit": np.where(available, star, 0),
        "pointwise_credit": np.where(available, best_credit, 0),
        "exact_set": available & (raw == 0),
    }
    return shadows


def prefix(values):
    result = np.empty(len(values) + 1, dtype=np.int64)
    result[0] = 0
    np.cumsum(values, out=result[1:])
    return result


def window_margin(totals, left, right, method):
    raw = totals["raw_margin"][right] - totals["raw_margin"][left]
    if method == "raw":
        return raw
    if method == "per_window_forest":
        path = totals["path_credit"][right] - totals["path_credit"][left]
        star = totals["star_credit"][right] - totals["star_credit"][left]
        return raw + np.maximum(path, star)
    return raw + totals["pointwise_credit"][right] - totals["pointwise_credit"][left]


def worst_case(step, coordinates, totals, split, max_slots):
    """Find the first width with positive margin in every full-length window."""
    bounds = {}
    for method in ("raw", "per_window_forest", "pointwise_forest"):
        bounds[method] = None
        for length in range(1, min(max_slots, len(coordinates)) + 1):
            # A sampled failure suffices to discard a width. A certificate
            # still tests every window, including those that cross the split.
            sample = slice(None, -length, 256)
            sample_end = slice(length, None, 256)
            if np.any(window_margin(totals, sample, sample_end, method) <= 0):
                continue
            margins = window_margin(totals, slice(None, -length), slice(length, None), method)
            if margins.min() > 0:
                crosses = (coordinates[: len(margins)] < split) & (coordinates[length - 1 :] >= split)
                bounds[method] = {
                    "gap_cap": step * length,
                    "minimum_margin": int(margins.min()),
                    "windows": len(margins),
                    "crossing_windows": int(crosses.sum()),
                    "minimum_crossing_margin": int(margins[crosses].min()) if crosses.any() else None,
                }
                break
    return bounds


def favorable_midrank(scores, observed):
    return float((np.count_nonzero(scores > observed) + np.count_nonzero(scores == observed) / 2) / len(scores))


def first_incidence(step, coordinates, totals, oracle, holdout):
    widths = np.diff(oracle)
    sizes, first_indices = np.unique(widths, return_index=True)
    records = []
    base_open = np.diff(totals["open_210"]).astype(bool)
    refined_open = np.diff(totals["open_30030"]).astype(bool)
    exact = np.diff(totals["exact_set"]).astype(bool)
    for width_value, j in zip(sizes, first_indices):
        width = int(width_value)
        start = int(oracle[j])
        if start <= holdout:
            continue
        ticks = width // step
        starts = np.arange(len(coordinates) - ticks)
        ends = starts + ticks
        first = int((start - coordinates[0]) // step)
        interior_left = starts + 1
        base_endpoints = base_open[:-ticks] & base_open[ticks:]
        refined_endpoints = refined_open[:-ticks] & refined_open[ticks:]
        assert refined_endpoints[first]
        in_holdout = coordinates[: len(starts)] > holdout
        rank_mask = refined_endpoints & in_holdout
        later_primes = oracle[j + 1 : -1][widths[j + 1 :] == width]
        later_starts = (later_primes - coordinates[0]) // step
        ranks, same_width_ranks = {}, {}
        for key in ("open_210", "open_30030"):
            score = totals[key][ends] - totals[key][interior_left]
            ranks[key] = favorable_midrank(score[rank_mask], score[first])
            if len(later_starts):
                same_width_ranks[key] = favorable_midrank(score[later_starts], score[first])

        earlier = refined_endpoints & (starts < first)
        margins = window_margin(totals, interior_left, ends, "pointwise_forest")
        possible = earlier & (margins <= 0)
        assert not np.any(possible & exact[starts] & exact[ends] &
                          (totals["exact_set"][ends] == totals["exact_set"][interior_left]))
        assert exact[first] and exact[first + ticks] and margins[first] <= 0
        quotient, phase = divmod(start, REFINED_WHEEL)
        records.append({
            "width": width,
            "first_start": start,
            "first_end": start + width,
            "quotient_30030": quotient,
            "phase_30030": phase,
            "holdout_candidates": int(rank_mask.sum()),
            "earlier_start_slots": first,
            "earlier_w210_endpoints": int(np.count_nonzero(base_endpoints[:first])),
            "earlier_w30030_endpoints": int(earlier.sum()),
            "earlier_forest_exclusions": int(np.count_nonzero(earlier & (margins > 0))),
            "earlier_exact_checks": int(possible.sum()),
            "later_gaps_of_same_width": len(later_starts),
            "first_midranks_vs_later_gaps": same_width_ranks,
            **ranks,
        })
    return records


def forecast_above_cap(prefix_end, forecast_end, gap_cap):
    """Rank the next four even widths by phase before reading any outcomes."""
    widths = range(gap_cap + 2, gap_cap + 9, 2)
    phases = np.arange(1, REFINED_WHEEL, 2)
    positions = np.arange(1, REFINED_WHEEL + max(widths), 2)
    wheel_prefixes = {w: prefix(np.gcd(positions, w) == 1) for w in (WHEEL, REFINED_WHEEL)}
    indices = np.arange(len(phases))
    admissible_starts = np.gcd(phases, REFINED_WHEEL) == 1
    if prefix_end - max(widths) + 1 < 13**2:
        raise ValueError("The phase ranking requires every wheel owner to be past square onset.")

    predictions = {}
    for width in widths:
        left, right = prefix_end - width + 1, forecast_end - width
        counts = (right - phases) // REFINED_WHEEL - (left - 1 - phases) // REFINED_WHEEL
        admissible = admissible_starts & (np.gcd(phases + width, REFINED_WHEEL) == 1)
        interior_end = indices + width // 2
        scores = {w: totals[interior_end] - totals[indices + 1] for w, totals in wheel_prefixes.items()}
        histograms = {}
        for w, values in scores.items():
            histogram = np.zeros(int(values.max()) + 1, dtype=np.int64)
            np.add.at(histogram, values[admissible], counts[admissible])
            histograms[w] = histogram
        predictions[width] = (left, int(counts[admissible].sum()), scores, histograms)

    oracle_primes = np.flatnonzero(sieve(forecast_end))
    oracle_widths = np.diff(oracle_primes)
    results = []
    for width, (left, count, scores, histograms) in predictions.items():
        hits = np.flatnonzero(oracle_widths == width)
        row = {"width": width, "earliest_possible_start": left, "candidate_count": count, "first_start": None}
        if len(hits):
            start = int(oracle_primes[hits[0]])
            quotient, phase = divmod(start, REFINED_WHEEL)
            assert start >= left and phase % 2 == 1
            assert admissible_starts[(phase - 1) // 2] and np.gcd(phase + width, REFINED_WHEEL) == 1
            row.update(first_start=start, first_end=start + width, quotient_30030=quotient, phase_30030=phase)
            ranks = {}
            for w, histogram in histograms.items():
                score = scores[w][(phase - 1) // 2]
                ranks[w] = float((histogram[score + 1 :].sum() + histogram[score] / 2) / count)
            row["favorable_midranks"] = ranks
        results.append(row)
    return results


def run(limit, holdout, split, absorb_through, max_slots):
    source_path = Path(__file__).resolve().parents[1] / "5UP_FirstIncidence_ExactOwner_Research_v1.py"
    wave_primes_through = run_path(str(source_path))["wave_primes_through"]
    shadows = shadow_arrays(limit, absorb_through, wave_primes_through(isqrt(limit)))
    oracle = sieve(limit)
    results = {}
    grouped_scores = defaultdict(list)
    for carrier, (step, residue) in CARRIERS.items():
        lo = 3 + (residue - 3) % step
        coordinates = np.arange(lo, limit + 1, step)
        selection = slice((lo - 3) // 2, None, step // 2)
        totals = {name: prefix(values[selection]) for name, values in shadows.items()}
        oracle_primes = coordinates[oracle[coordinates]]
        assert np.array_equal(np.diff(totals["exact_set"]).astype(bool), oracle[coordinates])
        gaps = np.diff(oracle_primes)
        largest_index = int(gaps.argmax())
        actual_max = int(gaps[largest_index])
        certificates = worst_case(step, coordinates, totals, split, max_slots)
        assert all(cert["gap_cap"] >= actual_max for cert in certificates.values() if cert)
        first_records = first_incidence(step, coordinates, totals, oracle_primes, holdout)
        for row in first_records:
            for key in ("open_210", "open_30030"):
                grouped_scores[key].append(row[key])
        results[carrier] = {
            "observed_max": actual_max,
            "first_max_endpoints": oracle_primes[largest_index : largest_index + 2].tolist(),
            "certificates": certificates,
            "first_incidence": first_records,
        }
    return {
        "limit": limit,
        "holdout_start_exclusive": holdout,
        "split": split,
        "absorb_through": absorb_through,
        "max_window_slots": max_slots,
        "first_incidence_rows": len(grouped_scores["open_210"]),
        "mean_favorable_midranks": {key: float(np.mean(scores)) for key, scores in grouped_scores.items() if scores},
        "carriers": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2_000_000)
    parser.add_argument("--holdout", type=int, default=100_000)
    parser.add_argument("--split", type=int, default=1_021_020)
    parser.add_argument("--absorb-through", type=int, default=13)
    parser.add_argument("--max-slots", type=int, default=1024)
    parser.add_argument("--forecast-through", type=int)
    args = parser.parse_args()
    if not 30_030 <= args.holdout < args.limit or not 3 < args.split < args.limit:
        parser.error("Use a holdout from 30030 to limit - 1 and a split inside the tested interval.")
    if not 7 <= args.absorb_through <= isqrt(args.limit) or args.max_slots < 1:
        parser.error("Use an absorption cutoff from 7 through sqrt(limit) and a positive window budget.")
    if args.forecast_through is not None and args.forecast_through <= args.limit:
        parser.error("The forecast horizon must exceed the certified prefix.")
    result = run(args.limit, args.holdout, args.split, args.absorb_through, args.max_slots)
    if args.forecast_through is not None:
        cap = result["carriers"]["odd"]["certificates"]["pointwise_forest"]
        if cap is None:
            parser.error("The forecast requires a certified odd-carrier gap cap.")
        result["forecast_through"] = args.forecast_through
        result["forecasts"] = forecast_above_cap(args.limit, args.forecast_through, cap["gap_cap"])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
