#!/usr/bin/env python3
"""Two exact finite rows; numerical evidence is separate from Lean verification."""

from bisect import bisect_left
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from time import perf_counter


def primes_below(n):
    return [x for x in range(2, n) if all(x % d for d in range(2, isqrt(x) + 1))]


def row(midpoint, outer_owner, reflected_source, block):
    M, p, r = midpoint, outer_owner, reflected_source
    E = 2 * M
    lower_sources = primes_below(p)
    earlier_sources = primes_below(r)
    active = [t for t in block if t != p and not (t in lower_sources and E % t == 0)]
    remaining = [t for t in earlier_sources if t not in active]
    unit_rails = (1, 5, 7, 11)
    rails = [v for v in unit_rails if any((u + (p % 12) * v) % 12 == E % 12 for u in unit_rails)]
    a = max(p, (3 + p - 1) // p)
    upper = min((M - 1) // p, (E - r * r) // p)
    n = max(0, upper + 1 - a)
    P = lcm(12, r, prod(lower_sources), prod(active))
    assert gcd(p, E) == 1 and gcd(p, r) == 1
    assert set(block) <= set(earlier_sources) and r * r <= E

    def phase(k, veto_block):
        product = p * k
        return (k % 12 in rails
                and all(product % t != 0 for t in lower_sources)
                and product % r == E % r
                and all(product % t != E % t for t in veto_block))

    # Physical enumeration uses the original block and reciprocal/square bounds.
    first = a + ((E * pow(p, -1, r) - a) % r)
    physical_raw = []
    physical_grouped = []
    for k in range(first, a + n, r):
        product = p * k
        reflected = E - product
        if (k % 12 in rails and all(product % t for t in lower_sources)
                and p <= k and 3 <= product <= M - 1
                and r * r <= reflected and reflected % r == 0):
            physical_raw.append(k)
            if all(reflected % t for t in block):
                physical_grouped.append(k)
    original_remaining = [t for t in earlier_sources if t not in block]
    original_residual = {t: sum((E - p * k) % t == 0 for k in physical_grouped)
                         for t in original_remaining}
    actual_residual_sum = sum(original_residual.values())
    actual_floor = max(0, len(physical_grouped) - actual_residual_sum)
    exact_novelty = sum(all((E - p * k) % t for t in earlier_sources) for k in physical_raw)

    # Full-period residues start at the same physical address a, never at phase zero.
    first_offset = (E * pow(p, -1, r) - a) % r
    base_offsets = [i for i in range(first_offset, P, r) if phase(a + i, active)]
    A = len(base_offsets)
    cycles, remainder = divmod(n, P)
    tail = bisect_left(base_offsets, remainder)
    exact_G = cycles * A + tail
    lower_tail = max(0, A - (P - remainder))
    lower_G = cycles * A + lower_tail
    residual_rows = []
    for t in remaining:
        Pt = lcm(P, t)
        hit_offsets = [j * P + i for j in range(Pt // P) for i in base_offsets
                       if (p * (a + j * P + i)) % t == E % t]
        hit_cycles, hit_remainder = divmod(n, Pt)
        hit_period_mass = len(hit_offsets)
        hit_tail = bisect_left(hit_offsets, hit_remainder)
        hit_actual = hit_cycles * hit_period_mass + hit_tail
        hit_upper_tail = min(hit_remainder, hit_period_mass)
        hit_upper = hit_cycles * hit_period_mass + hit_upper_tail
        direct_hit_actual = sum((E - p * k) % t == 0 for k in physical_grouped)
        assert hit_actual == direct_hit_actual
        assert hit_actual <= hit_upper
        short_period = lcm(12, r, t)
        short_offsets = [i for i in range(first_offset, short_period, r)
                         if (a + i) % 12 in rails and (p * (a + i)) % t == E % t]
        short_mass = len(short_offsets)
        short_cycles, short_remainder = divmod(n, short_period)
        short_tail = bisect_left(short_offsets, short_remainder)
        short_exact = short_cycles * short_mass + short_tail
        short_upper = short_cycles * short_mass + min(short_remainder, short_mass)
        direct_short_exact = sum(k % 12 in rails and (E - p * k) % t == 0
                                 for k in range(first, a + n, r))
        assert short_exact == direct_short_exact
        assert hit_actual <= short_exact <= short_upper
        refined_upper = min(hit_upper, short_upper)
        residual_rows.append({
            "source": t, "period": Pt, "period_mass": hit_period_mass,
            "full_cycles": hit_cycles, "original_remainder_length": hit_remainder,
            "exact_original_tail_count": hit_tail, "exact_window_count": hit_actual,
            "certificate_tail_upper": hit_upper_tail, "certificate_window_upper": hit_upper,
            "upper_error": hit_upper - hit_actual,
            "relaxed_short_period": {
                "period": short_period, "period_mass": short_mass, "full_cycles": short_cycles,
                "original_remainder_length": short_remainder,
                "exact_original_tail_count": short_tail, "exact_supermask_window_count": short_exact,
                "certificate_window_upper": short_upper,
            },
            "refined_window_upper": refined_upper,
            "refined_upper_error": refined_upper - hit_actual,
        })
    residual_sum = sum(x["exact_window_count"] for x in residual_rows)
    residual_upper = sum(x["certificate_window_upper"] for x in residual_rows)
    refined_residual_upper = sum(x["refined_window_upper"] for x in residual_rows)
    certificate = max(0, lower_G - residual_upper)
    refined_certificate = max(0, lower_G - refined_residual_upper)
    assert exact_G == len(physical_grouped)
    assert all(phase(k, active) == phase(k, block) for k in range(first, a + n, r))
    assert residual_sum == actual_residual_sum
    assert 0 <= certificate <= refined_certificate <= actual_floor <= exact_novelty
    return {
        "M": M, "E": E, "p": p, "r": r, "block": block,
        "lower_owner_sources": lower_sources, "active_block": active,
        "native_collision_residues_mod_12": rails,
        "physical_window": {"lower": a, "upper_inclusive": upper, "length": n},
        "raw_proper_credit_count": len(physical_raw),
        "raw_grouped_survivor_count_G": exact_G,
        "actual_remaining_veto_sum": residual_sum,
        "actual_grouped_floor": actual_floor,
        "exact_reflected_LPF_novelty": exact_novelty,
        "reduced_mixed_period_certificate": certificate,
        "refined_mixed_period_certificate": refined_certificate,
        "grouped_base_period": {
            "period": P, "period_mass": A, "full_cycles": cycles,
            "original_remainder_length": remainder, "exact_original_tail_count": tail,
            "certificate_tail_lower": lower_tail, "certificate_window_lower": lower_G,
            "lower_error": exact_G - lower_G,
        },
        "remaining_veto_periods": residual_rows,
        "original_block_remaining_veto_counts": original_residual,
        "certificate_remaining_veto_upper_sum": residual_upper,
        "refined_remaining_veto_upper_sum": refined_residual_upper,
        "certificate_signed_margin_before_Nat_truncation": lower_G - residual_upper,
        "refined_signed_margin_before_Nat_truncation": lower_G - refined_residual_upper,
        "diagnostic_status": "finite exact integer enumeration; not Lean evidence",
    }


def main():
    start = perf_counter()
    destination = Path(__file__).resolve().with_suffix(".json")
    package = Path(__file__).resolve().parents[1]
    sources = ["GroupedPhaseGainBounds", "ReducedGroupedPeriodAndSchedule",
               "NativeReducedAdmissionSchedule", "ShortPeriodVetoRefinement"]
    hashes = {name: sha256((package / "Goldbach/Research/PairedContinuation" / (name + ".lean")).read_bytes()).hexdigest()
              for name in sources}
    rows = [row(2097153, p, 31, [2, 3, 5, 7]) for p in (5, 13)]
    result = {
        "diagnostic": "Two physical native rows at one fixed target and one reflected admission",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "method": "Exact integer arithmetic and finite enumeration at original cofactor phase; no floating-point density model",
        "lean_sources_sha256": hashes,
        "rows": rows,
        "interpretation": [
            "A positive row certificate bounds only that row's actual native cap decrease.",
            "A zero certificate does not imply a zero actual grouped floor or a missing prime pair.",
            "No assertion about all owners, all targets, or uniform Goldbach closure follows from these two rows.",
        ],
        "seconds": round(perf_counter() - start, 6),
    }
    destination.write_text(json.dumps(result, indent=2) + "\n")
    assert destination.stat().st_size + Path(__file__).stat().st_size < 2_000_000
    assert result["seconds"] < 60
    print(json.dumps({"seconds": result["seconds"], "rows": [
        {key: entry[key] for key in ("p", "r", "active_block", "raw_grouped_survivor_count_G",
         "actual_remaining_veto_sum", "actual_grouped_floor", "reduced_mixed_period_certificate",
         "refined_mixed_period_certificate", "refined_remaining_veto_upper_sum",
         "certificate_signed_margin_before_Nat_truncation", "grouped_base_period")}
        for entry in rows]}, indent=2))


if __name__ == "__main__":
    main()
