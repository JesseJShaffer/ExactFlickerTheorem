#!/usr/bin/env python3
"""One-target exact finite diagnostic; this output is not Lean proof evidence."""

from datetime import datetime, timezone
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from time import perf_counter

import numpy as np

RECORDED_SOURCE_HASHES = {
    "baseline_v7/MUR_Native_Grouped_Square_Horizon_v7/Goldbach/Research/PairedContinuation/CanonicalSquareHorizonCapacity.lean":
        "4fe9e1c10e8bab896c6e9e4d51a9334a3f8736a0f513c1cc7ebf2610344824ce",
    "continuation_v8/Goldbach/Research/PairedContinuation/ConcreteGroupedTailLedger.lean":
        "12aba6b3d2d71e4ebbb44963c1f3a815eef5aac087f13dcac70a90d8d332e036",
    "baseline_v8/native_kernel/Goldbach/Research/PrimorialContinuation.lean":
        "9d0023483e1f72ce9b9c1099b40e88539f0abd9fa48e2d512e502ad1152a6aae",
    "current_v8_sources/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean":
        "b58987c361a15123d87f369208ede53f7a530d07165836eb1a04f16656ae3b8b",
}


def sieve_smallest_factors(limit):
    """Return exact least factors and primality using one integer sieve."""
    factors = np.zeros(limit + 1, dtype=np.int32)
    factors[1] = 1
    for prime in range(2, isqrt(limit) + 1):
        if factors[prime] == 0:
            factors[prime] = prime
            multiples = factors[prime * prime::prime]
            multiples[multiples == 0] = prime
    addresses = np.arange(limit + 1, dtype=np.int32)
    unset = (factors == 0) & (addresses >= 2)
    factors[unset] = addresses[unset]
    prime_mask = (factors == addresses) & (addresses >= 2)
    return factors, prime_mask


def factorization(number, factors):
    result = []
    while number >= 2:
        prime = int(factors[number])
        exponent = 0
        while number % prime == 0:
            number //= prime
            exponent += 1
        result.append({"prime": prime, "exponent": exponent})
    return result


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def evaluate(midpoint=2097153):
    start = perf_counter()
    M, E = midpoint, 2 * midpoint
    upper = E - 3
    least, prime = sieve_smallest_factors(upper)
    primes = np.flatnonzero(prime)
    lower_root = isqrt(M - 1)
    upper_root = isqrt(upper)
    q = int(primes[primes <= lower_root][-1])
    next_prime = int(primes[primes > q][0])
    cofactors = [int(k) for k in primes[(q <= primes) & (primes <= (M - 1) // q)]]
    resonant = E % q == 0
    inherited_capacity = 0 if resonant else len(cofactors)
    units = (1, 5, 7, 11)

    # The entire original upper physical interval, including all nonprime addresses.
    g = np.arange(M + 1, upper + 1, dtype=np.int32)
    lower = E - g
    upper_prime = prime[g]
    lower_prime = prime[lower]
    upper_owner = least[g]
    lower_owner = least[lower]
    earlier_owner = (lower_owner < q) & (E % lower_owner != 0)
    earlier_losses = upper_prime & ~lower_prime & earlier_owner
    donors = upper_prime & ~earlier_losses
    actual_failures = donors & ~lower_prime
    actual_successes = donors & lower_prime
    S, loss, D, F, W = map(int, [upper_prime.sum(), earlier_losses.sum(), donors.sum(),
                               actual_failures.sum(), actual_successes.sum()])
    assert S == loss + D and D == F + W
    assert F <= inherited_capacity
    assert np.all(lower_owner[actual_failures] == q)

    # Exact requested final-source catalog: native prime cofactors plus phase and screen.
    final_rows = []
    for k in cofactors:
        address = E - q * k
        assert M < address <= upper
        final_rows.append({
            "cofactor": k,
            "lower_composite": q * k,
            "reflected_upper": address,
            "upper_mod12": address % 12,
            "upper_is_prime": bool(prime[address]),
            "upper_lpf": int(least[address]),
            "upper_factorization": factorization(address, least),
            "cofactor_factorization": factorization(k, least),
        })
    screens = []
    previous = inherited_capacity
    for cutoff in [0, 3, 5, 7, 11, 13, 17, 31, 97, q, upper_root]:
        screen = [int(t) for t in primes[primes <= cutoff]]
        assert all(t <= M for t in screen)
        selected = [] if resonant else [row for row in final_rows
            if row["upper_mod12"] in units
            and all(row["reflected_upper"] % t != 0 for t in screen)]
        capacity = len(selected)
        failures = sum(row["upper_is_prime"] for row in selected)
        slack = sum(not row["upper_is_prime"] for row in selected)
        assert failures == F
        assert capacity == F + slack
        assert F <= capacity <= previous <= inherited_capacity
        previous = capacity
        screens.append({
            "cutoff": cutoff,
            "screen_prime_count": len(screen),
            "screened_capacity": capacity,
            "actual_final_failures": F,
            "exact_composite_reflection_slack": slack,
            "improvement_from_inherited": inherited_capacity - capacity,
            "surviving_cofactors": [row["cofactor"] for row in selected],
        })

    # Native high-owner cap evaluated independently on the lower owned addresses.
    cofactor = lower // lower_owner
    high_owned = (~lower_prime) & earlier_owner & (lower_owner >= 5)
    high_joint = high_owned & np.isin(cofactor % 12, units) & np.isin(g % 12, units)
    low_aligned = upper_prime & (~lower_prime) & earlier_owner & (lower_owner < 5)
    tail_rows = []
    for cutoff in [q, next_prime, 1601, 1801, 2003, upper_root]:
        assert q <= cutoff <= M
        upper_rough_composite = (~upper_prime) & (upper_owner > cutoff)
        tail = upper_rough_composite & (~lower_prime) & (5 <= lower_owner) & (lower_owner < q)
        final_slack = upper_rough_composite & (~lower_prime) & (lower_owner == q)
        joint = upper_rough_composite & (~lower_prime) & (5 <= lower_owner) & (lower_owner <= q)
        assert not np.any(tail & final_slack)
        assert np.array_equal(joint, tail | final_slack)
        direct_cap = int((high_joint & (upper_prime | (upper_owner > cutoff))).sum()
                         + low_aligned.sum())
        T, J, Z = int(tail.sum()), int(joint.sum()), int(final_slack.sum())
        screen_capacity = F + Z
        assert direct_cap == loss + T
        assert S - direct_cap - screen_capacity == W - J
        if cutoff >= upper_root:
            assert T == J == Z == 0
        tail_rows.append({
            "common_upper_screen_cutoff": cutoff,
            "largest_prime_in_screen": int(primes[primes <= cutoff][-1]),
            "ambient_rough_upper_composites": int(upper_rough_composite.sum()),
            "selected_tail_lower_lpf_strictly_below_q": T,
            "final_slack_lower_lpf_equal_q": Z,
            "joint_error_lower_lpf_at_most_q": J,
            "native_earlier_cap_direct": direct_cap,
            "native_earlier_cap_from_loss_plus_tail": loss + T,
            "phase_screened_final_capacity": screen_capacity,
            "terminal_supply_margin": S - direct_cap - screen_capacity,
            "equivalent_success_minus_joint_error": W - J,
            "first_selected_addresses": [int(x) for x in g[np.flatnonzero(tail)[:5]]],
        })

    # Exact reciprocal semiprime rows with the selected lower reflection retained.
    selected_catalog_rows = []
    ambient_total = selected_total = joint_total = 0
    for ell in [int(x) for x in primes[(q < primes) & (primes <= upper_root)]]:
        lo = max(ell, M // ell + 1)
        hi = upper // ell
        ks = primes[(lo <= primes) & (primes <= hi)]
        addresses = ell * ks
        lower_addresses = E - addresses
        low_owners = least[lower_addresses]
        selected = (~prime[lower_addresses]) & (5 <= low_owners) & (low_owners < q)
        joint_selected = (~prime[lower_addresses]) & (5 <= low_owners) & (low_owners <= q)
        assert np.all(least[addresses] == ell)
        ambient_total += len(ks)
        selected_total += int(selected.sum())
        joint_total += int(joint_selected.sum())
        selected_catalog_rows.append({
            "upper_lpf": ell,
            "prime_cofactor_lower_inclusive": lo,
            "prime_cofactor_upper_inclusive": hi,
            "ambient_prime_cofactors": int(len(ks)),
            "selected_lower_lpf_strictly_below_q": int(selected.sum()),
            "joint_lower_lpf_at_most_q": int(joint_selected.sum()),
        })
    assert selected_total == tail_rows[0]["selected_tail_lower_lpf_strictly_below_q"]
    assert joint_total == tail_rows[0]["joint_error_lower_lpf_at_most_q"]
    assert ambient_total == tail_rows[0]["ambient_rough_upper_composites"]

    return {
        "diagnostic": "One-target native final-source phase capacity and selected-tail joint budget",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "evidence_level": "Exact finite integer computation; not Lean numeral certification or a uniform theorem",
        "method": "One least-prime-factor sieve, physical-window enumeration, and independent reciprocal-row enumeration",
        "target": {
            "M": M, "E": E, "upper_inclusive": upper,
            "M_is_composite": not bool(prime[M]),
            "upper_endpoint_is_composite": not bool(prime[upper]),
            "lower_square_root": lower_root, "upper_square_root": upper_root,
            "canonical_lower_prime": q, "consecutive_next_prime": next_prime,
            "q_square": q * q, "q_times_next_prime": q * next_prime,
            "native_singleton_catalog_regime": q * q <= M - 1 < q * next_prime,
            "prime_cofactor_interval": [q, (M - 1) // q],
            "last_source_divides_target": resonant,
        },
        "actual_native_counts": {
            "upper_prime_supply": S, "earlier_actual_losses": loss,
            "promotion_donors": D, "actual_final_failures": F,
            "actual_successful_prime_pairs": W,
            "inherited_guarded_last_source_capacity": inherited_capacity,
            "inherited_last_source_slack": inherited_capacity - F,
        },
        "final_prime_cofactor_catalog": final_rows,
        "final_screen_rows": screens,
        "common_screen_joint_tail_rows": tail_rows,
        "reciprocal_upper_catalog": {
            "ambient_total": ambient_total,
            "selected_total": selected_total,
            "joint_total": joint_total,
            "ambient_excess_over_joint": ambient_total - joint_total,
            "rows": selected_catalog_rows,
        },
        "interpretation": [
            "The existing strongest singleton catalog capacity is one at this target; it is not replaced by a larger estimate.",
            "The final screen through seven removes the sole composite reflected catalog address and makes the final capacity exact at zero.",
            "The canonical complete bank already has a positive exact finite terminal margin here; final-source screening improves it by one.",
            "The common-screen joint error combines disjoint lower-owner ranges below q and equal to q.",
            "Actual successful prime-pair counts and selected-tail counts in this diagnostic cannot replace a symbolic all-target bound.",
        ],
        "seconds": round(perf_counter() - start, 6),
        "numpy_version": np.__version__,
    }


def main():
    here = Path(__file__).resolve()
    workspace = here.parents[2]
    result = evaluate()
    result["source_hashes"] = RECORDED_SOURCE_HASHES
    verified_locally = []
    for relative, expected in RECORDED_SOURCE_HASHES.items():
        path = workspace / relative
        if path.is_file():
            assert digest(path) == expected
            verified_locally.append(relative)
    result["recorded_source_hashes_rechecked_locally"] = verified_locally
    result["standalone_execution"] = "Only Python and NumPy are required; source snapshots are optional provenance checks."
    result["script_sha256"] = digest(here)
    destination = here.with_suffix(".json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    assert result["seconds"] < 60
    assert here.stat().st_size + destination.stat().st_size < 2_000_000
    print(json.dumps({
        "seconds": result["seconds"],
        "target": result["target"],
        "actual_native_counts": result["actual_native_counts"],
        "final_screen_rows": result["final_screen_rows"],
        "common_screen_joint_tail_rows": result["common_screen_joint_tail_rows"],
        "reciprocal_catalog_totals": {k: v for k, v in result["reciprocal_upper_catalog"].items() if k != "rows"},
    }, indent=2))


if __name__ == "__main__":
    main()
