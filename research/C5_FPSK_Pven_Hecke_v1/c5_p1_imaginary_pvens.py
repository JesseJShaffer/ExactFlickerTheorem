#!/usr/bin/env python3
"""
Probe C5_P1 — Pure-Pulse Imaginary Pven Well-Ordered Partitions & Filter-Before-Bucket Audit:
  - Independently reproduces Astra's `PvenKernelReview` across Z (<= 4,096), Z[i] (N <= 10,000),
    Z[w] (N <= 10,000), and D = 23 ValidIdealHNF using 100% pure-pulse `v4_common` primitives.
  - Verifies `PVEN-GUARD-E1` (Eisenstein 506 even-norm composites owned away from inert 2, first
    witness `(4, 2) = 2*(2 + w)` of norm 12 with owner `(2, 1)` of norm 3 and `N(2)^2 = 16 > 12`).
  - Verifies `PVEN-GUARD-CONJ` (exact iff: normalized conjugation flips the well-ordered owner on
    precisely the `183` Gaussian and `85` Eisenstein least-norm split ties) AND verifies that
    attaching full `FPSK` `(source, depth)` records yields `0` conjugation information loss.
"""

from __future__ import annotations

import math
from collections import Counter
from typing import Callable, Dict, List, Tuple

from v4_common import (
    Int2,
    b_pulse_eisen,
    b_pulse_gauss,
    b_pulse_z,
    d23_prime_ideals_of_p,
    eisen_conj,
    eisen_norm,
    eisen_order_key,
    eisen_primary_decompose,
    gauss_conj,
    gauss_norm,
    gauss_order_key,
    gauss_primary_decompose,
    ideal_mul_hnf,
    ideal_norm,
)


def _rational_pven_replay(rat_data: Dict[str, object], bound: int = 4096) -> Dict[str, object]:
    primes: set[int] = {p for p in rat_data["primes"] if p <= bound}  # type: ignore[union-attr]
    factors_map: Dict[int, List[Tuple[int, int]]] = rat_data["factors_map"]  # type: ignore[assignment]
    sources = sorted(p for p in primes if p > 2 and p * p <= bound)
    owners: Dict[int, int] = {}
    for n in range(3, bound + 1, 2):
        hits = [p for p in sources if p * p <= n and b_pulse_z(p, n) == 1]
        if hits:
            owners[n] = hits[0]
            assert hits[0] == factors_map[n][0][0]
            assert hits[0] * hits[0] <= n
        assert (not hits) == (n in primes)
    odd_primes = sorted(primes - {2})
    assert {n for n in range(1, bound + 1, 2)} == {1} | set(odd_primes) | set(owners)

    # Check all consecutive odd-prime gaps (Pven monomial conservation)
    for left, right in zip(odd_primes, odd_primes[1:]):
        by_owner = Counter(owners[n] for n in range(left + 2, right, 2))
        assert sum(by_owner.values()) == (right - left) // 2 - 1

    # Check open Legendre shells 2..62
    max_s = math.isqrt(bound) - 2
    for s in range(2, max_s + 1):
        odd_rows = [n for n in range(s * s + 1, (s + 1) ** 2) if b_pulse_z(2, n) == 0]
        assert len(odd_rows) == s
        assert all(owners[n] <= s and owners[n] < n // owners[n] for n in odd_rows if n in owners)
        assert sum(n in primes for n in odd_rows) + sum(n in owners for n in odd_rows) == s

    # Check all 208 Goldbach even targets 6..420 across all 6 mod-12 rails
    rail_counts: Counter = Counter()
    for target in range(6, 421, 2):
        buckets: Counter = Counter()
        for a in range(3, target // 2 + 1, 2):
            buckets[(owners.get(a), owners.get(target - a))] += 1
        assert buckets[(None, None)] == sum(
            (a in primes) and ((target - a) in primes) for a in range(3, target // 2 + 1, 2)
        )
        rail_counts[target % 12] += 1

    gap_113_127 = [[n, owners[n]] for n in range(115, 127, 2)]
    assert gap_113_127 == [[115, 5], [117, 3], [119, 7], [121, 11], [123, 3], [125, 5]]
    assert len(odd_primes) == 563 and len(owners) == 1484 and sum(rail_counts.values()) == 208

    return {
        "bound": bound,
        "odd_unit": 1,
        "odd_primes": len(odd_primes),
        "odd_owned_composites": len(owners),
        "consecutive_gaps_verified": len(odd_primes) - 1,
        "legendre_shells_verified": [2, max_s],
        "goldbach_targets_6_to_420_per_rail": {str(k): v for k, v in sorted(rail_counts.items())},
        "gap_113_to_127_owners": gap_113_127,
    }


def _imaginary_pven_disk_replay(
    name: str,
    bound: int,
    data: Dict[str, object],
    norm_fn: Callable[[Int2], int],
    pulse_fn: Callable[[Int2, Int2], int],
    order_fn: Callable[[Int2], Tuple[int, int, int]],
    dyadic: Int2,
    primary_fn: Callable[[Int2], Int2],
    conj_fn: Callable[[Int2], Int2],
) -> Dict[str, object]:
    primaries: List[Int2] = data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = data["primes"]  # type: ignore[assignment]
    prime_set: set[Int2] = data["prime_set"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = data["factors_map"]  # type: ignore[assignment]

    sources = sorted((pi for pi in primes if norm_fn(pi) ** 2 <= bound), key=order_fn)
    counts: Counter = Counter()
    odd_parity_classes: Counter = Counter()
    even_owned_away: List[Tuple[Int2, Int2]] = []
    ties: List[Tuple[Int2, List[Int2]]] = []
    conj_owner_flips = 0
    fpsk_conj_mismatches = 0

    for z in primaries:
        n_val = norm_fn(z)
        hits = [pi for pi in sources if norm_fn(pi) ** 2 <= n_val and pulse_fn(pi, z) == 1]
        fac = factors_map[z]
        is_even = b_pulse_z(2, n_val) == 1
        assert is_even == (pulse_fn(dyadic, z) == 1)

        if n_val == 1:
            role = "unit"
            assert z == (1, 0) and not hits and not fac
        elif hits:
            role = "composite"
            owner = hits[0]
            assert owner == min((pi for pi, _ in fac), key=order_fn)
            assert norm_fn(owner) ** 2 <= n_val
            same_norm = [pi for pi in hits if norm_fn(pi) == norm_fn(owner)]
            if len(same_norm) > 1:
                ties.append((z, same_norm))
            # Check conjugation covariance of full FPSK factor support vs single well-ordered owner
            z_ref = primary_fn(conj_fn(z))
            ref_fac = factors_map[z_ref]
            expected_ref = {primary_fn(conj_fn(pi)): e for pi, e in fac}
            if dict(ref_fac) != expected_ref:
                fpsk_conj_mismatches += 1
            ref_owner = min((pi for pi, _ in ref_fac), key=order_fn)
            flipped = ref_owner != primary_fn(conj_fn(owner))
            assert flipped == (len(same_norm) > 1)
            conj_owner_flips += int(flipped)
            if is_even and owner != dyadic:
                even_owned_away.append((z, owner))
        else:
            role = "seed"
            assert fac == [(z, 1)]
        assert (role == "seed") == (z in prime_set)

        if not is_even:
            odd_parity_classes[(z[0] % 2, z[1] % 2)] += 1
            if name == "gaussian":
                assert n_val % 4 == 1
        counts[("even_" if is_even else "odd_") + role] += 1

    assert fpsk_conj_mismatches == 0
    expected_lanes = {(1, 0), (0, 1)} if name == "gaussian" else {(1, 0), (0, 1), (1, 1)}
    assert set(odd_parity_classes) == expected_lanes
    z0, tie0 = ties[0]
    assert primary_fn(conj_fn(tie0[0])) == tie0[1] and primary_fn(conj_fn(z0)) == z0

    out: Dict[str, object] = {
        "norm_bound": bound,
        "rows": len(primaries),
        "by_norm_parity_and_role": dict(sorted(counts.items())),
        "odd_coordinate_classes": {str(k): v for k, v in sorted(odd_parity_classes.items())},
        "least_norm_ties": len(ties),
        "first_tie": {"address": list(z0), "competing": [list(t) for t in tie0], "owner": list(tie0[0])},
        "owner_changes_under_normalized_conjugation": conj_owner_flips,
        "fpsk_full_support_conjugation_mismatches": fpsk_conj_mismatches,
        "even_norm_composites_owned_away_from_dyadic": len(even_owned_away),
    }
    if name == "gaussian":
        assert len(primaries) == 7854 and len(even_owned_away) == 0 and len(ties) == 183
        assert counts["odd_unit"] == 1 and counts["odd_seed"] == 1231 and counts["odd_composite"] == 2696
        assert factors_map[(15, 0)][0][0] == (1, 2)
        out["rational_axis_15_owner"] = [1, 2]
    else:
        assert len(primaries) == 6049 and len(even_owned_away) == 506 and len(ties) == 85
        assert counts["odd_unit"] == 1 and counts["odd_seed"] == 1235 and counts["odd_composite"] == 3303
        bad0, own0 = even_owned_away[0]
        assert bad0 == (4, 2) and own0 == (2, 1) and norm_fn(bad0) == 12 and norm_fn(dyadic) ** 2 == 16
        out["pven_guard_e1_first_failure"] = {
            "address": list(bad0),
            "address_norm": norm_fn(bad0),
            "norm_ordered_owner": list(own0),
            "owner_norm": norm_fn(own0),
            "dyadic_square_norm": norm_fn(dyadic) ** 2,
        }
    return out


def run_c5_p1(
    rat_data: Dict[str, object],
    gauss_data: Dict[str, object],
    eisen_data_10k: Dict[str, object],
) -> Dict[str, object]:
    rat_res = _rational_pven_replay(rat_data, bound=4096)
    g_res = _imaginary_pven_disk_replay(
        "gaussian",
        10000,
        gauss_data,
        gauss_norm,
        b_pulse_gauss,
        gauss_order_key,
        (1, 1),
        lambda z: gauss_primary_decompose(z)[1],
        gauss_conj,
    )
    e_res = _imaginary_pven_disk_replay(
        "eisenstein",
        10000,
        eisen_data_10k,
        eisen_norm,
        b_pulse_eisen,
        eisen_order_key,
        (2, 0),
        lambda z: eisen_primary_decompose(z)[2],
        eisen_conj,
    )
    p2a, p2b = d23_prime_ideals_of_p(2)
    mixed2 = ideal_mul_hnf(23, p2a, p2b)
    assert p2a == (2, 0, 1) and p2b == (2, 1, 1) and mixed2 == (2, 0, 2) and ideal_norm(mixed2) == 4

    return {
        "ok": True,
        "rational_odd_pven": rat_res,
        "gaussian_imaginary_pven": g_res,
        "eisenstein_imaginary_pven": e_res,
        "d23_dyadic_split_screen": {
            "primes_above_2": [list(p2a), list(p2b)],
            "mixed_product": list(mixed2),
            "mixed_norm": ideal_norm(mixed2),
        },
    }
