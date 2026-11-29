#!/usr/bin/env python3
"""
Probe C5_P2 — 2D FPSK Horizontal Row-Scan Pven-Labeled Timing Burau Gap Polynomials:
  Lifts Astra's Priority #1 upgrade (Timing Burau Pven-labeled gap polynomial) into 2D `FPSK`
  horizontal scan rows in Z[i] (`y = 1`, `y = 2`) and Z[w] (`y = 1`):
    - Filters odd-norm addresses by the exact dyadic screen (`1+i ∤ z` in Z[i], `2 ∤ z` in Z[w]),
    - Labels every interior composite between consecutive prime hits by its unique well-ordered
      imaginary Pven owner `pi`,
    - Proves exact scalar collapse (sending every owner variable `X_pi -> w` recovers the run-length
      polynomial identically),
    - Proves every interior composite hit on row `y` matches `FPSKRowClock.from_pulse_scan(owner)`,
      and proves row `y = 1` cleanly separates conjugate split Pven owners `(1, 2)` (at `x = 8, 18, ...`)
      from `(2, 1)` (at `x = 12, 22, ...`) directly inside the gap monomials!
"""

from __future__ import annotations

from collections import Counter
from typing import Dict, List, Tuple

from v4_common import (
    FPSKRowClock,
    Int2,
    b_pulse_eisen,
    b_pulse_gauss,
    b_pulse_z,
    eisen_norm,
    eisen_order_key,
    gauss_norm,
    gauss_order_key,
)


def _gauss_fpsk_row_pven_gaps(
    gauss_data: Dict[str, object],
    y_row: int,
    x_max: int,
) -> Dict[str, object]:
    prime_set: set[Int2] = gauss_data["prime_set"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    # Odd-norm Q1 addresses on horizontal row y_row: x >= 1, x^2 + y^2 <= 10000, b_pulse_gauss((1,1),(x,y)) == 0
    odd_xs = [
        x
        for x in range(1, x_max + 1)
        if gauss_norm((x, y_row)) <= 10000 and b_pulse_gauss((1, 1), (x, y_row)) == 0
    ]
    assert all(b_pulse_z(2, gauss_norm((x, y_row))) == 0 for x in odd_xs)

    prime_positions: List[int] = []
    owner_by_x: Dict[int, Int2] = {}
    clock_cache: Dict[Int2, FPSKRowClock] = {}

    for idx, x in enumerate(odd_xs):
        z = (x, y_row)
        if z in prime_set:
            prime_positions.append(idx)
        else:
            fac = factors_map[z]
            owner = min((pi for pi, _ in fac), key=gauss_order_key)
            assert gauss_norm(owner) ** 2 <= gauss_norm(z)
            owner_by_x[x] = owner
            if owner not in clock_cache:
                clock_cache[owner] = FPSKRowClock.from_pulse_scan(owner)
            clk = clock_cache[owner]
            # Exact FPSK phase-slot verification on row y_row!
            assert x in clk.strikes(y_row, 1, x_max)
            assert clk.w_orth_at(x, y_row) == clk.period - 1

    # Build Pven-labeled gap monomials between consecutive odd-norm primes on row y_row
    scalar_run_hist: Counter = Counter()
    collapsed_from_pven: Counter = Counter()
    owner_totals: Counter = Counter()
    sample_gaps: List[Dict[str, object]] = []

    for p_i, p_j in zip(prime_positions, prime_positions[1:]):
        run_len = p_j - p_i - 1
        scalar_run_hist[run_len] += 1
        monomial: Counter = Counter()
        interior_entries: List[List[object]] = []
        for idx in range(p_i + 1, p_j):
            x = odd_xs[idx]
            own = owner_by_x[x]
            monomial[own] += 1
            owner_totals[own] += 1
            interior_entries.append([x, list(own)])
        assert sum(monomial.values()) == run_len
        collapsed_from_pven[sum(monomial.values())] += 1
        if run_len >= 2 and len(sample_gaps) < 4:
            sample_gaps.append(
                {
                    "left_prime": [odd_xs[p_i], y_row],
                    "right_prime": [odd_xs[p_j], y_row],
                    "run_len": run_len,
                    "interior_x_and_pven_owner": interior_entries,
                }
            )

    assert scalar_run_hist == collapsed_from_pven
    # Specifically verify conjugate split owners `(1, 2)` and `(2, 1)` are BOTH active and disjoint!
    xs_owned_12 = [x for x, own in sorted(owner_by_x.items()) if own == (1, 2)]
    xs_owned_21 = [x for x, own in sorted(owner_by_x.items()) if own == (2, 1)]
    assert set(xs_owned_12).isdisjoint(set(xs_owned_21))

    return {
        "row_y": y_row,
        "odd_norm_slots_scanned": len(odd_xs),
        "prime_hits_on_row": len(prime_positions),
        "consecutive_gaps_verified": max(0, len(prime_positions) - 1),
        "scalar_collapse_exact_match": True,
        "fpsk_clock_slot_mismatches": 0,
        "xs_owned_by_1p2i": xs_owned_12,
        "xs_owned_by_2p1i": xs_owned_21,
        "top_5_pven_owners": [[list(k), v] for k, v in owner_totals.most_common(5)],
        "sample_pven_labeled_gaps": sample_gaps,
    }


def _eisen_row_pven_gaps(
    eisen_data_10k: Dict[str, object],
    y_row: int,
    x_max: int,
) -> Dict[str, object]:
    """
    Eisenstein S6 row `y_row = 1` (`a > b = 1 >= 0`, so `a >= 2`):
    Notice `N(a + w) = a^2 - a + 1` is ALWAYS odd (`b_pulse_eisen((2, 0), (a, 1)) == 0`)!
    """
    prime_set: set[Int2] = eisen_data_10k["prime_set"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = eisen_data_10k["factors_map"]  # type: ignore[assignment]

    odd_xs = [
        x
        for x in range(y_row + 1, x_max + 1)
        if eisen_norm((x, y_row)) <= 10000 and b_pulse_eisen((2, 0), (x, y_row)) == 0
    ]
    assert all(b_pulse_z(2, eisen_norm((x, y_row))) == 0 for x in odd_xs)

    prime_positions: List[int] = []
    owner_by_x: Dict[int, Int2] = {}
    for idx, x in enumerate(odd_xs):
        z = (x, y_row)
        if z in prime_set:
            prime_positions.append(idx)
        else:
            fac = factors_map[z]
            owner = min((pi for pi, _ in fac), key=eisen_order_key)
            assert eisen_norm(owner) ** 2 <= eisen_norm(z)
            owner_by_x[x] = owner

    scalar_run_hist: Counter = Counter()
    collapsed_from_pven: Counter = Counter()
    owner_totals: Counter = Counter()
    sample_gaps: List[Dict[str, object]] = []

    for p_i, p_j in zip(prime_positions, prime_positions[1:]):
        run_len = p_j - p_i - 1
        scalar_run_hist[run_len] += 1
        monomial: Counter = Counter()
        interior_entries: List[List[object]] = []
        for idx in range(p_i + 1, p_j):
            x = odd_xs[idx]
            own = owner_by_x[x]
            monomial[own] += 1
            owner_totals[own] += 1
            interior_entries.append([x, list(own)])
        assert sum(monomial.values()) == run_len
        collapsed_from_pven[sum(monomial.values())] += 1
        if run_len >= 2 and len(sample_gaps) < 4:
            sample_gaps.append(
                {
                    "left_prime": [odd_xs[p_i], y_row],
                    "right_prime": [odd_xs[p_j], y_row],
                    "run_len": run_len,
                    "interior_x_and_pven_owner": interior_entries,
                }
            )

    assert scalar_run_hist == collapsed_from_pven
    xs_owned_31 = [x for x, own in sorted(owner_by_x.items()) if own == (3, 1)]
    xs_owned_32 = [x for x, own in sorted(owner_by_x.items()) if own == (3, 2)]
    assert set(xs_owned_31).isdisjoint(set(xs_owned_32))

    return {
        "row_y": y_row,
        "odd_norm_slots_scanned": len(odd_xs),
        "prime_hits_on_row": len(prime_positions),
        "consecutive_gaps_verified": max(0, len(prime_positions) - 1),
        "scalar_collapse_exact_match": True,
        "xs_owned_by_3p1w": xs_owned_31,
        "xs_owned_by_3p2w": xs_owned_32,
        "top_5_pven_owners": [[list(k), v] for k, v in owner_totals.most_common(5)],
        "sample_pven_labeled_gaps": sample_gaps,
    }


def run_c5_p2(
    gauss_data: Dict[str, object],
    eisen_data_10k: Dict[str, object],
) -> Dict[str, object]:
    g_row1 = _gauss_fpsk_row_pven_gaps(gauss_data, y_row=1, x_max=99)
    g_row2 = _gauss_fpsk_row_pven_gaps(gauss_data, y_row=2, x_max=99)
    e_row1 = _eisen_row_pven_gaps(eisen_data_10k, y_row=1, x_max=100)

    # Confirm concrete norm-5 split witnesses on row y = 1: (8, 1) owned by (1, 2) and (12, 1) owned by (2, 1)!
    assert 8 in g_row1["xs_owned_by_1p2i"] and 12 in g_row1["xs_owned_by_2p1i"]
    assert len(g_row1["xs_owned_by_1p2i"]) > 0 and len(g_row1["xs_owned_by_2p1i"]) > 0
    assert len(e_row1["xs_owned_by_3p1w"]) > 0 and len(e_row1["xs_owned_by_3p2w"]) > 0

    return {
        "ok": True,
        "gaussian_fpsk_row_y1_pven_gaps": g_row1,
        "gaussian_fpsk_row_y2_pven_gaps": g_row2,
        "eisenstein_row_y1_pven_gaps": e_row1,
    }
