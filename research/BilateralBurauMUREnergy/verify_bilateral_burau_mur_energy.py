#!/usr/bin/env python3
"""
Bilateral 2-Arm Burau Tower, Cauchy-Schwarz Escape-Loop Floor & GaussInt Braids (Stdlib Only)
=============================================================================================

Step-1 experiment isolated in `research/BilateralBurauMUREnergy/` testing:
  Test 1: Exact cyclic primorial bilateral `runPrimorialTower` (`W = 6 -> 30 -> 210 -> 2310`)
          with exact `E_quad(qW) = q*E_quad(W) + sum(2*d1*d2)` conservation and
          Shield (`q | E`) vs. AntiShield (`q nmid E`) energy inflation.
  Test 2: Physical `[3, E - 3]` PA-PA Goldbach window (`E = 100..2000` step 2 +
          anchors `2310, 5040, 10000` + `{0, 2, 4}`), exact integer Cauchy-Schwarz
          escape-loop floor `L^2 <= (K + 1) * E_quad` across all 3 Mod-12 rail pairs,
          and stage-by-stage coalescence energy trajectory (`BUR-GUARD-1`).
  Test 3: Exact `#049` Burau braid energy delta `2*d2*(d1 + d2 + d3)` in `Z` (`B_1^2 = I`),
          `#133` `GaussInt` 4-beat cycle (`B_i^4 = I`) & Yang-Baxter (`B_1 B_2 B_1 = B_2 B_1 B_2`),
          plus `BUR-GUARD-2` holomorphic vs. Hermitian norm-squared energy behavior.
  Test 4: 2D Gaussian bilateral Shield vs. AntiShield gap energy on `V = (-5, 5)` (`50` slots)
          and `V = (-15, 15)` (`450` slots).
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

ROOT_RESEARCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT_RESEARCH / "ImaginaryPrimePulseGenerator"))

from verify_2d_prime_generator import (  # type: ignore  # noqa: E402
    Int2,
    b_pulse_z,
    gauss_add,
    gauss_gcd_q1,
    gauss_mul,
    gauss_norm,
    gauss_order_key,
    gauss_sub,
    voronoi_tile,
)


# ---------------------------------------------------------------------------
# Discrete Primorial & Pure-Pulse Prime Helpers
# ---------------------------------------------------------------------------


def rational_primes_up_to(limit: int) -> List[int]:
    primes: List[int] = []
    for n in range(2, limit + 1):
        sq = math.isqrt(n)
        divisible = False
        for p in primes:
            if p > sq:
                break
            if b_pulse_z(p, n) == 1:
                divisible = True
                break
        if not divisible:
            primes.append(n)
    return primes


def bilateral_coset(w: int, e_even: int) -> List[int]:
    return [a for a in range(1, w) if math.gcd(a, w) == 1 and math.gcd((e_even - a) % w, w) == 1]


def cyclic_gaps(slots: List[int], period: int) -> List[int]:
    assert len(slots) >= 1
    gaps = [slots[i + 1] - slots[i] for i in range(len(slots) - 1)]
    gaps.append(period + slots[0] - slots[-1])
    assert sum(gaps) == period
    return gaps


def quad_energy_z(ds: List[int]) -> int:
    return sum(d * d for d in ds)


def is_cyclic_rotation(a: List[int], b: List[int]) -> bool:
    if len(a) != len(b):
        return False
    if not a:
        return True
    b2 = b + b
    n = len(a)
    return any(b2[i : i + n] == a for i in range(n))


# ---------------------------------------------------------------------------
# Test 1: Exact Cyclic Primorial Bilateral `runPrimorialTower`
# ---------------------------------------------------------------------------


def evolve_bilateral_gaps_one_step(
    w_prev: int, q: int, e_even: int, slots_prev: List[int], gaps_prev: List[int]
) -> Tuple[List[int], List[int], int]:
    """
    Advance `(slots_prev, gaps_prev)` from period `w_prev` to `q * w_prev` using
    `repeatStepList q` + exact cyclic coalescence merges, returning
    `(new_slots_expected_sorted, evolved_gaps, total_coalesce_energy_gain)`.
    """
    n_slots = len(slots_prev)
    assert len(gaps_prev) == n_slots
    lifts = [a + c * w_prev for c in range(q) for a in slots_prev]
    gaps_rep = gaps_prev * q

    kept_flags = [
        (x % q != 0) and (((e_even - x) % q) != 0)
        for x in lifts
    ]
    first_kept = kept_flags.index(True)

    # Rotate linearly so position 0 is guaranteed kept (avoids cyclic wrap special cases)
    lifts_rot = lifts[first_kept:] + lifts[:first_kept]
    gaps_rot = gaps_rep[first_kept:] + gaps_rep[:first_kept]
    flags_rot = kept_flags[first_kept:] + kept_flags[:first_kept]

    evolved_gaps: List[int] = []
    gains = 0
    cur_gap = gaps_rot[0]
    for idx in range(1, len(lifts_rot)):
        g_next = gaps_rot[idx]
        if flags_rot[idx]:
            evolved_gaps.append(cur_gap)
            cur_gap = g_next
        else:
            gains += 2 * cur_gap * g_next
            cur_gap += g_next
    evolved_gaps.append(cur_gap)

    kept_slots = sorted(x for x, keep in zip(lifts, kept_flags) if keep)
    return kept_slots, evolved_gaps, gains


def run_test_1() -> Dict[str, object]:
    targets = [2, 4, 6, 8, 10, 12, 30, 210, 2310]
    stage_primes = [5, 7, 11]  # W: 6 -> 30 -> 210 -> 2310

    exact_steps = 0
    shield_inflations: List[float] = []
    antishield_inflations: List[float] = []
    w2310_summary: List[Dict[str, object]] = []

    for e_val in targets:
        w = 6
        slots = bilateral_coset(w, e_val)
        gaps = cyclic_gaps(slots, w)
        eq = quad_energy_z(gaps)
        assert w * w <= len(gaps) * eq

        for q in stage_primes:
            slots_next, evolved_gaps, gains = evolve_bilateral_gaps_one_step(w, q, e_val, slots, gaps)
            target_slots = bilateral_coset(w * q, e_val)
            assert slots_next == target_slots
            target_gaps = cyclic_gaps(target_slots, w * q)
            assert is_cyclic_rotation(evolved_gaps, target_gaps)

            eq_next = quad_energy_z(evolved_gaps)
            assert eq_next == q * eq + gains
            w_next = w * q
            assert w_next * w_next <= len(evolved_gaps) * eq_next

            infl = eq_next / float(q * eq)
            if e_val % q == 0:
                shield_inflations.append(infl)
            else:
                antishield_inflations.append(infl)

            w = w_next
            slots = target_slots
            gaps = target_gaps
            eq = eq_next
            exact_steps += 1

        k = len(gaps)
        eta = (w * w / float(eq)) / float(k)
        w2310_summary.append(
            {
                "E": e_val,
                "E_mod_12": e_val % 12,
                "K": k,
                "E_quad": eq,
                "cs_floor": (w * w + eq - 1) // eq,
                "cs_efficiency_eta": eta,
            }
        )

    return {
        "ok": True,
        "targets_tested": len(targets),
        "exact_tower_steps_verified": exact_steps,
        "shield_mean_inflation": sum(shield_inflations) / len(shield_inflations),
        "shield_max_inflation": max(shield_inflations),
        "antishield_mean_inflation": sum(antishield_inflations) / len(antishield_inflations),
        "antishield_max_inflation": max(antishield_inflations),
        "w2310_extremes": [
            r for r in w2310_summary if r["E"] in (2, 4, 6, 8, 12, 2310)
        ],
    }


# ---------------------------------------------------------------------------
# Test 2: Physical Goldbach Window [3, E - 3] & Stage-by-Stage Energy Trajectory
# ---------------------------------------------------------------------------


def run_test_2() -> Dict[str, object]:
    max_e = 10004
    primes = rational_primes_up_to(max_e)
    prime_set = set(primes)
    odd_primes = [p for p in primes if p >= 3]

    e_grid = list(range(100, 2002, 2)) + [2310, 2312, 2314, 5040, 5042, 5044, 10000, 10002, 10004]
    by_rail_pair: Dict[str, List[Dict[str, float]]] = {
        "E00_E06": [],
        "E04_E08": [],
        "E02_E10": [],
    }
    def rail_bucket(e_mod12: int) -> str:
        if e_mod12 in (0, 6):
            return "E00_E06"
        if e_mod12 in (4, 8):
            return "E04_E08"
        return "E02_E10"

    worst_tightness = 1.0
    best_tightness = 0.0
    witness_records: List[Dict[str, object]] = []

    for e_val in e_grid:
        witnesses = [p for p in odd_primes if p <= e_val - 3 and (e_val - p) in prime_set]
        assert len(witnesses) >= 2
        ds_full = [witnesses[0] - 3] + [
            witnesses[i + 1] - witnesses[i] for i in range(len(witnesses) - 1)
        ] + [(e_val - 3) - witnesses[-1]]
        span_l = e_val - 6
        assert sum(ds_full) == span_l and len(ds_full) == len(witnesses) + 1

        eq = quad_energy_z(ds_full)
        assert eq < span_l * span_l
        cs_total_slots_floor = (span_l * span_l + eq - 1) // eq
        assert len(ds_full) >= cs_total_slots_floor >= 2
        cs_witness_floor = cs_total_slots_floor - 1
        assert len(witnesses) >= cs_witness_floor >= 1

        tightness = cs_witness_floor / float(len(witnesses))
        worst_tightness = min(worst_tightness, tightness)
        best_tightness = max(best_tightness, tightness)

        rec = {
            "E": e_val,
            "K": len(witnesses),
            "E_quad": eq,
            "cs_witness_floor": cs_witness_floor,
            "tightness": tightness,
        }
        by_rail_pair[rail_bucket(e_val % 12)].append(
            {"K": float(len(witnesses)), "cs_floor": float(cs_witness_floor), "tightness": tightness}
        )
        if e_val in (210, 2000, 2310, 5040, 10000):
            witness_records.append(rec)

    rail_summary = {}
    for bucket, rows in by_rail_pair.items():
        ts = [r["tightness"] for r in rows]
        rail_summary[bucket] = {
            "count": len(rows),
            "min_tightness": min(ts),
            "mean_tightness": sum(ts) / len(ts),
            "max_tightness": max(ts),
        }

    # BUR-GUARD-1: Stage-by-stage physical coalescence trajectory along q = 3, 5, ..., <= sqrt(E)
    trajectory_targets = [210, 2310, 5040, 5042, 5044]
    trajectories: List[Dict[str, object]] = []
    for e_val in trajectory_targets:
        span_l = e_val - 6
        sq_e = math.isqrt(e_val)
        q_list = [p for p in odd_primes if p <= sq_e]

        survivors = list(range(3, e_val - 2, 2))
        gaps_prev = [survivors[i + 1] - survivors[i] for i in range(len(survivors) - 1)]
        ds_init = [survivors[0] - 3] + gaps_prev + [(e_val - 3) - survivors[-1]]
        eq_prev = quad_energy_z(ds_init)

        max_infl = 1.0
        max_infl_q = 3
        stages_run = 0
        for q in q_list:
            survivors = [
                a for a in survivors
                if not ((a % q == 0 and a != q) or (((e_val - a) % q == 0) and (e_val - a) != q))
            ]
            ds_cur = [survivors[0] - 3] + [
                survivors[i + 1] - survivors[i] for i in range(len(survivors) - 1)
            ] + [(e_val - 3) - survivors[-1]]
            eq_cur = quad_energy_z(ds_cur)
            assert eq_cur >= eq_prev
            infl = eq_cur / float(eq_prev)
            if infl > max_infl:
                max_infl = infl
                max_infl_q = q
            eq_prev = eq_cur
            stages_run += 1

        # Exact match against PA-PA Goldbach witnesses!
        expected_witnesses = [p for p in odd_primes if p <= e_val - 3 and (e_val - p) in prime_set]
        assert survivors == expected_witnesses
        trajectories.append(
            {
                "E": e_val,
                "E_mod_12": e_val % 12,
                "sqrt_E_primes": stages_run,
                "final_K": len(survivors),
                "final_E_quad_over_L2": eq_prev / float(span_l * span_l),
                "final_headroom_1_minus_eq_over_L2": 1.0 - eq_prev / float(span_l * span_l),
                "max_single_prime_inflation": max_infl,
                "max_inflation_prime_q": max_infl_q,
            }
        )

    return {
        "ok": True,
        "e_count_tested": len(e_grid),
        "all_unconditionally_non_trapped": True,
        "overall_min_tightness": worst_tightness,
        "overall_max_tightness": best_tightness,
        "rail_pair_summary": rail_summary,
        "anchor_snapshots": witness_records,
        "bur_guard_1_trajectories": trajectories,
    }


# ---------------------------------------------------------------------------
# Test 3: Burau Braid Energy Delta, GaussInt 2-Beat/4-Beat & Yang-Baxter
# ---------------------------------------------------------------------------


def burau_head3(t, ds: List):
    if len(ds) < 3:
        return list(ds)
    d1, d2, d3 = ds[0], ds[1], ds[2]
    if isinstance(t, tuple):
        return [
            gauss_add(d1, d2),
            gauss_mul((-t[0], -t[1]), d2),
            gauss_add(gauss_mul(t, d2), d3),
        ] + ds[3:]
    return [d1 + d2, -t * d2, t * d2 + d3] + ds[3:]


def burau_at(t, k: int, ds: List) -> List:
    if k == 0:
        return burau_head3(t, ds)
    if not ds:
        return []
    return [ds[0]] + burau_at(t, k - 1, ds[1:])


def burau_braid_word(t, word: List[int], ds: List) -> List:
    acc = list(ds)
    for k in word:
        acc = burau_at(t, k, acc)
    return acc


def local_burau_energy_delta_z(k: int, ds: List[int]) -> int:
    if k == 0:
        if len(ds) < 3:
            return 0
        d1, d2, d3 = ds[0], ds[1], ds[2]
        return 2 * d2 * (d1 + d2 + d3)
    if not ds:
        return 0
    return local_burau_energy_delta_z(k - 1, ds[1:])


def braid_word_energy_delta_z(word: List[int], ds: List[int]) -> int:
    acc = list(ds)
    total = 0
    for k in word:
        total += local_burau_energy_delta_z(k, acc)
        acc = burau_at(1, k, acc)
    return total


def burau4_left_g(t: Int2, d: Tuple[Int2, Int2, Int2, Int2]) -> Tuple[Int2, Int2, Int2, Int2]:
    b = burau_head3(t, [d[0], d[1], d[2]])
    return (b[0], b[1], b[2], d[3])


def burau4_right_g(t: Int2, d: Tuple[Int2, Int2, Int2, Int2]) -> Tuple[Int2, Int2, Int2, Int2]:
    b = burau_head3(t, [d[1], d[2], d[3]])
    return (d[0], b[0], b[1], b[2])


def holomorphic_energy_g(ds: List[Int2]) -> Int2:
    acc: Int2 = (0, 0)
    for d in ds:
        acc = gauss_add(acc, gauss_mul(d, d))
    return acc


def hermitian_energy_g(ds: List[Int2]) -> int:
    return sum(gauss_norm(d) for d in ds)


def run_test_3() -> Dict[str, object]:
    # Integer t = 1 (`p ≡ 1 (4)`): exact quadratic energy delta & B_1^2 = I involution
    word = [0, 2, 1, 4, 3, 2, 0]
    int_checks = 0
    inv_checks = 0
    for w, e_val in ((30, 12), (210, 210), (210, 20)):
        ds = cyclic_gaps(bilateral_coset(w, e_val), w)
        after = burau_braid_word(1, word, ds)
        assert sum(after) == sum(ds)
        assert quad_energy_z(after) - quad_energy_z(ds) == braid_word_energy_delta_z(word, ds)
        int_checks += 1
        for k in range(max(1, len(ds) - 2)):
            assert burau_at(1, k, burau_at(1, k, ds)) == ds
            inv_checks += 1

    # GaussInt t = (0, 1) (`i`, inert `p ≡ 3 (4)`): B_i^2 middle sign flip, B_i^4 = I, Yang-Baxter
    tile = voronoi_tile((-5, 5))[:12]
    g_one: Int2 = (1, 0)
    g_i: Int2 = (0, 1)
    four_beat_checks = 0
    yb_checks = 0
    holo_deltas: List[Int2] = []
    herm_deltas: List[int] = []

    for idx in range(len(tile) - 3):
        d1, d2, d3, d4 = tile[idx], tile[idx + 1], tile[idx + 2], tile[idx + 3]
        tri = [d1, d2, d3]
        b1 = burau_head3(g_i, tri)
        b2 = burau_head3(g_i, b1)
        b3 = burau_head3(g_i, b2)
        b4 = burau_head3(g_i, b3)
        assert b4 == tri
        assert b2 == [
            gauss_add(d1, gauss_mul((1, -1), d2)),
            (-d2[0], -d2[1]),
            gauss_add(gauss_mul((1, 1), d2), d3),
        ]
        four_beat_checks += 1

        # Exact holomorphic energy delta under B_i: 2*d2*(d1 - d2 + i*d3)
        h_before = holomorphic_energy_g(tri)
        h_after = holomorphic_energy_g(b1)
        expected_delta = gauss_mul(
            (2 * d2[0], 2 * d2[1]),
            gauss_add(gauss_sub(d1, d2), gauss_mul(g_i, d3)),
        )
        assert gauss_sub(h_after, h_before) == expected_delta
        holo_deltas.append(expected_delta)
        herm_deltas.append(hermitian_energy_g(b1) - hermitian_energy_g(tri))

        quad = (d1, d2, d3, d4)
        for t in (g_one, g_i):
            lhs = burau4_left_g(t, burau4_right_g(t, burau4_left_g(t, quad)))
            rhs = burau4_right_g(t, burau4_left_g(t, burau4_right_g(t, quad)))
            assert lhs == rhs
            yb_checks += 1

    return {
        "ok": True,
        "z_energy_delta_checks": int_checks,
        "z_two_beat_involution_checks": inv_checks,
        "gauss_four_beat_checks": four_beat_checks,
        "gauss_yang_baxter_checks": yb_checks,
        "bur_guard_2_sample": {
            "holomorphic_deltas_first_3": [list(x) for x in holo_deltas[:3]],
            "hermitian_normsq_deltas_first_3": herm_deltas[:3],
        },
    }


# ---------------------------------------------------------------------------
# Test 4: 2D Gaussian Bilateral Shield vs AntiShield Gap Energy
# ---------------------------------------------------------------------------


def run_test_4() -> Dict[str, object]:
    configs = [
        ((-5, 5), [(0, 0), (1, 2), (2, 1), (1, 0)]),
        ((-15, 15), [(0, 0), (1, 2), (3, 0), (-5, 5), (1, 0)]),
    ]
    rows: List[Dict[str, object]] = []
    for period, centers in configs:
        tile_reim = sorted(voronoi_tile(period), key=lambda z: (z[0], z[1]))
        tile_norm = sorted(voronoi_tile(period), key=gauss_order_key)
        n_slots = len(tile_reim)
        for center in centers:
            for order_name, ordered in (("re_im", tile_reim), ("norm_key", tile_norm)):
                surv_idx = [
                    idx
                    for idx, r in enumerate(ordered)
                    if gauss_gcd_q1(gauss_sub(center, r), period) == (1, 0)
                    and gauss_gcd_q1(gauss_add(center, r), period) == (1, 0)
                ]
                gaps = cyclic_gaps(surv_idx, n_slots)
                eq = quad_energy_z(gaps)
                assert n_slots * n_slots <= len(gaps) * eq
                eta = (n_slots * n_slots / float(eq)) / float(len(gaps))
                rows.append(
                    {
                        "period": list(period),
                        "N_period": n_slots,
                        "center": list(center),
                        "ordering": order_name,
                        "K": len(gaps),
                        "E_quad": eq,
                        "cs_efficiency_eta": eta,
                    }
                )

    return {
        "ok": True,
        "comparisons": len(rows),
        "results": rows,
    }


def main() -> None:
    receipt = {
        "test_1_cyclic_primorial_bilateral_tower": run_test_1(),
        "test_2_goldbach_window_and_stage_trajectory": run_test_2(),
        "test_3_burau_braid_and_gaussint_cycles": run_test_3(),
        "test_4_2d_gaussian_bilateral_gap_energy": run_test_4(),
    }
    receipt["all_checks_ok"] = all(sec["ok"] for sec in receipt.values())

    out_path = Path(__file__).resolve().parent / "burau_mur_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": receipt["all_checks_ok"], "receipt_path": str(out_path)}, indent=2))
    assert receipt["all_checks_ok"] is True


if __name__ == "__main__":
    main()
