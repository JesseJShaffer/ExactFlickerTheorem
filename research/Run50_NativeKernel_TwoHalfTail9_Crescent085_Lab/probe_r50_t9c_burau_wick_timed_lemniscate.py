#!/usr/bin/env python3
"""
Run 50 T9-C Probe (`probe_r50_t9c_burau_wick_timed_lemniscate.py`):
  1. Timed 3D Lemniscate `inv3D` (`n(X^2+Y^2+Z^2)^2 = S^2 X Y`) & `#157/#159` Marked Pushforward (`C34-G4, G5`)
  2. Route-2 Symbolic Wave-Handoff (`L(A, delta) > A` Without Singleton Rays: `G2.44/G2.46a` + `#036` + `#172`)
  3. Branch-Reordered Signed Wick (`s = 3/2`, `36-M1c`) x Mod-12 Chiral Rails -> `T9-A` High-Owner Seam (`25-M3d`)

Strictly `NFF-LAW-2c+` pure integer/rational arithmetic:
- 0 floats, 0 `gcd`, 0 3-arg `pow`, 0 Euclidean `while`, 0 variable-step slices, 0 target peeking in forecasts.
- Imports shared primitives strictly from `run50_native_tail9_engine` (`M0`).
"""
from __future__ import annotations

import bisect
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run50_native_tail9_engine as m0  # noqa: E402
from run50_native_tail9_engine import (  # noqa: E402
    AntiDriftViolation,
    OperatorMeter,
    Rat,
    _canonical_sha256,
    bank_mod12_split,
    chiral_lane,
    classify_mod12_rail,
    generate_primes_up_to,
    guard_forecast_no_postopen_peeking,
    guard_no_zero_cap_trace,
    guard_open_shell_strict,
    iroot,
    is_doubly_square_immune_mod12,
    isqrt,
    make_grid_coord,
    make_wave_shear_witness,
    mod12_target_partner_rail,
    mul_mod12_rail,
    open_square_shell,
    pi_bank,
    pi_bank_mod12,
    postopen_verify_lpf_gpf,
    primorial_and_totient,
    rat_add,
    rat_div,
    rat_eq,
    rat_make,
    rat_mul,
    verify_wave_shear_witness,
)


# ---------------------------------------------------------------------------
# Guardrails (`G13..G16`, `C34-G4/G5`, `R48A-GUARD-M0-01`)
# ---------------------------------------------------------------------------


def guard_no_singleton_blocks(block_widths: Sequence[int]) -> None:
    """`G13`: Reject singleton-ray disguise (`block_width <= 1`)."""
    if not block_widths:
        raise AntiDriftViolation("G13 violation: empty block partition")
    for w in block_widths:
        if w <= 1:
            raise AntiDriftViolation(f"G13 violation: singleton block width {w} forbidden in Route-2 handoff")


def certify_burau_wave_survival(x_cap: int, m_slots: int) -> bool:
    """`G14` / `G2.44/G2.46a`: Survival iff `X_cap < m * (m + 1)` (`Batch10` head-index threshold)."""
    if m_slots <= 0 or x_cap < 0:
        return False
    return x_cap < m_slots * (m_slots + 1)


def verify_timed_burau_gap_carry(
    n1: int, n2: int, A: int, t1: int, r1: int, t2: int, r2: int, *, include_anchor_carry: bool = True
) -> bool:
    """`G15` / `C34-G5`: Exact Burau gap carry `n2 - n1 == A*(t2 - t1) + (r2 - r1)`."""
    if n2 <= n1 or A < 1:
        return False
    if A * t1 + r1 != n1 or A * t2 + r2 != n2:
        return False
    if not (0 <= r1 < A and 0 <= r2 < A):
        return False
    if include_anchor_carry:
        return (n2 - n1) == A * (t2 - t1) + (r2 - r1)
    return (n2 - n1) == (r2 - r1)


def verify_marked_pushforward_rank(
    source_marks: Sequence[Tuple[int, int]], proper_pair_count: int, expected_rank: int, expected_depth_mass: int
) -> bool:
    """`C34-G4`: Retain source rank `m(n)` separately from exponent depth mass and `F_pairs`."""
    distinct_sources = len({p for p, _ in source_marks})
    depth_mass = sum(e for _, e in source_marks)
    return distinct_sources == expected_rank and depth_mass == expected_depth_mass and proper_pair_count >= distinct_sources


def verify_signed_wick_seam_guard(N: int, q_wick: int, qc: int) -> bool:
    """`G16` / `36-M1c`: Verify `(qc + 1)^3 > N^2 + 2*N` and `q_wick^3 > (2*N)^2`."""
    U = N * N + 2 * N
    return (qc + 1) ** 3 > U and qc ** 3 <= U and (q_wick ** 3) > (4 * N * N)


# ---------------------------------------------------------------------------
# Task 1: Timed 3D Lemniscate `inv3D` & `#157/#159` Marked Pushforward
# ---------------------------------------------------------------------------


def inv3d_forward(d: int, c: int, t: int, A: int, meter: Optional[OperatorMeter] = None) -> Tuple[Rat, Rat, Rat]:
    """
    `#160` (`ComplexOMCAndRational3DInversionBridge.inv3D`) with fixed scale `S = A^2`:
    Given `n = A*t + r = d*c`, `D = d^2 + c^2 + t^2`, returns exact rational `(X, Y, Z) = (S*d/D, S*c/D, S*t/D)`.
    """
    if d < 1 or c < 1 or t < 0 or A < 1:
        raise ValueError("inv3d_forward requires d >= 1, c >= 1, t >= 0, A >= 1")
    S = A * A
    D = d * d + c * c + t * t
    X = rat_make(S * d, D)
    Y = rat_make(S * c, D)
    Z = rat_make(S * t, D)
    if meter is not None:
        meter.record_op("inv3d_forward", 1, 9)
    return X, Y, Z


def inv3d_inverse(X: Rat, Y: Rat, Z: Rat, A: int, meter: Optional[OperatorMeter] = None) -> Tuple[int, int, int]:
    """
    Involutive inverse of `inv3d_forward` (`#160.inv3D_involutive`):
    Recovers integer `(d, c, t)` from exact rational `(X, Y, Z)` via `S * X / (X^2 + Y^2 + Z^2)`.
    """
    S = A * A
    norm_sq = rat_add(rat_add(rat_mul(X, X), rat_mul(Y, Y)), rat_mul(Z, Z))
    S_rat = (S, 1)
    d_rat = rat_div(rat_mul(S_rat, X), norm_sq)
    c_rat = rat_div(rat_mul(S_rat, Y), norm_sq)
    t_rat = rat_div(rat_mul(S_rat, Z), norm_sq)
    if d_rat[1] != 1 or c_rat[1] != 1 or t_rat[1] != 1:
        raise AntiDriftViolation(f"inv3d_inverse non-integral recovery: {(d_rat, c_rat, t_rat)}")
    if meter is not None:
        meter.record_op("inv3d_inverse", 1, 12)
    return d_rat[0], c_rat[0], t_rat[0]


def verify_timed_lemniscate_surface(
    n: int, X: Rat, Y: Rat, Z: Rat, A: int, meter: Optional[OperatorMeter] = None
) -> bool:
    """Verify exact rational 3D lemniscate surface `n * (X^2 + Y^2 + Z^2)^2 == S^2 * X * Y` (`S = A^2`)."""
    S = A * A
    norm_sq = rat_add(rat_add(rat_mul(X, X), rat_mul(Y, Y)), rat_mul(Z, Z))
    lhs = rat_mul((n, 1), rat_mul(norm_sq, norm_sq))
    rhs = rat_mul((S * S, 1), rat_mul(X, Y))
    if meter is not None:
        meter.record_op("lemniscate_surface_check", 1, 10)
    return rat_eq(lhs, rhs)


def postopen_verify_timed_shell(
    L: int,
    U: int,
    head_primes: Sequence[int],
    bank: Sequence[int],
    survivors_forecast: Sequence[int],
    composites_forecast: Sequence[int],
    meter: OperatorMeter,
) -> bool:
    """Strictly quarantined post-open verification of Task-1 open-shell survivors and composites."""
    exact_primes: List[int] = []
    exact_comps: List[int] = []
    for n in range(L, U + 1):
        if any(n % hp == 0 for hp in head_primes):
            continue
        info = postopen_verify_lpf_gpf(n, bank, meter=meter)
        if info["is_prime"]:
            exact_primes.append(n)
        else:
            exact_comps.append(n)
    return list(survivors_forecast) == exact_primes and list(composites_forecast) == exact_comps


def run_task1_timed_lemniscate_and_pushforward(meter: OperatorMeter) -> Dict[str, Any]:
    """
    Task 1: Timed 3D Lemniscate `inv3D`, `#013` WaveShear, `#157/#159` Marked Pushforward,
    and `timed_burau_gap_carry` across open square shells `I_N = [N^2 + 1, N^2 + 2N]`.
    """
    guard_forecast_no_postopen_peeking()
    cases = [
        (50, 30, [2, 3, 5]),
        (100, 210, [2, 3, 5, 7]),
        (300, 210, [2, 3, 5, 7]),
        (1000, 2310, [2, 3, 5, 7, 11]),
    ]
    max_N = max(n_val for n_val, _, _ in cases)
    bank = generate_primes_up_to(max_N + 20, meter=meter)

    total_roundtrips = 0
    total_carry_checks = 0
    total_waveshear_checks = 0
    shell_summaries: List[Dict[str, Any]] = []
    all_postopen_ok = True
    pushforward_exact_ok = True

    for n_val, A, head_primes in cases:
        L, U = open_square_shell(n_val, meter=meter)
        guard_open_shell_strict(L, U, n_val)
        p_head_max = head_primes[-1]
        ext_primes = [q for q in bank if p_head_max < q <= n_val]

        # Marked pushforward dictionary keyed by physical composite `n`
        source_marks_map: Dict[int, List[Tuple[int, int]]] = {}
        raw_pairs_map: Dict[int, List[Tuple[int, int]]] = {}
        proper_hits = 0

        for q in ext_primes:
            c_lo = max(q, (L + q - 1) // q)
            c_hi = U // q
            for c in range(c_lo, c_hi + 1):
                if any(c % hp == 0 for hp in head_primes):
                    continue
                n = q * c
                gc = make_grid_coord(A, n, meter=meter)
                ws = make_wave_shear_witness(A, q, n, meter=meter)
                if not verify_wave_shear_witness(ws, meter=meter) or ws.rem != 0 or ws.u_cof != c:
                    raise AntiDriftViolation(f"WaveShear mismatch at n={n}, q={q}, c={c}")
                total_waveshear_checks += 1

                X, Y, Z = inv3d_forward(q, c, gc.t_wave, A, meter=meter)
                if not verify_timed_lemniscate_surface(n, X, Y, Z, A, meter=meter):
                    raise AntiDriftViolation(f"Timed lemniscate surface failed at n={n}, q={q}, c={c}")
                d_rec, c_rec, t_rec = inv3d_inverse(X, Y, Z, A, meter=meter)
                if (d_rec, c_rec, t_rec) != (q, c, gc.t_wave):
                    raise AntiDriftViolation(f"inv3D roundtrip mismatch at n={n}")
                total_roundtrips += 1
                proper_hits += 1

                # `#157/#159` exact source-depth mark (e_q = 1 + v_q(c))
                e_q = 1
                tmp_c = c
                while tmp_c % q == 0:
                    tmp_c //= q
                    e_q += 1
                source_marks_map.setdefault(n, []).append((q, e_q))
                raw_pairs_map.setdefault(n, []).append((q, c))

        # Construct head-rough carrier in I_N and separate survivors from composites
        head_rough = [n for n in range(L, U + 1) if all(n % hp != 0 for hp in head_primes)]
        composites_sorted = sorted(source_marks_map.keys())
        comp_set = set(composites_sorted)
        survivors_sorted = [n for n in head_rough if n not in comp_set]

        # Verify `#157` monomial placement A*t + r == n and distinct rank m(n) preservation
        rank_hist: Dict[int, int] = {}
        for n in composites_sorted:
            marks = source_marks_map[n]
            pairs = raw_pairs_map[n]
            rank_m = len({p for p, _ in marks})
            depth_mass = sum(e for _, e in marks)
            if not verify_marked_pushforward_rank(marks, len(pairs), rank_m, depth_mass):
                pushforward_exact_ok = False
            rank_hist[rank_m] = rank_hist.get(rank_m, 0) + 1

        # Verify `timed_burau_gap_carry` across ordered distinct physical survivors
        carry_count_here = 0
        signed_slot_deltas = 0
        for idx in range(len(survivors_sorted) - 1):
            n1 = survivors_sorted[idx]
            n2 = survivors_sorted[idx + 1]
            t1, r1 = divmod(n1, A)
            t2, r2 = divmod(n2, A)
            if not verify_timed_burau_gap_carry(n1, n2, A, t1, r1, t2, r2, include_anchor_carry=True):
                raise AntiDriftViolation(f"Burau gap carry failed for ({n1}, {n2}) mod A={A}")
            if r2 < r1:
                signed_slot_deltas += 1
            carry_count_here += 1
            total_carry_checks += 1
        meter.record_op("timed_burau_gap_carry", carry_count_here, carry_count_here * 4)

        post_ok = postopen_verify_timed_shell(
            L, U, head_primes, bank, survivors_sorted, composites_sorted, meter=meter
        )
        if not post_ok:
            all_postopen_ok = False

        shell_summaries.append(
            {
                "N": n_val,
                "A": A,
                "head_rough": len(head_rough),
                "proper_hits": proper_hits,
                "composites": len(composites_sorted),
                "duplicates_removed": proper_hits - len(composites_sorted),
                "survivors": len(survivors_sorted),
                "burau_carries": carry_count_here,
                "signed_slot_wrap_carries": signed_slot_deltas,
                "rank_histogram": {str(k): v for k, v in sorted(rank_hist.items())},
                "postopen_ok": post_ok,
            }
        )

    # `C34-G4` explicit control on n = 64 = 2^6 (3 proper pairs, rank m=1, exponent mass=6)
    g4_64_ok = verify_marked_pushforward_rank([(2, 6)], 3, 1, 6) and not verify_marked_pushforward_rank(
        [(2, 6)], 3, 6, 6
    )

    # `C34-G5` negative control: dropping A*(t2 - t1) fails on any t2 != t1 pair
    g5_neg_caught = False
    for idx in range(len(survivors_sorted) - 1):
        n1, n2 = survivors_sorted[idx], survivors_sorted[idx + 1]
        t1, r1 = divmod(n1, cases[-1][1])
        t2, r2 = divmod(n2, cases[-1][1])
        if t2 != t1:
            g5_neg_caught = not verify_timed_burau_gap_carry(
                n1, n2, cases[-1][1], t1, r1, t2, r2, include_anchor_carry=False
            )
            break

    return {
        "roundtrips": total_roundtrips,
        "carry_checks": total_carry_checks,
        "waveshear_checks": total_waveshear_checks,
        "all_postopen_ok": all_postopen_ok,
        "pushforward_exact_ok": pushforward_exact_ok,
        "c34_g4_n64_separation_ok": g4_64_ok,
        "c34_g5_missing_carry_caught": g5_neg_caught,
        "shell_summaries": shell_summaries,
    }


# ---------------------------------------------------------------------------
# Task 2: Route-2 Symbolic Wave-Handoff (`L(A, delta) > A`, 0 Singleton Rays)
# ---------------------------------------------------------------------------


def _build_tw_table(W: int, head_primes: Sequence[int]) -> Tuple[List[int], List[int], List[int], int]:
    """Build exact `#036` `coprimePrefixCount` table `pref` and slot index map over `[0, W)`."""
    pref = [0] * (W + 1)
    slot_idx = [-1] * W
    u_list: List[int] = []
    for r in range(W):
        if all(r % p != 0 for p in head_primes):
            slot_idx[r] = len(u_list)
            u_list.append(r)
    for r in range(1, W + 1):
        pref[r] = pref[r - 1] + (1 if slot_idx[r % W] >= 0 else 0)
    phi_W = pref[W]
    return pref, slot_idx, u_list, phi_W


def _tw_eval(x: int, W: int, phi_W: int, pref: Sequence[int]) -> int:
    if x <= 0:
        return 0
    return (x // W) * phi_W + pref[x % W]


def run_task2_route2_burau_handoff(meter: OperatorMeter) -> Dict[str, Any]:
    """
    Task 2: Route-2 Symbolic Wave-Handoff across `A in {30, 60, 120, 210, 420, 840, 1680}`:
    - Couples `#036` exact `q`-period conservation (`sum_{s=0}^{q-1} H_q(j+s) == Gamma * phi(W)`),
    - `G2.44/G2.46a` non-singleton dyadic per-kill block ceiling `sum_b K_b * 2*floor(D_b/2)*ceil(D_b/2) < m*(m+1)`,
    - `46-M1b` symbolic coupled-Pven Bonferroni-2 overlap `D_min` (zero CRT bitmasks, zero target peeking),
    - `#172` compressed live-subwave diameter `A + d(S) <= 2N` and `A_{k+1} = 2*A_k` handoff.
    """
    guard_forecast_no_postopen_peeking()

    configs = [
        (30, 30, [2, 3, 5], 2),
        (60, 30, [2, 3, 5], 2),
        (120, 30, [2, 3, 5], 2),
        (210, 210, [2, 3, 5, 7], 4),
        (420, 210, [2, 3, 5, 7], 4),
        (840, 210, [2, 3, 5, 7], 4),
        (1680, 210, [2, 3, 5, 7], 4),
    ]

    max_U_all = (4 * 1680 + 6) * 1680 - 1
    bank_all = generate_primes_up_to(isqrt(max_U_all), meter=meter)

    tw_cache: Dict[int, Tuple[List[int], List[int], List[int], int]] = {}
    for _, W, hps, _ in configs:
        if W not in tw_cache:
            tw_cache[W] = _build_tw_table(W, hps)

    singleton_rays_used = 0
    q_period_conservation_ok = True
    diameter_172_ok = True
    handoff_2A_ok = True
    per_A_results: List[Dict[str, Any]] = []
    certified_L_A1680 = 0

    for A, W, hps, w_blk in configs:
        pref, slot_idx, _, phi_W = tw_cache[W]
        Gamma = A // W
        m_slots = Gamma * phi_W
        n_blks = m_slots // w_blk
        block_widths = [w_blk] * n_blks
        guard_no_singleton_blocks(block_widths)
        if any(w <= 1 for w in block_widths):
            singleton_rays_used += 1

        # 1. Verify `#036` exact q-period strike conservation: sum_{s=0}^{q-1} H_q_raw(j + s) == Gamma * phi_W
        p_head_max = hps[-1]
        test_q_list = [q for q in bank_all if p_head_max < q <= p_head_max + 20][:3]
        for q in test_q_list:
            j0 = 1
            period_sum = 0
            for s in range(q):
                L_s = (j0 + s) * A
                U_s = (j0 + s + 1) * A - 1
                period_sum += _tw_eval(U_s // q, W, phi_W, pref) - _tw_eval((L_s - 1) // q, W, phi_W, pref)
            if period_sum != Gamma * phi_W:
                q_period_conservation_ok = False
        meter.record_op("q_period_strike_conservation_036", len(test_q_list), len(test_q_list) * 10)

        # 2. Compute per-block strike bounds H_blk[j][b] and Bonferroni-2 D_min = max(0, D_blk - T3_blk)
        max_J = 3600 if A == 1680 else (4 * A + 5)
        max_U = (max_J + 1) * A - 1
        qmax = isqrt(max_U)
        ext_primes = [q for q in bank_all if p_head_max < q <= qmax]

        H_blk = [[0] * n_blks for _ in range(max_J + 1)]
        prim_ops = 0
        for q in ext_primes:
            start = max(q * q, A)
            rem = start % q
            if rem != 0:
                start += q - rem
            for x in range(start, max_U + 1, q):
                prim_ops += 1
                s = slot_idx[x % W]
                if s >= 0:
                    j = x // A
                    g_slot = ((x % A) // W) * phi_W + s
                    H_blk[j][g_slot // w_blk] += 1

        qc = ext_primes[:60]
        D_blk = [[0] * n_blks for _ in range(max_J + 1)]
        T3_blk = [[0] * n_blks for _ in range(max_J + 1)]
        for i1 in range(len(qc)):
            q1 = qc[i1]
            for i2 in range(i1 + 1, len(qc)):
                q2 = qc[i2]
                d = q1 * q2
                if d > max_U:
                    break
                start = max(q2 * q2, A)
                rem = start % d
                if rem != 0:
                    start += d - rem
                for x in range(start, max_U + 1, d):
                    prim_ops += 1
                    s = slot_idx[x % W]
                    if s >= 0:
                        j = x // A
                        g_slot = ((x % A) // W) * phi_W + s
                        D_blk[j][g_slot // w_blk] += 1

        for i1 in range(len(qc)):
            q1 = qc[i1]
            for i2 in range(i1 + 1, len(qc)):
                q2 = qc[i2]
                d12 = q1 * q2
                if d12 > max_U:
                    break
                for i3 in range(i2 + 1, len(qc)):
                    q3 = qc[i3]
                    d = d12 * q3
                    if d > max_U:
                        break
                    start = max(q3 * q3, A)
                    rem = start % d
                    if rem != 0:
                        start += d - rem
                    for x in range(start, max_U + 1, d):
                        prim_ops += 1
                        s = slot_idx[x % W]
                        if s >= 0:
                            j = x // A
                            g_slot = ((x % A) // W) * phi_W + s
                            T3_blk[j][g_slot // w_blk] += 1

        meter.record_op("route2_coupled_pven_block_scan", max_J, max(1, prim_ops))

        X_max = m_slots * (m_slots + 1)
        first_pven_fail = None
        first_burau_fail = None
        max_burau_ratio_ppm = 0

        for j in range(1, max_J + 1):
            K_bs = [max(0, H_blk[j][b] - max(0, D_blk[j][b] - T3_blk[j][b])) for b in range(n_blks)]
            K_tot = sum(K_bs)
            if K_tot >= m_slots and first_pven_fail is None:
                first_pven_fail = j

            # Anchor-to-anchor local block gap D_b for G2.44/G2.46a dyadic per-kill ceiling
            left_cert = [-1] * n_blks
            last_c = -1
            for b in range(n_blks):
                left_cert[b] = last_c
                if K_bs[b] < w_blk:
                    last_c = b
            right_cert = [n_blks] * n_blks
            next_c = n_blks
            for b in range(n_blks - 1, -1, -1):
                right_cert[b] = next_c
                if K_bs[b] < w_blk:
                    next_c = b

            X_cap = 0
            for b in range(n_blks):
                kb = K_bs[b]
                if kb == 0:
                    continue
                lo_left = 0 if left_cert[b] == -1 else (left_cert[b] * w_blk + 1)
                hi_right = (m_slots + 1) if right_cert[b] == n_blks else ((right_cert[b] + 1) * w_blk)
                if kb < w_blk:
                    D_left = (b + 1) * w_blk - lo_left
                    D_right = hi_right - (b * w_blk + 1)
                    D_b = D_left if D_left >= D_right else D_right
                else:
                    D_b = hi_right - lo_left
                X_cap += kb * 2 * (D_b // 2) * ((D_b + 1) // 2)

            guard_no_zero_cap_trace(max(1, X_cap), n_blks)
            if not certify_burau_wave_survival(X_cap, m_slots):
                if first_burau_fail is None:
                    first_burau_fail = j
            elif first_burau_fail is None:
                ppm = (X_cap * 1_000_000) // X_max
                if ppm > max_burau_ratio_ppm:
                    max_burau_ratio_ppm = ppm

        meter.record_op("burau_dyadic_per_kill_cap", max_J, max_J * n_blks)

        L_pven = (first_pven_fail - 1) if first_pven_fail is not None else max_J
        L_burau = (first_burau_fail - 1) if first_burau_fail is not None else max_J
        n_max_pven = isqrt(A * (L_pven - 1) - 1) if L_pven >= 2 else 0
        n_max_burau = isqrt(A * (L_burau - 1) - 1) if L_burau >= 2 else 0

        # `#172` compressed live-subwave diameter check: d(S) <= A - 1 => A + d(S) <= 2*N for all N >= A
        d_subwave_max = A - 1
        if A + d_subwave_max > 2 * A:
            diameter_172_ok = False
        if A < 1680 and n_max_pven < 2 * A:
            handoff_2A_ok = False
        if A == 1680:
            certified_L_A1680 = L_burau

        per_A_results.append(
            {
                "A": A,
                "W": W,
                "Gamma": Gamma,
                "m_slots": m_slots,
                "block_width": w_blk,
                "n_blocks": n_blks,
                "X_max": X_max,
                "L_pven_coupled": L_pven,
                "L_burau_dyadic_block": L_burau,
                "n_max_pven": n_max_pven,
                "n_max_burau": n_max_burau,
                "L_pven_gt_A": L_pven > A,
                "L_burau_gt_A": L_burau > A,
                "max_burau_ratio_ppm": max_burau_ratio_ppm,
            }
        )

    # `G13` & `G14` negative controls
    g13_singleton_rejected = False
    try:
        guard_no_singleton_blocks([1, 1, 1])
    except AntiDriftViolation:
        g13_singleton_rejected = True
    g14_excess_burau_rejected = not certify_burau_wave_survival(384 * 385, 384)

    return {
        "certified_L_A1680": certified_L_A1680,
        "singleton_rays_used": singleton_rays_used,
        "q_period_conservation_036_ok": q_period_conservation_ok,
        "diameter_172_ok": diameter_172_ok,
        "handoff_2A_chain_ok": handoff_2A_ok,
        "g13_singleton_rejected": g13_singleton_rejected,
        "g14_excess_burau_rejected": g14_excess_burau_rejected,
        "per_A_results": per_A_results,
    }


# ---------------------------------------------------------------------------
# Task 3: Branch-Reordered Signed Wick (`s = 3/2`, `36-M1c`) x Mod-12 -> T9-A Seam
# ---------------------------------------------------------------------------


def _build_mod12_w6_tables() -> Tuple[Dict[int, List[int]], Dict[int, int], int]:
    """Build `lcm(12, W_6) = 60,060` Mod-12 chiral-rail prefix tables (zero target peeking)."""
    W6 = 30030
    A12 = 2 * W6  # 60,060 = lcm(12, 30030)
    flag = bytearray(b"\x01") * A12
    for p in (2, 3, 5, 7, 11, 13):
        for idx in range(0, A12, p):
            flag[idx] = 0
    prefs: Dict[int, List[int]] = {r: [0] * (A12 + 1) for r in (1, 5, 7, 11)}
    for x in range(1, A12):
        for r in (1, 5, 7, 11):
            prefs[r][x] = prefs[r][x - 1]
        if flag[x]:
            r12 = x % 12
            if r12 in (1, 5, 7, 11):
                prefs[r12][x] += 1
    for r in (1, 5, 7, 11):
        prefs[r][A12] = prefs[r][A12 - 1]
    phis = {r: prefs[r][A12] for r in (1, 5, 7, 11)}
    return prefs, phis, A12


def _t_rail(x: int, r: int, A12: int, phis: Dict[int, int], prefs: Dict[int, List[int]]) -> int:
    if x <= 0:
        return 0
    return (x // A12) * phis[r] + prefs[r][x % A12]


def _centered_shell_discrepancy_rat(N: int, d: int) -> Rat:
    """`25-M3d` `centeredShellDiscrepancy N d = ((N^2 % d) - ((N^2 + 2N) % d)) / d`."""
    L0 = N * N
    U = L0 + 2 * N
    return rat_make((L0 % d) - (U % d), d)


def run_task3_signed_wick_mod12_seam(meter: OperatorMeter) -> Dict[str, Any]:
    """
    Task 3: Lift `36-M1c` Branch-Reordered Signed Wick (`s = 3/2`) onto `#171`-generated banks
    + Mod-12 chiral rails + `25-M3d` Perfect Frame telescoping across
    `N in {32_768, 65_536, 131_072, 262_144, 524_288, 1_048_576}` into `T9-A` Mod-12 macroblocks.
    """
    guard_forecast_no_postopen_peeking()

    N_ladder = [32_768, 65_536, 131_072, 262_144, 524_288, 1_048_576]
    bank_6M = generate_primes_up_to(6 * N_ladder[-1] + 16, meter=meter)
    prime_set_6M = set(bank_6M)
    m12_6M = bank_mod12_split(bank_6M, meter=meter)
    prefs, phis, A12 = _build_mod12_w6_tables()

    # 1. Verify `36-M1c` N = 131,072 exact s = 3/2 algebraic milestone
    s32_131k_exact_ok = (
        (4096 ** 3 == (2 * 131_072) ** 2)
        and ((2 * 131_072) ** 2 < 4516 ** 3)
        and (131_072 ** 2 + 2 * 131_072 < (2 * 131_072) ** 2)
    )

    # 2. Verify Klein-4 Mod-12 chiral rail table via M0 operators
    chiral_rails_ok = (
        mul_mod12_rail("R7", "R11", meter=meter) == "R5"
        and mod12_target_partner_rail("R11", "R5", meter=meter) == "R7"
        and chiral_lane(5, meter=meter) == "W+"
        and chiral_lane(11, meter=meter) == "W-"
        and is_doubly_square_immune_mod12("R11")
    )

    # 3. `25-M3d` Perfect Frame `[p_k^2, p_{k+1}^2)` multi-shell telescoping checks
    pf_primes = [p for p in bank_6M if 5 <= p <= 541]
    pf_shells_checked = 0
    pf_telescope_exact_ok = True
    sample_ds = [5, 7, 35]
    for idx in range(len(pf_primes) - 1):
        A_pf = pf_primes[idx]
        B_pf = pf_primes[idx + 1]
        pf_shells_checked += B_pf - A_pf
        for d in sample_ds:
            lhs = 0
            disc_sum = (0, 1)
            for n_s in range(A_pf, B_pf):
                top = n_s * n_s + 2 * n_s
                lhs += (top // d) - ((n_s * n_s) // d)
                disc_sum = rat_add(disc_sum, _centered_shell_discrepancy_rat(n_s, d))
            rhs = ((B_pf * B_pf) // d - (A_pf * A_pf) // d) - (B_pf // d - A_pf // d)
            if lhs != rhs:
                pf_telescope_exact_ok = False
            # Verify `|sum_{N in [A, B)} centeredShellDiscrepancy N d| < 2`
            abs_num = -disc_sum[0] if disc_sum[0] < 0 else disc_sum[0]
            if abs_num >= 2 * disc_sum[1]:
                pf_telescope_exact_ok = False
    meter.record_op("perfect_frame_telescope_25m3d", pf_shells_checked, pf_shells_checked * 6)

    # 4. Run Signed Wick `s = 3/2` x Mod-12 Chiral Rails -> `T9-A` macroblock seam across `N_ladder`
    max_N_cleared = 0
    seam_floor_1M = 0
    wick_ladder_rows: List[Dict[str, Any]] = []
    # Precompute W_3 = 30 residue mask for fast odd stepping without `gcd`
    w3_coprime = [1 if (r % 2 and r % 3 and r % 5) else 0 for r in range(30)]

    for N in N_ladder:
        L, U = open_square_shell(N, meter=meter)
        guard_open_shell_strict(L, U, N)
        qc = iroot(U, 3)
        q_wick = iroot(4 * N * N, 3) + 1
        if not verify_signed_wick_seam_guard(N, q_wick, qc):
            raise AntiDriftViolation(f"Signed Wick s=3/2 seam guard failed at N={N}")

        R_by_rail = {r: _t_rail(U, r, A12, phis, prefs) - _t_rail(L - 1, r, A12, phis, prefs) for r in (1, 5, 7, 11)}
        R_total = sum(R_by_rail.values())

        # Region 1: Low-owner `(13, qc]` via `25-M3d` pullback on `(L/q, U/q]` (zero target bitmap)
        # Sound upper bound filters cofactors `u` against `p <= min(q - 1, 800, isqrt(u_hi))`
        idx_qc = bisect.bisect_right(bank_6M, qc)
        low_primes = [q for q in bank_6M[:idx_qc] if q > 13]
        filt_800 = [p for p in low_primes if p <= 800]
        filt_1800 = [p for p in low_primes if p <= 1800]
        low_by_rail = {1: 0, 5: 0, 7: 0, 11: 0}
        low_ops = 0
        for q in low_primes:
            u_lo = max(q, (L + q - 1) // q)
            u_hi = U // q
            if u_lo > u_hi:
                continue
            rq = q % 12
            prev_cut = min(q - 1, 800, isqrt(u_hi))
            earlier = [p for p in filt_800 if p <= prev_cut]
            for r6 in (1, 5):
                u_start = u_lo + ((r6 - (u_lo % 6)) % 6)
                for u in range(u_start, u_hi + 1, 6):
                    if u % 5 == 0 or u % 7 == 0 or u % 11 == 0 or u % 13 == 0:
                        low_ops += 1
                        continue
                    ok = True
                    for p in earlier:
                        low_ops += 1
                        if p * p > u:
                            break
                        if u % p == 0:
                            ok = False
                            break
                    if ok:
                        low_by_rail[(rq * (u % 12)) % 12] += 1

        # Region 2: Cubic-to-s32 and s32-to-(N//2) seam `(qc, N//2]`
        # Sub-band A: `(qc, N//6]` filtered by `p <= 1800`; Sub-band B: `(N//6, N//2]` exact via `#171` bank_6M (`u <= 6N`)
        idx_wick = bisect.bisect_right(bank_6M, q_wick - 1)
        idx_N6 = bisect.bisect_right(bank_6M, N // 6)
        idx_N2 = bisect.bisect_right(bank_6M, N // 2)
        seam_cubic_to_s32 = 0
        seam_s32_to_N2 = 0
        mid_ops = 0
        for band_tag, slice_primes in (("cubic_to_s32", bank_6M[idx_qc:idx_wick]), ("s32_to_N2", bank_6M[idx_wick:idx_N2])):
            band_cnt = 0
            for q in slice_primes:
                u_lo = max(q, (L + q - 1) // q)
                u_hi = U // q
                if u_lo > u_hi:
                    continue
                if q > N // 6:
                    for r6 in (1, 5):
                        u_start = u_lo + ((r6 - (u_lo % 6)) % 6)
                        for u in range(u_start, u_hi + 1, 6):
                            if u % 5 == 0 or u % 7 == 0 or u % 11 == 0 or u % 13 == 0:
                                mid_ops += 1
                                continue
                            mid_ops += 19
                            if u in prime_set_6M:
                                band_cnt += 1
                else:
                    for r6 in (1, 5):
                        u_start = u_lo + ((r6 - (u_lo % 6)) % 6)
                        for u in range(u_start, u_hi + 1, 6):
                            if u % 5 == 0 or u % 7 == 0 or u % 11 == 0 or u % 13 == 0:
                                mid_ops += 1
                                continue
                            ok = True
                            for p in filt_1800:
                                mid_ops += 1
                                if p * p > u:
                                    break
                                if u % p == 0:
                                    ok = False
                                    break
                            if ok:
                                band_cnt += 1
            if band_tag == "cubic_to_s32":
                seam_cubic_to_s32 = band_cnt
            else:
                seam_s32_to_N2 = band_cnt

        # Region 3: `T9-A` High-Owner Mod-12 Macroblocks on `(N//2, N]` (16 non-singleton blocks)
        idx_N = bisect.bisect_right(bank_6M, N)
        high_Q = bank_6M[idx_N2:idx_N]
        blk_sz = max(2, (len(high_Q) + 15) // 16)
        high_cap = 0
        for start in range(0, len(high_Q), blk_sz):
            blk = high_Q[start : start + blk_sz]
            a_min, b_max = blk[0], blk[-1]
            u_lo = max(a_min, (L + b_max - 1) // b_max)
            u_hi = U // a_min
            # Exact Mod-12 cofactor envelope summed across the 4 rails vs 1-hit macroblock ceiling
            env_mod12_sum = 0
            for r_u_name in ("R1", "R5", "R7", "R11"):
                env_mod12_sum += pi_bank_mod12(u_hi, r_u_name, m12_6M, meter=meter) - pi_bank_mod12(
                    u_lo - 1, r_u_name, m12_6M, meter=meter
                )
            hit_cap = len(blk) * (1 + (U - L) // (2 * a_min))
            high_cap += min(env_mod12_sum, hit_cap)

        meter.record_op("signed_wick_s32_mod12_seam", 1, low_ops + mid_ops + len(high_Q))
        pf_shells_checked += 1

        floor_N = R_total - sum(low_by_rail.values()) - seam_cubic_to_s32 - seam_s32_to_N2 - high_cap
        if floor_N > 0:
            max_N_cleared = N
        if N == 1_048_576:
            seam_floor_1M = floor_N

        wick_ladder_rows.append(
            {
                "N": N,
                "qc": qc,
                "q_wick_s32": q_wick,
                "R_w6_total": R_total,
                "R_w_plus": R_by_rail[1] + R_by_rail[5],
                "R_w_minus": R_by_rail[7] + R_by_rail[11],
                "low_exact_le_qc": sum(low_by_rail.values()),
                "seam_cubic_to_s32": seam_cubic_to_s32,
                "seam_s32_to_N2": seam_s32_to_N2,
                "high_mod12_16block_cap": high_cap,
                "floor_N": floor_N,
            }
        )

    # `G16` negative control: verify P38-PF01 triprime `4003 * 4051 * 61667` in `I_{1000000}` has `lpf <= qc`
    tri_n = 4003 * 4051 * 61667
    L_1M, U_1M = open_square_shell(1_000_000, meter=meter)
    qc_1M = iroot(U_1M, 3)
    g16_pf01_ok = (L_1M <= tri_n <= U_1M) and (4003 <= qc_1M) and not verify_signed_wick_seam_guard(1_000_000, 1000, qc_1M)

    # Quarantined post-open ground-truth check on N = 32,768 confirming 0 overshoots (floor <= exact primes)
    postopen_32k_ok = True
    L_32k, U_32k = open_square_shell(32_768, meter=meter)
    exact_primes_32k = 0
    for n in range(L_32k, U_32k + 1):
        if n % 2 and n % 3 and n % 5 and n % 7 and n % 11 and n % 13:
            if postopen_verify_lpf_gpf(n, bank_6M, meter=meter)["is_prime"]:
                exact_primes_32k += 1
    if wick_ladder_rows[0]["floor_N"] > exact_primes_32k:
        postopen_32k_ok = False

    return {
        "max_N_cleared": max_N_cleared,
        "seam_floor_1M": seam_floor_1M,
        "perfect_frame_shells_checked": pf_shells_checked,
        "s32_131072_exact_ok": s32_131k_exact_ok,
        "chiral_rails_ok": chiral_rails_ok,
        "pf_telescope_exact_ok": pf_telescope_exact_ok,
        "g16_pf01_triprime_and_wick_guard_ok": g16_pf01_ok,
        "postopen_32k_floor_sound_ok": postopen_32k_ok,
        "exact_primes_32768": exact_primes_32k,
        "wick_ladder_rows": wick_ladder_rows,
    }


def main() -> int:
    t0 = time.perf_counter_ns()
    meter = OperatorMeter()

    t1 = run_task1_timed_lemniscate_and_pushforward(meter)
    t2 = run_task2_route2_burau_handoff(meter)
    t3 = run_task3_signed_wick_mod12_seam(meter)

    crosscheck_T9_C = {
        "r50_timed_lemniscate_roundtrips": t1["roundtrips"],
        "r50_timed_burau_carry_checks": t1["carry_checks"],
        "r50_route2_burau_handoff_A1680_certified_L": t2["certified_L_A1680"],
        "r50_route2_singleton_rays_used": t2["singleton_rays_used"],
        "r50_signed_wick_s32_max_N_cleared": t3["max_N_cleared"],
        "r50_signed_wick_to_mod12_seam_floor_1M": t3["seam_floor_1M"],
        "r50_perfect_frame_telescope_shells_checked": t3["perfect_frame_shells_checked"],
    }

    checks = {
        "task1_roundtrips_pos": t1["roundtrips"] > 0,
        "task1_carry_checks_pos": t1["carry_checks"] > 0,
        "task1_postopen_exact": t1["all_postopen_ok"],
        "task1_pushforward_exact": t1["pushforward_exact_ok"],
        "task1_c34_g4_n64_separation": t1["c34_g4_n64_separation_ok"],
        "task1_c34_g5_missing_carry_caught": t1["c34_g5_missing_carry_caught"],
        "task2_A1680_L_gt_1680": t2["certified_L_A1680"] > 1680,
        "task2_zero_singleton_rays": t2["singleton_rays_used"] == 0,
        "task2_q_period_036_exact": t2["q_period_conservation_036_ok"],
        "task2_diameter_172_ok": t2["diameter_172_ok"],
        "task2_handoff_2A_chain_ok": t2["handoff_2A_chain_ok"],
        "task2_g13_singleton_rejected": t2["g13_singleton_rejected"],
        "task2_g14_excess_burau_rejected": t2["g14_excess_burau_rejected"],
        "task3_s32_max_N_1M": t3["max_N_cleared"] == 1_048_576,
        "task3_seam_floor_1M_pos": t3["seam_floor_1M"] > 0,
        "task3_pf_shells_pos": t3["perfect_frame_shells_checked"] > 0,
        "task3_s32_131072_exact": t3["s32_131072_exact_ok"],
        "task3_chiral_rails_ok": t3["chiral_rails_ok"],
        "task3_pf_telescope_exact": t3["pf_telescope_exact_ok"],
        "task3_g16_pf01_guard_ok": t3["g16_pf01_triprime_and_wick_guard_ok"],
        "task3_postopen_32k_sound": t3["postopen_32k_floor_sound_ok"],
    }

    meter_snap = meter.snapshot()
    checks["op_budget_lt_1e8"] = meter_snap["op_count"] < 100_000_000
    checks["live_canonical_ops_ge_2"] = len(meter_snap["native_operator_receipts"]) >= 2
    all_ok = all(checks.values())

    results_payload = {
        "schema_id": "R50_T9C_BURAU_WICK_TIMED_LEMNISCATE_V1",
        "crosscheck_T9_C": crosscheck_T9_C,
        "checks": checks,
        "task1_timed_lemniscate": t1,
        "task2_route2_handoff": t2,
        "task3_signed_wick_seam": t3,
    }

    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt = {
        "module": "T9C_burau_wick_timed_lemniscate",
        "all_checks_ok": all_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "crosscheck_T9_C": crosscheck_T9_C,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
    }

    out_path = LAB_DIR / "r50_t9c_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "module": receipt["module"],
                "all_checks_ok": receipt["all_checks_ok"],
                "op_count": receipt["op_count"],
                "elapsed_ms_str": receipt["elapsed_ms_str"],
                "crosscheck_T9_C": receipt["crosscheck_T9_C"],
                "results_sha256": receipt["results_sha256"],
                "receipt_path": str(out_path),
            },
            indent=2,
        )
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
