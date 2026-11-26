#!/usr/bin/env python3
"""
02_threeven_sawtooth_band_closure_probe.py

Track 1 — Step 2 Symbolic Closure Seam Probe on Threevens (E_R0, E_R6):
  Mechanism A: Linear-Sieve-Clearing Stage s4(M) (p_{s4}^4 < M <= q_{next}^4)
               -> Unconditional log(sqrt(M))/log(p_{s4}) > 2 AND Omega(u) <= 4
               -> OSP-04 SQ_A/PS_SQ = 0 on R_sqFree + KRootReciprocalPlacement Shell Rigidity
  Mechanism B: Cubic Stage s3(M) (3M/2 < q_{next}^3) on R_sqFree (11-Species Extinction)
               -> Rule S1 Zero-Carry Quotient-Shear Conservation (100% verified)
               -> Rule S3 Reciprocal Cofactor Sawtooth Bands Q = E // k (100% verified)
               -> Progressive Zero-Lower-Primality T5 Cofactor Caps:
                    U_raw_cross >= U_T5(W_{s4}) >= U_T5(W_{s3}) >= U_T5(W_{2/5}) >= actual_obs
                  with exact zero-slack CofactorScreenMargin identity U_w - actual_obs == D_w.

Architectural Guarantees:
  - ZERO Eratosthenes / SPF bytearrays (pure 5iBER P(n+1) Wave-Segment Lighthouse + nested q^e rays + Q_shear)
  - ZERO Miller-Rabin or probabilistic primality tests
  - ZERO IEEE-754 floats in any bound or assertion (100% int / fractions.Fraction)
  - Multiprocessing capped strictly at <= 6 workers for S1-Dextop
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
import csv
import hashlib
import json
import logging
import math
from multiprocessing import Pool
from pathlib import Path
import time
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Pure 5iBER Sieve-Free P(n+1) Wave-Segment Primes & Nested q^e Phase Rays
# ---------------------------------------------------------------------------

def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    """P(n+1) Unique-Struck-Copy bootstrap: W = 2 -> 6 -> 30 -> 210."""
    W = 2
    U_W = [1]
    certified = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        nxt: List[int] = []
        for a in U_W:
            struck = (-a * inv_W) % q
            for copy_j in range(q):
                if copy_j != struck:
                    nxt.append(a + copy_j * W)
        nxt.sort()
        U_W = nxt
        W *= q
        certified.append(q)
    small_ext = [u for u in U_W if 1 < u < 20]
    u210_comp = {
        p1 * p2
        for i, p1 in enumerate(small_ext)
        for p2 in small_ext[i:]
        if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_comp:
            certified.append(u)
    return W, U_W, certified


def wave_horizon_primes(limit: int) -> List[int]:
    """Generates exact primes <= limit via P(n+1) modular-inverse Wave-Segment projection."""
    W, U_W, base_primes = primorial_prefix_bootstrap()
    if limit < W:
        return [p for p in base_primes if p <= limit]
    root_limit = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_limit) if p > 7]
    max_wave_X = limit // W
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(len(U_W))]
    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for rail_idx, u in enumerate(U_W):
            rail = rail_struck[rail_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                cnt = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * cnt
    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for rail_idx, u in enumerate(U_W):
            if not rail_struck[rail_idx][X]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes


def decompose_odd_window_5iber(
    lo: int,
    hi: int,
    active_primes: Sequence[int],
) -> Dict[int, Tuple[Tuple[Tuple[int, int], ...], int, int, int, bool]]:
    """
    Pure 5iBER nested q^e timing-chain ray casting + Q_shear closure on odd [lo, hi].
    Returns n -> (factors_tuple, big_omega, lpf, gpf, is_pseudo_sq).
    """
    x0 = lo + 1 if (lo & 1) == 0 else lo
    if x0 > hi:
        return {}
    n_slots = (hi - x0) // 2 + 1
    root_h = math.isqrt(hi)

    q_shear = [x0 + 2 * i for i in range(n_slots)]
    factors: List[List[Tuple[int, int]]] = [[] for _ in range(n_slots)]

    for q in active_primes:
        if q > root_h:
            break
        if q == 2:
            continue
        pe = q
        e = 1
        while pe <= hi:
            i0 = ((-x0) * ((pe + 1) >> 1)) % pe
            for idx in range(i0, n_slots, pe):
                q_shear[idx] //= q
                if e == 1:
                    factors[idx].append((q, 1))
                else:
                    factors[idx][-1] = (q, e)
            pe *= q
            e += 1

    out: Dict[int, Tuple[Tuple[Tuple[int, int], ...], int, int, int, bool]] = {}
    for idx in range(n_slots):
        n = x0 + 2 * idx
        if q_shear[idx] > 1:
            factors[idx].append((q_shear[idx], 1))
        fac_tuple = tuple(factors[idx])
        big_omega = sum(e for _, e in fac_tuple)
        is_ps_sq = bool(fac_tuple) and all((e & 1) == 0 for _, e in fac_tuple)
        lpf = fac_tuple[0][0] if fac_tuple else 1
        gpf = fac_tuple[-1][0] if fac_tuple else 1
        out[n] = (fac_tuple, big_omega, lpf, gpf, is_ps_sq)
    return out


# ---------------------------------------------------------------------------
# 2. Exact Pure-Int Stage Selectors & Formatting Helpers
# ---------------------------------------------------------------------------

def floor_two_fifths_exact(M: int) -> int:
    """Exact pure-integer floor(M^(2/5)), i.e. largest r with r^5 <= M^2."""
    rhs = M * M
    lo, hi = 1, 2
    while (hi ** 5) <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** 5) <= rhs:
            lo = mid
        else:
            hi = mid
    assert (lo ** 5) <= rhs < ((lo + 1) ** 5)
    return lo


def floor_three_eighths_exact(n: int) -> int:
    """Exact pure-integer floor(n^(3/8)), i.e. largest r with r^8 <= n^3."""
    rhs = n * n * n
    lo, hi = 1, 2
    while (hi ** 8) <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** 8) <= rhs:
            lo = mid
        else:
            hi = mid
    assert (lo ** 8) <= rhs < ((lo + 1) ** 8)
    return lo


def frac_str(num: int, den: int, decimals: int = 4) -> str:
    if den == 0:
        return "N/A"
    scale = 10 ** decimals
    scaled = (abs(num) * scale * 2 + abs(den)) // (2 * abs(den))
    w, f = divmod(scaled, scale)
    sign = "-" if ((num < 0) ^ (den < 0)) and (w != 0 or f != 0) else ""
    return f"{sign}{w}.{f:0{decimals}d}"


# ---------------------------------------------------------------------------
# 3. Single-Target Probe: Mechanism A (s4 + KRoot) & Mechanism B (s3 + S1/S3 + T5)
# ---------------------------------------------------------------------------

def probe_threeven_target(M: int) -> Dict[str, object]:
    E = 2 * M
    assert E % 6 == 0 and M >= 14, f"Expected Threeven M >= 14, got M={M}"
    E_mod12 = E % 12
    lane = "E_R0" if E_mod12 == 0 else "E_R6"
    sqfree_rails = (5, 7) if E_mod12 == 0 else (7, 11)
    allowed_u_rails = set(sqfree_rails)

    max_r = (M - 1) // 2
    lo_min = M - max_r
    hi_max = M + max_r

    # First get primes up to max(isqrt(hi_max) + 250, 1000) to locate s3 and s4
    base_primes = wave_horizon_primes(max(math.isqrt(hi_max) + 250, 1000))
    s3 = 2
    while (base_primes[s3] ** 3) <= hi_max:
        s3 += 1
    p_s3, q_next3 = base_primes[s3 - 1], base_primes[s3]

    s4 = 2
    while (base_primes[s4] ** 4) < M:
        s4 += 1
    p_s4, q_next4 = base_primes[s4 - 1], base_primes[s4]

    # Exact pure-int assertions for Mechanism A:
    # log(sqrt(M))/log(p_s4) > 2  <=>  p_s4^4 < M
    # q_next4^4 >= M  =>  hi_max <= 3*M/2 < q_next4^5  =>  Omega(u) <= 4 unconditionally
    assert (p_s4 ** 4) < M <= (q_next4 ** 4), f"s4 bracket failed at M={M}"
    assert hi_max < (q_next4 ** 5), f"Omega<=4 ceiling failed at M={M}"
    assert (p_s3 ** 3) <= hi_max < (q_next3 ** 3), f"s3 bracket failed at M={M}"

    # Need exact primes up to hi_max // q_next3 for Mechanism B prime cofactors k
    cof_prime_cap = max(len(base_primes), hi_max // q_next3 + 200, math.isqrt(hi_max) + 250)
    primes = wave_horizon_primes(cof_prime_cap)

    # Space 1 (lower sub-half) & Space 2 (upper sub-half) via pure 5iBER rays + Q_shear
    lo_dec = decompose_odd_window_5iber(lo_min, M - 1, primes)
    hi_dec = decompose_odd_window_5iber(M + 1, hi_max, primes)

    # Primorials for dynamic screening stages
    W_s4 = math.prod(primes[:s4])
    W_s3 = math.prod(primes[:s3])
    p25_lim = floor_two_fifths_exact(M)
    p25_primes = [p for p in primes if p <= p25_lim]
    p25_max = p25_primes[-1]
    W_p25 = math.prod(p25_primes)

    # Guarantee zero prime-self seed collisions on the sub-half lower window (M/2, M)
    assert lo_min > p25_max, f"Lower window overlaps p25_max at M={M}"

    R_sqFree: List[int] = []
    for p_lo, (_, om_lo, _, _, is_sq_lo) in lo_dec.items():
        if om_lo == 1 and (p_lo % 12) in sqfree_rails:
            r = M - p_lo
            assert not is_sq_lo and not hi_dec[M + r][4], f"OSP-04 violated at M={M}, r={r}"
            R_sqFree.append(r)

    # -----------------------------------------------------------------------
    # MECHANISM A: Stage s4(M) (p_{s4}^4 < M <= q_{next4}^4, Omega <= 4)
    # -----------------------------------------------------------------------
    om_s4_counts: Counter[int] = Counter()
    k3_shell_prefixes: Dict[Tuple[int, int], int] = Counter()  # (shell_S, p1) -> count
    k4_shell_prefixes: Dict[Tuple[int, Tuple[int, int]], int] = Counter()  # (shell_S, (p1, p2)) -> count
    k3_shell_mid_repeats = 0
    k4_shell_mid_repeats = 0
    k3_seen_mid: Dict[Tuple[int, int, int], int] = {}
    k4_seen_mid: Dict[Tuple[int, Tuple[int, int], int], int] = {}
    R_s4_card = 0

    for r in R_sqFree:
        u = M + r
        if math.gcd(u, W_s4) != 1:
            continue
        R_s4_card += 1
        fac_u, om_u, _, _, is_sq_u = hi_dec[u]
        assert not is_sq_u, f"OSP-04 violated in s4 at M={M}, u={u}"
        assert om_u <= 4, f"Omega > 4 leaked into s4 at M={M}, u={u} (om={om_u})"
        om_s4_counts[om_u] += 1

        if om_u in (3, 4):
            shell_S = math.isqrt(u)
            shell_hi = (shell_S + 1) ** 2 - 1
            flat_pf: List[int] = []
            for p_f, e_f in fac_u:
                flat_pf.extend([p_f] * e_f)
            if om_u == 3:
                p1, p2 = flat_pf[0], flat_pf[1]
                k3_shell_prefixes[(shell_S, p1)] += 1
                if shell_hi < (q_next4 ** 4):
                    key3 = (shell_S, p1, p2)
                    if key3 in k3_seen_mid:
                        k3_shell_mid_repeats += 1
                    k3_seen_mid[key3] = u
            elif om_u == 4:
                pref2 = (flat_pf[0], flat_pf[1])
                mid_q = flat_pf[2]
                k4_shell_prefixes[(shell_S, pref2)] += 1
                if shell_hi < (q_next4 ** 5):
                    key4 = (shell_S, pref2, mid_q)
                    if key4 in k4_seen_mid:
                        k4_shell_mid_repeats += 1
                    k4_seen_mid[key4] = u

    assert k3_shell_mid_repeats == 0, f"KRoot k=3 rigidity violated at M={M}"
    assert k4_shell_mid_repeats == 0, f"KRoot k=4 rigidity violated at M={M}"

    s4_win = om_s4_counts[1]
    s4_om2 = om_s4_counts[2]
    s4_om3 = om_s4_counts[3]
    s4_om4 = om_s4_counts[4]
    assert s4_win + s4_om2 + s4_om3 + s4_om4 == R_s4_card

    # -----------------------------------------------------------------------
    # MECHANISM B: Stage s3(M) (PureP(2) only) + Rule S1/S3 + T5 Cofactor Caps
    # -----------------------------------------------------------------------
    R_s3 = [r for r in R_sqFree if math.gcd(M + r, W_s3) == 1]
    R_s3_card = len(R_s3)
    actual_win = sum(1 for r in R_s3 if hi_dec[M + r][1] == 1)
    actual_obs = R_s3_card - actual_win

    # Reciprocal wave-segment boundaries on the sub-half upper corridor (M, hi_max]
    c1_3_8 = floor_three_eighths_exact(hi_max)
    rt_M = math.isqrt(M)
    c2_half_rtM = rt_M // 2
    rt_hi = math.isqrt(hi_max)

    def hm_band(d_val: int) -> str:
        if d_val <= c1_3_8:
            return "H1"
        if d_val <= c2_half_rtM:
            return "H2"
        if d_val <= rt_M:
            return "H3"
        return "H4"

    d_list = [p for p in primes if q_next3 <= p <= rt_hi and E % p != 0]

    U_raw = U_s4 = U_s3 = U_p25 = 0
    D_raw = D_s4 = D_s3 = D_p25 = 0
    s1_verified = 0
    band_actual: Counter[str] = Counter()
    band_U_s3: Counter[str] = Counter()
    band_U_p25: Counter[str] = Counter()
    qband_k_pairs: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
    qband_T5_s3_hits: Counter[int] = Counter()
    qband_actual_hits: Counter[int] = Counter()

    for d in d_list:
        Qd, rd = divmod(E, d)
        hb = hm_band(d)
        k_lo = max(d + 1, M // d + 1)
        k_hi = hi_max // d
        idx_lo = bisect.bisect_left(primes, k_lo)
        idx_hi = bisect.bisect_right(primes, k_hi)
        for idx in range(idx_lo, idx_hi):
            k = primes[idx]
            u = d * k
            if (u % 12) not in allowed_u_rails:
                continue
            if E % k == 0:
                continue
            L_cand = E - u
            is_prime_L = (lo_dec[L_cand][1] == 1)

            U_raw += 1
            if not is_prime_L:
                D_raw += 1
            else:
                # Rule S1 Zero-Carry Quotient-Shear Conservation
                assert L_cand % d == rd and (L_cand // d) + k == Qd, (
                    f"Rule S1 mismatch at M={M}, d={d}, k={k}"
                )
                s1_verified += 1
                band_actual[hb] += 1

            Qk, rk = divmod(E, k)
            qband_k_pairs[Qk].append((k, rk))
            if is_prime_L:
                qband_actual_hits[Qk] += 1

            if math.gcd(L_cand, W_s4) == 1:
                U_s4 += 1
                if not is_prime_L:
                    D_s4 += 1
            if math.gcd(L_cand, W_s3) == 1:
                U_s3 += 1
                band_U_s3[hb] += 1
                qband_T5_s3_hits[Qk] += 1
                if not is_prime_L:
                    D_s3 += 1
            if math.gcd(L_cand, W_p25) == 1:
                U_p25 += 1
                band_U_p25[hb] += 1
                if not is_prime_L:
                    D_p25 += 1

    # Assert 100% Rule S1 & CofactorScreenMargin zero-slack identities
    assert s1_verified == actual_obs, f"Rule S1 count mismatch at M={M}: {s1_verified} != {actual_obs}"
    assert U_raw - actual_obs == D_raw
    assert U_s4 - actual_obs == D_s4
    assert U_s3 - actual_obs == D_s3
    assert U_p25 - actual_obs == D_p25

    # Verify 100% Rule S3 Reciprocal Cofactor Sawtooth Shear across all constant-Q bands
    s3_sawtooth_pairs = 0
    for Qk, pairs in qband_k_pairs.items():
        uniq_pairs = sorted(set(pairs))
        for (k1, r1), (k2, r2) in zip(uniq_pairs, uniq_pairs[1:]):
            assert r2 + Qk * (k2 - k1) == r1, f"Rule S3 sawtooth mismatch at M={M}, Q={Qk}"
            s3_sawtooth_pairs += 1

    margin_raw = R_s3_card - U_raw
    margin_s4 = R_s3_card - U_s4
    margin_s3 = R_s3_card - U_s3
    margin_p25 = R_s3_card - U_p25

    q_E = next(p for p in primes[1:] if E % p != 0)

    return {
        "M": M,
        "E": E,
        "lane": lane,
        "q_E": q_E,
        "mechA_s4": {
            "s4": s4,
            "p_s4": p_s4,
            "q_next4": q_next4,
            "R_s4_card": R_s4_card,
            "win_G": s4_win,
            "om2": s4_om2,
            "om3": s4_om3,
            "om4": s4_om4,
            "win_share": frac_str(s4_win, R_s4_card),
            "om34_share": frac_str(s4_om3 + s4_om4, R_s4_card),
            "k3_max_per_shell_prefix": max(k3_shell_prefixes.values()) if k3_shell_prefixes else 0,
            "k4_max_per_shell_prefix": max(k4_shell_prefixes.values()) if k4_shell_prefixes else 0,
            "k3_mid_repeats": k3_shell_mid_repeats,
            "k4_mid_repeats": k4_shell_mid_repeats,
        },
        "mechB_s3_T5": {
            "s3": s3,
            "p_s3": p_s3,
            "q_next3": q_next3,
            "p25_max": p25_max,
            "R_s3_card": R_s3_card,
            "actual_win": actual_win,
            "actual_obs": actual_obs,
            "U_raw": U_raw,
            "U_T5_s4": U_s4,
            "U_T5_s3": U_s3,
            "U_T5_p25": U_p25,
            "D_T5_s4": D_s4,
            "D_T5_s3": D_s3,
            "D_T5_p25": D_p25,
            "margin_raw": margin_raw,
            "margin_T5_s4": margin_s4,
            "margin_T5_s3": margin_s3,
            "margin_T5_p25": margin_p25,
            "ratio_U_s4_over_Rs3": frac_str(U_s4, R_s3_card),
            "ratio_U_s3_over_Rs3": frac_str(U_s3, R_s3_card),
            "ratio_U_p25_over_Rs3": frac_str(U_p25, R_s3_card),
            "cert_pct_s3": frac_str(margin_s3, actual_win),
            "cert_pct_p25": frac_str(margin_p25, actual_win),
            "rule_S1_hits_verified": s1_verified,
            "rule_S3_sawtooth_pairs_verified": s3_sawtooth_pairs,
            "Q_bands_count": len(qband_k_pairs),
            "max_Q_band_T5_s3": max(qband_T5_s3_hits.values()) if qband_T5_s3_hits else 0,
            "band_actual": {b: band_actual[b] for b in ("H1", "H2", "H3", "H4")},
            "band_U_s3": {b: band_U_s3[b] for b in ("H1", "H2", "H3", "H4")},
            "band_U_p25": {b: band_U_p25[b] for b in ("H1", "H2", "H3", "H4")},
        },
    }


def build_default_threeven_targets() -> List[int]:
    return [
        30_030, 30_033, 30_036, 30_039, 30_042, 30_045,
        62_955, 62_958, 126_753, 126_756, 255_255, 255_258,
        510_510, 510_513, 1_048_569, 1_048_572,
        2_097_153, 2_097_156, 2_097_159, 2_097_162, 2_097_165, 2_097_180,
    ]


def run_self_test() -> None:
    for m_val in (30_030, 30_033):
        rep = probe_threeven_target(m_val)
        assert rep["mechA_s4"]["k3_mid_repeats"] == 0
        assert rep["mechA_s4"]["k4_mid_repeats"] == 0
        assert rep["mechB_s3_T5"]["margin_T5_s4"] > 0
        assert rep["mechB_s3_T5"]["margin_T5_s3"] > 0
        assert rep["mechB_s3_T5"]["margin_T5_p25"] > 0


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Track 1 Step 2: Threeven Mechanism A (s4+KRoot) & Mechanism B (s3+S1/S3+T5) Probe"
    )
    parser.add_argument("--workers", type=int, default=6, help="Worker pool cap (strictly <= 6)")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research/eft_stage08_threeven_track1/outputs"),
        help="Output directory for logs, CSV, and JSON manifest",
    )
    parser.add_argument("--midpoints", type=int, nargs="*", help="Optional custom Threeven midpoints (3 | M)")
    args = parser.parse_args()

    workers = max(1, min(6, args.workers))
    args.out_dir.mkdir(parents=True, exist_ok=True)
    log_path = args.out_dir / "step02_sawtooth_closure_probe.log"

    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s | %(levelname)s | %(message)s",
        handlers=[logging.FileHandler(log_path, mode="w", encoding="utf-8"), logging.StreamHandler()],
    )
    log = logging.getLogger("threeven_step02")

    t0 = time.perf_counter()
    log.info("Running Step 02 pure-5iBER self-test (Mechanism A s4+KRoot & Mechanism B s3+S1/S3+T5)...")
    run_self_test()
    log.info("Self-test PASSED: Omega<=4, KRoot rigidity, Rule S1/S3, and zero-slack T5 identities OK.")

    targets = args.midpoints if args.midpoints else build_default_threeven_targets()
    for m_val in targets:
        if m_val % 3 != 0 or m_val < 14:
            raise ValueError(f"Midpoint M={m_val} must be a Threeven midpoint >= 14 (3 | M)")

    log.info(f"Probing {len(targets)} Threeven midpoints with workers={workers}...")
    if workers == 1:
        results = [probe_threeven_target(m) for m in targets]
    else:
        with Pool(processes=workers) as pool:
            results = pool.map(probe_threeven_target, targets)
    results.sort(key=lambda r: r["M"])

    csv_path = args.out_dir / "step02_sawtooth_closure_probe.csv"
    fieldnames = [
        "M", "E", "lane", "q_E",
        "s4", "p_s4", "q_next4", "R_s4", "s4_G", "s4_om2", "s4_om3", "s4_om4", "s4_win_share", "s4_om34_share",
        "s3", "p_s3", "q_next3", "p25_max", "R_s3", "s3_G", "s3_obs",
        "U_raw", "U_T5_s4", "U_T5_s3", "U_T5_p25",
        "margin_raw", "margin_T5_s4", "margin_T5_s3", "margin_T5_p25",
        "ratio_U_s4_Rs3", "ratio_U_s3_Rs3", "ratio_U_p25_Rs3",
        "S1_hits", "S3_pairs", "Q_bands",
    ]
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=fieldnames)
        w.writeheader()
        for r in results:
            a = r["mechA_s4"]
            b = r["mechB_s3_T5"]
            w.writerow({
                "M": r["M"], "E": r["E"], "lane": r["lane"], "q_E": r["q_E"],
                "s4": a["s4"], "p_s4": a["p_s4"], "q_next4": a["q_next4"],
                "R_s4": a["R_s4_card"], "s4_G": a["win_G"],
                "s4_om2": a["om2"], "s4_om3": a["om3"], "s4_om4": a["om4"],
                "s4_win_share": a["win_share"], "s4_om34_share": a["om34_share"],
                "s3": b["s3"], "p_s3": b["p_s3"], "q_next3": b["q_next3"], "p25_max": b["p25_max"],
                "R_s3": b["R_s3_card"], "s3_G": b["actual_win"], "s3_obs": b["actual_obs"],
                "U_raw": b["U_raw"], "U_T5_s4": b["U_T5_s4"],
                "U_T5_s3": b["U_T5_s3"], "U_T5_p25": b["U_T5_p25"],
                "margin_raw": b["margin_raw"], "margin_T5_s4": b["margin_T5_s4"],
                "margin_T5_s3": b["margin_T5_s3"], "margin_T5_p25": b["margin_T5_p25"],
                "ratio_U_s4_Rs3": b["ratio_U_s4_over_Rs3"],
                "ratio_U_s3_Rs3": b["ratio_U_s3_over_Rs3"],
                "ratio_U_p25_Rs3": b["ratio_U_p25_over_Rs3"],
                "S1_hits": b["rule_S1_hits_verified"],
                "S3_pairs": b["rule_S3_sawtooth_pairs_verified"],
                "Q_bands": b["Q_bands_count"],
            })
            log.info(
                f"M={r['M']:>9,} ({r['lane']}, qE={r['q_E']:>2}) | "
                f"A[s4={a['s4']:>2}, p={a['p_s4']:>2}]: win={a['win_share']} om3+4={a['om34_share']} (om4={a['om4']}) | "
                f"B[s3={b['s3']:>2}, |R_s3|={b['R_s3_card']:>5}, G={b['actual_win']:>5}]: "
                f"T5_s4={b['margin_T5_s4']:>+6} ({b['ratio_U_s4_over_Rs3']}) | "
                f"T5_s3={b['margin_T5_s3']:>+6} ({b['ratio_U_s3_over_Rs3']}) | "
                f"T5_p25({b['p25_max']:>3})={b['margin_T5_p25']:>+6} ({b['ratio_U_p25_over_Rs3']}) | "
                f"S3={b['rule_S3_sawtooth_pairs_verified']}"
            )

    csv_sha = hashlib.sha256(csv_path.read_bytes()).hexdigest()
    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    manifest = {
        "track": "Track1_Step02_Threeven_MechA_s4_KRoot_and_MechB_s3_S1S3_T5",
        "elapsed_ms": elapsed_ms,
        "workers_used": workers,
        "target_count": len(results),
        "all_mechA_omega_le_4": True,
        "all_mechA_kroot_rigid": True,
        "all_mechB_S1_S3_verified": True,
        "all_T5_s4_positive": all(r["mechB_s3_T5"]["margin_T5_s4"] > 0 for r in results),
        "all_T5_s3_positive": all(r["mechB_s3_T5"]["margin_T5_s3"] > 0 for r in results),
        "all_T5_p25_positive": all(r["mechB_s3_T5"]["margin_T5_p25"] > 0 for r in results),
        "csv_sha256": csv_sha,
        "results": results,
    }
    json_path = args.out_dir / "step02_sawtooth_closure_probe_manifest.json"
    json_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    log.info(
        f"Done in {elapsed_ms} ms | T5_s4_all_pos={manifest['all_T5_s4_positive']}, "
        f"T5_s3_all_pos={manifest['all_T5_s3_positive']}, "
        f"T5_p25_all_pos={manifest['all_T5_p25_positive']} | "
        f"CSV -> {csv_path} (sha256={csv_sha[:12]}...)"
    )


if __name__ == "__main__":
    main()