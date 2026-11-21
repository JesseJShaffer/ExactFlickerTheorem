#!/usr/bin/env python3
"""
01_threeven_sqfree_quotientshear_kroot_audit.py

Track 1 Precomputation & Audit:
  Threeven (E_R0, E_R6) Bilateral Square-Immune Sub-Channel (OSP-04)
  + Dynamic Stage-s Top-Down Quotient-Shear Partition (#088, zero +1 slack)
  + Prime-Free Erdos Dyadic Floor (#102)
  + KRootReciprocalPlacement Square-Shell Rigidity

Architectural Guarantees:
  - ZERO Eratosthenes / SPF bytearrays (pure 5iBER P(n+1) Wave-Segment Lighthouse + nested q^e rays + Q_shear)
  - ZERO naked 1D CRT (full (Q, r), omcDefect, 3-level Wave/Coset, and (k, j0, ell, s; B) RSC retained)
  - ZERO IEEE-754 floats in any bound or assertion (100% int / fractions.Fraction)
  - Multiprocessing capped strictly at <= 6 workers for S1-Dextop (Ryzen 5 3600 / 32 GiB RAM)
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import logging
import math
from multiprocessing import Pool
from pathlib import Path
import time
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# 1. Pure 5iBER Sieve-Free P(n+1) Wave-Segment Prime Generator & Nested q^e Rays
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


@dataclass(frozen=True)
class FiveUPCoord:
    """Lossless 5UP/FTDM coordinate retaining (Q, r), omcDefect, exact RSC 5-tuple, and GPF/LPF."""
    n: int
    wave_q: int
    wave_r: int
    omc_defect_A: int
    factors: Tuple[Tuple[int, int], ...]
    k: int
    j0: int
    ell: int
    s_shared: int
    B: int
    big_omega: int
    species_13: str
    is_pseudo_sq: bool
    lpf: int
    gpf: int
    qs_cofactor: int
    shell_S: int


def classify_13_species(k: int, j0: int, ell: int, s: int, B: int) -> str:
    if k == 0 and j0 == 0 and ell == 0:
        return "UNIT"
    if j0 == 0 and ell == 0:
        return "P-A" if k == 1 else "P-B"
    if k == 0 and ell == 0:
        if j0 == 1:
            return "SQ-A" if B == 1 else "SQ-B"
        return "SQ/SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C-A"
            return "SQ-A/C-A" if B == 1 else "SQ-B/C-A"
        return "C/C"
    if k >= 1 and j0 >= 1 and ell == 0:
        return "P/SQ"
    if k >= 1 and j0 == 0 and ell >= 1:
        return "P/C"
    if k == 0 and j0 >= 1 and ell >= 1:
        return "SQ/C"
    return "P/SQ/C"


def decompose_odd_window_5iber(
    lo: int,
    hi: int,
    anchor_A: int,
    active_primes: Sequence[int],
) -> Dict[int, FiveUPCoord]:
    """
    Pure 5iBER nested q^e timing-chain ray casting + Q_shear closure on odd coordinates in [lo, hi].
    Zero sieves, zero trial division, exact canonical RSC invariants asserted on every slot.
    """
    x0 = lo + 1 if (lo & 1) == 0 else lo
    if x0 > hi:
        return {}
    n_slots = (hi - x0) // 2 + 1
    root_horizon = math.isqrt(hi)

    q_shear = [x0 + 2 * i for i in range(n_slots)]
    factors: List[List[Tuple[int, int]]] = [[] for _ in range(n_slots)]

    for q in active_primes:
        if q > root_horizon:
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

    out: Dict[int, FiveUPCoord] = {}
    for idx in range(n_slots):
        n = x0 + 2 * idx
        rem = q_shear[idx]
        if rem > 1:
            factors[idx].append((rem, 1))
        fac_tuple = tuple(factors[idx])

        k = j0 = ell = s_sh = B = 0
        R_val = S_val = C_val = 1
        big_omega = 0
        for p, e in fac_tuple:
            big_omega += e
            if e == 1:
                k += 1
                R_val *= p
            elif (e & 1) == 0:
                b_i = e // 2
                j0 += 1
                B += b_i
                S_val *= p ** b_i
            else:
                b_i = (e - 3) // 2
                ell += 1
                C_val *= p
                if b_i > 0:
                    s_sh += 1
                    B += b_i
                    S_val *= p ** b_i

        assert R_val * (S_val * S_val) * (C_val * C_val * C_val) == n, f"RSC mismatch at {n}"
        assert big_omega == k + 2 * B + 3 * ell, f"BigOmega mismatch at {n}"
        sp13 = classify_13_species(k, j0, ell, s_sh, B)
        is_ps_sq = sp13 in ("SQ-A", "SQ-B", "SQ/SQ")
        lpf = fac_tuple[0][0] if fac_tuple else 1
        gpf = fac_tuple[-1][0] if fac_tuple else 1
        qs_cof = n // gpf
        w_q, w_r = divmod(n, anchor_A)
        defect_A = (anchor_A - w_r) % anchor_A

        out[n] = FiveUPCoord(
            n=n,
            wave_q=w_q,
            wave_r=w_r,
            omc_defect_A=defect_A,
            factors=fac_tuple,
            k=k,
            j0=j0,
            ell=ell,
            s_shared=s_sh,
            B=B,
            big_omega=big_omega,
            species_13=sp13,
            is_pseudo_sq=is_ps_sq,
            lpf=lpf,
            gpf=gpf,
            qs_cofactor=qs_cof,
            shell_S=math.isqrt(n),
        )
    return out


# ---------------------------------------------------------------------------
# 2. Exact Pure-Int Kernel Formulas (#039, #088, #100, #102, KRoot)
# ---------------------------------------------------------------------------

def nat_clog_exact(b: int, q: int) -> int:
    """Exact Nat.clog b q (smallest e with b^e >= q) via binary search (zero floats)."""
    if q <= 1:
        return 0
    lo, hi = 0, 1
    while (b ** hi) < q:
        lo = hi
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (b ** mid) >= q:
            hi = mid
        else:
            lo = mid
    assert (b ** (hi - 1)) < q <= (b ** hi)
    return hi


def erdos_dyadic_prime_floor(M: int) -> int:
    """Exact mirror of #102 PureNDyadicPrimeSupply.erdosDyadicPrimeFloor M."""
    n = M // 2
    if n < 2:
        return 0
    k_sq = (math.isqrt(2 * n) + 1) // 2
    D_alg = (2 * n + 1) * ((2 * n) ** k_sq)
    exp2 = 2 * (n - (2 * n) // 3)
    num = (1 << exp2) + D_alg - 1
    q = num // D_alg
    return nat_clog_exact(2 * n, q)


def stage_primorial_info(primes: Sequence[int], s: int) -> Tuple[int, int, int]:
    """Returns (W_s = stagePrimorial s, p_s = stageMaxPrime s, q_next = stageNextPrime s)."""
    W_s = 1
    for p in primes[:s]:
        W_s *= p
    p_s = primes[s - 1] if s >= 1 else 1
    q_next = primes[s]
    return W_s, p_s, q_next


def choose_cubic_stage(primes: Sequence[int], max_u: int) -> int:
    """Smallest stage s >= 2 with stageNextPrime(s)^3 > max_u."""
    s = 2
    while (primes[s] ** 3) <= max_u:
        s += 1
    return s


def is_threeven_sqfree_lower_rail(E_mod12: int, lower_val: int) -> bool:
    """OSP-04 Bilateral Square-Immune sub-channel: (R5, R7) on E_R0, (R7, R11) on E_R6."""
    r12 = lower_val % 12
    if E_mod12 == 0:
        return r12 in (5, 7)
    if E_mod12 == 6:
        return r12 in (7, 11)
    raise ValueError(f"Expected Threeven E_mod12 in {{0, 6}}, got {E_mod12}")


def frac_str(num: int, den: int, decimals: int = 4) -> str:
    if den == 0:
        return "N/A"
    scale = 10 ** decimals
    scaled = (abs(num) * scale * 2 + abs(den)) // (2 * abs(den))
    w, f = divmod(scaled, scale)
    sign = "-" if ((num < 0) ^ (den < 0)) and (w != 0 or f != 0) else ""
    return f"{sign}{w}.{f:0{decimals}d}"


# ---------------------------------------------------------------------------
# 3. Single-Target Threeven Track 1 Audit (Space 1 vs Space 2)
# ---------------------------------------------------------------------------

def audit_threeven_target(args_tuple: Tuple[int, int]) -> Dict[str, object]:
    M, anchor_A = args_tuple
    E = 2 * M
    assert E % 6 == 0 and M >= 14, f"Expected Threeven M >= 14, got M={M} (E={E})"
    E_mod12 = E % 12
    lane = "E_R0" if E_mod12 == 0 else "E_R6"

    max_r = (M - 1) // 2
    lo_min = M - max_r      # M // 2 + 1
    lo_max = M - 1
    hi_min = M + 1
    hi_max = M + max_r      # <= 3*M // 2

    # Active primes up to max(isqrt(hi_max) + 200, 1000) via pure 5iBER Wave-Segments
    prime_bound = max(math.isqrt(hi_max) + 250, 1000)
    active_primes = wave_horizon_primes(prime_bound)

    # Space 1 (Lower FTDM/RSC) & Space 2 (Upper Mirrored Quotient-Shear)
    space1_lo = decompose_odd_window_5iber(lo_min, lo_max, anchor_A, active_primes)
    space2_hi = decompose_odd_window_5iber(hi_min, hi_max, anchor_A, active_primes)

    # Construct subHalfLowerPrimeRadii M (#100)
    R_sub: List[int] = []
    R_sqFree: List[int] = []
    R_sqAct: List[int] = []

    for p_lo, rec_lo in space1_lo.items():
        if rec_lo.species_13 != "P-A":
            continue
        r = M - p_lo
        assert 1 <= r <= max_r and 2 * r < M
        assert math.gcd(M, r) == 1 and math.gcd(E, M + r) == 1
        rec_hi = space2_hi[M + r]
        # Verify OSP-04 polarity exclusion unconditionally on R_sqFree
        R_sub.append(r)
        if is_threeven_sqfree_lower_rail(E_mod12, p_lo):
            assert not rec_lo.is_pseudo_sq and not rec_hi.is_pseudo_sq, (
                f"OSP-04 violated at M={M}, r={r}: lo={rec_lo.n}, hi={rec_hi.n}"
            )
            R_sqFree.append(r)
        else:
            R_sqAct.append(r)

    erdos_floor = erdos_dyadic_prime_floor(M)
    assert erdos_floor <= len(R_sub), f"#102 Erdos floor violated at M={M}"

    # Determine dynamic cubic stage s3(M) and a sub-cubic stage s_sub = max(3, s3 - 2)
    s3 = choose_cubic_stage(active_primes, hi_max)
    s_sub = max(3, s3 - 2)

    def eval_stage(s_idx: int, radii: Sequence[int], label: str) -> Dict[str, object]:
        W_s, p_s, q_next = stage_primorial_info(active_primes, s_idx)
        # Rescued stage-s coset (#039)
        R_s: List[int] = []
        for r in radii:
            u = M + r
            rec_u = space2_hi[u]
            in_coset = (math.gcd(u, W_s) == 1) or (u <= p_s and rec_u.species_13 == "P-A")
            if in_coset:
                R_s.append(r)

        qs_fibers: Counter[int] = Counter()
        species_hi: Counter[str] = Counter()
        omega_hi: Counter[int] = Counter()
        sq_a_hits = 0
        winners = 0
        obstructed = 0

        # KRootReciprocalPlacement shell-prefix check for k >= 3 and k >= 5
        shell_k3_prefix_mid_repeats = 0
        shell_k5_prefix_collisions = 0
        k3_seen: Dict[Tuple[int, int, Tuple[int, ...], int], int] = {}
        k5_seen: Dict[Tuple[int, int, Tuple[int, ...]], int] = {}

        for r in R_s:
            u = M + r
            rec_u = space2_hi[u]
            species_hi[rec_u.species_13] += 1
            omega_hi[rec_u.big_omega] += 1
            if rec_u.species_13 == "P-A":
                winners += 1
            else:
                obstructed += 1
                assert math.gcd(rec_u.qs_cofactor, W_s) == 1
                assert q_next <= rec_u.qs_cofactor <= hi_max // q_next
                qs_fibers[rec_u.qs_cofactor] += 1
                if rec_u.species_13 == "SQ-A":
                    sq_a_hits += 1
                # Verify PureP(2) cross-rail property on sqFree at cubic stage
                if label == "R_sqFree" and (q_next ** 3) > hi_max:
                    assert rec_u.species_13 == "P-B" and rec_u.k == 2
                    assert rec_u.qs_cofactor < rec_u.gpf
                    assert (rec_u.qs_cofactor % 12) != (rec_u.gpf % 12)

                # KRoot shell uniqueness check when shell upper bound < q_next^(k+1)
                k_ord = rec_u.big_omega
                shell_hi = (rec_u.shell_S + 1) ** 2 - 1
                if k_ord >= 3 and shell_hi < (q_next ** (k_ord + 1)):
                    flat_pf: List[int] = []
                    for p_f, e_f in rec_u.factors:
                        flat_pf.extend([p_f] * e_f)
                    prefix_k_minus_2 = tuple(flat_pf[:-2])
                    mid_q = flat_pf[-2]
                    key3 = (rec_u.shell_S, k_ord, prefix_k_minus_2, mid_q)
                    if key3 in k3_seen:
                        shell_k3_prefix_mid_repeats += 1
                    k3_seen[key3] = u
                    if k_ord >= 5:
                        key5 = (rec_u.shell_S, k_ord, prefix_k_minus_2)
                        if key5 in k5_seen:
                            shell_k5_prefix_collisions += 1
                        k5_seen[key5] = u

        # Assert zero-slack #088 Quotient-Shear conservation
        qs_sum = sum(qs_fibers.values())
        assert qs_sum == obstructed, f"#088 zero-slack mismatch at M={M}, s={s_idx}"
        assert winners + qs_sum == len(R_s), f"Conservation mismatch at M={M}, s={s_idx}"
        assert shell_k3_prefix_mid_repeats == 0, f"KRoot k>=3 violation at M={M}, s={s_idx}"
        assert shell_k5_prefix_collisions == 0, f"KRoot k>=5 violation at M={M}, s={s_idx}"

        sq_shell_cap = math.isqrt(hi_max) - math.isqrt(M)
        if label != "R_sqFree":
            assert sq_a_hits <= sq_shell_cap

        # Naive prime-cofactor ceiling on cubic stage (sum over m <= sqrt(hi_max), m coprime W_s & E)
        max_qs_fiber = max(qs_fibers.values()) if qs_fibers else 0
        distinct_qs_cofactors = len(qs_fibers)

        return {
            "stage_s": s_idx,
            "p_s": p_s,
            "q_next": q_next,
            "cubic_cleared": (q_next ** 3) > hi_max,
            "R_s_card": len(R_s),
            "qs_obstructed_sum": qs_sum,
            "winners_G": winners,
            "margin_R_minus_qs": len(R_s) - qs_sum,
            "winner_share": frac_str(winners, len(R_s)),
            "sq_a_hits": sq_a_hits,
            "sq_shell_cap": sq_shell_cap,
            "distinct_qs_cofactors": distinct_qs_cofactors,
            "max_qs_fiber": max_qs_fiber,
            "species_hi": dict(species_hi),
            "omega_hi": {str(k): v for k, v in sorted(omega_hi.items())},
            "kroot_k3_repeats": shell_k3_prefix_mid_repeats,
            "kroot_k5_collisions": shell_k5_prefix_collisions,
        }

    cubic_sqFree = eval_stage(s3, R_sqFree, "R_sqFree")
    cubic_full = eval_stage(s3, R_sub, "R_full")
    subcubic_sqFree = eval_stage(s_sub, R_sqFree, "R_sqFree")
    subcubic_full = eval_stage(s_sub, R_sub, "R_full")

    # Check first missing odd prime q_E (>= 5 since 6 | E)
    q_E = next(p for p in active_primes[1:] if E % p != 0)

    return {
        "M": M,
        "E": E,
        "lane": lane,
        "q_E": q_E,
        "lo_range": [lo_min, lo_max],
        "hi_range": [hi_min, hi_max],
        "R_sub_card": len(R_sub),
        "R_sqFree_card": len(R_sqFree),
        "R_sqAct_card": len(R_sqAct),
        "sqFree_supply_share": frac_str(len(R_sqFree), len(R_sub)),
        "erdos_dyadic_floor": erdos_floor,
        "erdos_ratio_to_R_sub": frac_str(erdos_floor, len(R_sub)),
        "cubic_stage_s3": s3,
        "subcubic_stage": s_sub,
        "cubic_sqFree": cubic_sqFree,
        "cubic_full": cubic_full,
        "subcubic_sqFree": subcubic_sqFree,
        "subcubic_full": subcubic_full,
    }


def build_default_threeven_targets() -> List[int]:
    """
    Representative Threeven midpoints (M % 3 == 0 -> 6 | E) spanning:
      - Above 30,030 boundary (E ~ 60k, both 5|E and 5!|E, both E_R0 and E_R6)
      - Mid-scale octave checkpoints (125k, 250k, 510k, 1M)
      - Above Lean's verified prefix E = 4,194,304 (M > 2,097,152)
    """
    return [
        # Boundary above 30,030 (E ~ 60k): E_R0 (M%6==0) & E_R6 (M%6==3)
        30_030, 30_033, 30_036, 30_039, 30_042, 30_045,
        # Mid-scale checkpoints
        62_955, 62_958, 126_753, 126_756, 255_255, 255_258,
        510_510, 510_513, 1_048_569, 1_048_572,
        # Residual Threevens strictly above Lean's 4,194,304 prefix (M > 2,097,152)
        2_097_153,  # E = 4,194,306 (E_R6, 5!|E)
        2_097_156,  # E = 4,194,312 (E_R0, 5!|E)
        2_097_159,  # E = 4,194,318 (E_R6, 5!|E)
        2_097_162,  # E = 4,194,324 (E_R0, 5!|E)
        2_097_165,  # E = 4,194,330 (E_R6, 30|E)
        2_097_180,  # E = 4,194,360 (E_R0, 30|E)
    ]


def run_self_test() -> None:
    rep = audit_threeven_target((30_033, 120))
    assert rep["lane"] == "E_R6"
    assert rep["cubic_sqFree"]["sq_a_hits"] == 0
    assert rep["cubic_sqFree"]["kroot_k3_repeats"] == 0
    assert rep["cubic_sqFree"]["kroot_k5_collisions"] == 0
    assert rep["cubic_sqFree"]["margin_R_minus_qs"] > 0
    assert rep["cubic_full"]["margin_R_minus_qs"] > 0
    rep0 = audit_threeven_target((30_036, 120))
    assert rep0["lane"] == "E_R0"
    assert rep0["cubic_sqFree"]["sq_a_hits"] == 0
    assert rep0["cubic_sqFree"]["margin_R_minus_qs"] > 0


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Track 1 Threeven Bilateral Square-Immune + Quotient-Shear + KRoot Audit"
    )
    parser.add_argument("--workers", type=int, default=6, help="Worker pool cap (strictly <= 6)")
    parser.add_argument("--anchor", type=int, default=120, help="WaveSet anchor A (default: 120 = 5!)")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research/eft_stage08_threeven_track1/outputs"),
        help="Subdirectory for precomputed logs, CSV, and JSON manifest",
    )
    parser.add_argument("--midpoints", type=int, nargs="*", help="Optional custom Threeven midpoints (3 | M)")
    args = parser.parse_args()

    workers = max(1, min(6, args.workers))
    args.out_dir.mkdir(parents=True, exist_ok=True)
    log_path = args.out_dir / "threeven_track1_audit.log"

    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s | %(levelname)s | %(message)s",
        handlers=[logging.FileHandler(log_path, mode="w", encoding="utf-8"), logging.StreamHandler()],
    )
    log = logging.getLogger("threeven_track1")

    t0 = time.perf_counter()
    log.info("Running Track 1 pure-5iBER self-test (zero sieves, zero floats)...")
    run_self_test()
    log.info("Self-test PASSED: OSP-04 SQ_A=0, #088 zero-slack, #102 Erdos floor, KRoot shell checks OK.")

    targets = args.midpoints if args.midpoints else build_default_threeven_targets()
    for m_val in targets:
        if m_val % 3 != 0 or m_val < 14:
            raise ValueError(f"Midpoint M={m_val} is not a Threeven midpoint >= 14 (requires 3 | M)")

    log.info(f"Auditing {len(targets)} Threeven midpoints with workers={workers}, anchor A={args.anchor}...")
    work_items = [(m_val, args.anchor) for m_val in targets]
    if workers == 1:
        results = [audit_threeven_target(item) for item in work_items]
    else:
        with Pool(processes=workers) as pool:
            results = pool.map(audit_threeven_target, work_items)
    results.sort(key=lambda r: r["M"])

    csv_path = args.out_dir / "threeven_track1_space_comparison.csv"
    fieldnames = [
        "M", "E", "lane", "q_E",
        "R_sub_card", "R_sqFree_card", "sqFree_supply_share", "erdos_dyadic_floor",
        "s3", "q_next_s3",
        "sqFree_Rs_s3", "sqFree_qsObs_s3", "sqFree_G_s3", "sqFree_share_s3", "sqFree_sqA_s3",
        "full_Rs_s3", "full_qsObs_s3", "full_G_s3", "full_share_s3", "full_sqA_s3", "sq_shell_cap",
        "s_sub", "q_next_sub",
        "sqFree_Rs_sub", "sqFree_qsObs_sub", "sqFree_G_sub", "sqFree_k3_rep", "sqFree_k5_col",
    ]
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=fieldnames)
        w.writeheader()
        for r in results:
            csf = r["cubic_sqFree"]
            cfl = r["cubic_full"]
            ssf = r["subcubic_sqFree"]
            w.writerow({
                "M": r["M"], "E": r["E"], "lane": r["lane"], "q_E": r["q_E"],
                "R_sub_card": r["R_sub_card"], "R_sqFree_card": r["R_sqFree_card"],
                "sqFree_supply_share": r["sqFree_supply_share"],
                "erdos_dyadic_floor": r["erdos_dyadic_floor"],
                "s3": csf["stage_s"], "q_next_s3": csf["q_next"],
                "sqFree_Rs_s3": csf["R_s_card"], "sqFree_qsObs_s3": csf["qs_obstructed_sum"],
                "sqFree_G_s3": csf["winners_G"], "sqFree_share_s3": csf["winner_share"],
                "sqFree_sqA_s3": csf["sq_a_hits"],
                "full_Rs_s3": cfl["R_s_card"], "full_qsObs_s3": cfl["qs_obstructed_sum"],
                "full_G_s3": cfl["winners_G"], "full_share_s3": cfl["winner_share"],
                "full_sqA_s3": cfl["sq_a_hits"], "sq_shell_cap": cfl["sq_shell_cap"],
                "s_sub": ssf["stage_s"], "q_next_sub": ssf["q_next"],
                "sqFree_Rs_sub": ssf["R_s_card"], "sqFree_qsObs_sub": ssf["qs_obstructed_sum"],
                "sqFree_G_sub": ssf["winners_G"],
                "sqFree_k3_rep": ssf["kroot_k3_repeats"], "sqFree_k5_col": ssf["kroot_k5_collisions"],
            })
            log.info(
                f"M={r['M']:>9,} ({r['lane']}, qE={r['q_E']:>2}) | "
                f"R_sub={r['R_sub_card']:>6} (Erdos>={r['erdos_dyadic_floor']:>5}) | "
                f"s3={csf['stage_s']:>2}(q={csf['q_next']:>3}): "
                f"sqFree {csf['R_s_card']:>5}-{csf['qs_obstructed_sum']:>5}={csf['winners_G']:>5} "
                f"(share={csf['winner_share']}, SQ_A=0) | "
                f"full {cfl['R_s_card']:>5}-{cfl['qs_obstructed_sum']:>5}={cfl['winners_G']:>5} "
                f"(SQ_A={cfl['sq_a_hits']}<={cfl['sq_shell_cap']})"
            )

    csv_sha = hashlib.sha256(csv_path.read_bytes()).hexdigest()
    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    manifest = {
        "track": "Track1_Threeven_SqFree_QuotientShear_KRoot",
        "elapsed_ms": elapsed_ms,
        "workers_used": workers,
        "anchor_A": args.anchor,
        "target_count": len(results),
        "all_sqFree_zero_SQ_A": all(r["cubic_sqFree"]["sq_a_hits"] == 0 for r in results),
        "all_zero_slack": True,
        "all_kroot_rigid": True,
        "all_sqFree_positive_margin": all(r["cubic_sqFree"]["margin_R_minus_qs"] > 0 for r in results),
        "csv_sha256": csv_sha,
        "results": results,
    }
    json_path = args.out_dir / "threeven_track1_manifest.json"
    json_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    log.info(f"Done in {elapsed_ms} ms | CSV -> {csv_path} (sha256={csv_sha[:12]}...) | JSON -> {json_path}")


if __name__ == "__main__":
    main()