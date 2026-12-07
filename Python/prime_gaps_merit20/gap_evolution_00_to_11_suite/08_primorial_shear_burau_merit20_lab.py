#!/usr/bin/env python3
"""
08_primorial_shear_burau_merit20_lab.py
=======================================
Exact-finite Primorial-Shear + Burau Timing-Chain Capacity + Stepback Ratchet
research harness for extending sweeps past Merit 18.87 (53#) toward Merit 20+.

Design invariants:
- Exact integer and Fraction arithmetic for all CRT, phase selection, Euler
  retention, and Burau capacity calculations (no 3-arg pow; explicit binary
  manual_mod_pow).
- math.log is strictly isolated in merit_radar_display() for external
  Prime Gap List (allgaps.sql) comparison only.
- Restartable JSONL checkpointing + chunked CSV/JSON audit logs.
- Multi-worker ray sweep sized for 12-thread Ryzen 5 3600 / 32 GiB RAM.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import multiprocessing as mp
import os
import time
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple


# =============================================================================
# 1. EXACT INTEGER ARITHMETIC (NO 3-ARG POW, EXACT ITERATIVE BEZOUT CRT)
# =============================================================================

def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Explicit binary modular exponentiation (strictly exact integer)."""
    if mod <= 0:
        raise ValueError("mod must be positive")
    if mod == 1:
        return 0
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def bezout_ext(a: int, b: int) -> Tuple[int, int, int]:
    """Iterative extended Euclidean algorithm: returns (g, x, y), a*x + b*y = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def mod_inv(a: int, m: int) -> int:
    g, x, _ = bezout_ext(a % m, m)
    if g != 1:
        raise ValueError(f"{a} is not invertible mod {m} (gcd={g})")
    return x % m


def crt_combine(congruences: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    """
    Exact pairwise-coprime CRT combiner.
    Input: sequence of (residue, modulus).
    Returns: (r0, M) with 0 <= r0 < M.
    """
    r_cur = 0
    m_cur = 1
    for r_i, m_i in congruences:
        r_i %= m_i
        g, inv_m, _ = bezout_ext(m_cur, m_i)
        if g != 1:
            raise ValueError(f"Non-coprime moduli in CRT: gcd({m_cur}, {m_i}) = {g}")
        step = ((r_i - r_cur) * inv_m) % m_i
        r_cur = r_cur + m_cur * step
        m_cur = m_cur * m_i
    return r_cur % m_cur, m_cur


def sieve_primes(limit: int) -> List[int]:
    """Exact deterministic Sieve of Eratosthenes up to limit."""
    if limit < 2:
        return []
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


# Deterministic small-base strong PRP + extended witness suite for 50-120 digit checks
PRP_BASES: Tuple[int, ...] = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71
)


def is_strong_prp(n: int, bases: Sequence[int] = PRP_BASES) -> bool:
    """Exact Miller-Rabin strong PRP using manual_mod_pow."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        if a >= n:
            continue
        x = manual_mod_pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def exact_bit_cost_weight(q: int, scale: int = 1_000_000) -> int:
    """
    Log-free exact integer cost weight for prime q using exact bit-length
    plus fractional linear interpolation inside [2^b, 2^(b+1)).
    Strictly rational/integer (zero math.log calls) for phase-selection scoring.
    """
    b = q.bit_length() - 1
    lo = 1 << b
    # Exact scaled rational: (b + (q - 2^b) / 2^b) * scale
    return b * scale + ((q - lo) * scale) // lo


def merit_radar_display(delta: int, p_start: int) -> float:
    """Isolated display-only Merit = delta / ln(p_start) for allgaps.sql radar."""
    return float(delta) / math.log(p_start)


# =============================================================================
# 2. 5UP CARRIER & BURAU TIMING-CHAIN PRECOMPUTATION
# =============================================================================

@dataclass
class PhaseLockRecord:
    prime: int
    residue_x_mod_p: int
    hits_killed: int
    remaining_after: int
    bit_cost_scaled: int
    efficiency_num: int
    efficiency_den: int
    role: str  # "anchor_zero" | "phase_unlocked" | "shear_core" | "shear_tail"


def ensure_endpoint_coprime_bounds(
    L: int, R: int, locked_primes: Sequence[int]
) -> Tuple[int, int]:
    """
    Ensure L and R are odd and coprime to every prime locked at residue 0.
    Moves L, R outward symmetrically in minimal steps of 2 if needed.
    """
    if L % 2 == 0:
        L += 1
    if R % 2 == 0:
        R += 1
    while any(L % p == 0 for p in locked_primes if p > 2):
        L += 2
    while any(R % p == 0 for p in locked_primes if p > 2):
        R += 2
    return L, R


def precompute_carrier_and_burau_space(
    anchor_max: int,
    drop_primes: Sequence[int],
    unlock_primes: Sequence[int],
    shear_max: int,
    L_init: int,
    R_init: int,
    precompute_path: Path,
) -> Dict[str, object]:
    """
    Stage 1: Precompute the rough coprime carrier R_{W_locked} on (-L, R),
    exact rational Euler retention, Mod-12 rail distribution, and Burau
    channel timing steps W_locked mod q.
    """
    all_primes = sieve_primes(max(anchor_max, shear_max))
    drop_set = set(drop_primes)
    unlock_set = set(unlock_primes)
    if drop_set & unlock_set:
        raise ValueError("drop_primes and unlock_primes must be disjoint")

    anchor_primes = [p for p in all_primes if p <= anchor_max]
    locked_zero_primes = [
        p for p in anchor_primes if p not in drop_set and p not in unlock_set
    ]
    if 2 not in locked_zero_primes:
        locked_zero_primes.insert(0, 2)

    L, R = ensure_endpoint_coprime_bounds(L_init, R_init, locked_zero_primes)
    delta = L + R

    W_locked = 1
    phi_W_locked = 1
    for p in locked_zero_primes:
        W_locked *= p
        phi_W_locked *= (p - 1)

    euler_retention = Fraction(phi_W_locked, W_locked)

    # Exact surviving odd interior offsets t in (-L, R) not divisible by locked_zero_primes
    # Note: since x === 0 (mod W_locked), x + t is divisible by p iff t === 0 (mod p).
    rough_offsets: List[int] = []
    mod12_rail_counts: Dict[int, int] = {1: 0, 5: 0, 7: 0, 11: 0, 0: 0}
    for t in range(-L + 2, R, 2):
        if math.gcd(abs(t), W_locked) == 1:
            rough_offsets.append(t)
            rail = t % 12
            if rail in mod12_rail_counts:
                mod12_rail_counts[rail] += 1
            else:
                mod12_rail_counts[0] += 1

    shear_candidates = sorted(
        list(unlock_set) + [p for p in all_primes if anchor_max < p <= shear_max]
    )

    # Burau channel step table: how W_locked advances phase mod q on each step k -> k + 1
    burau_steps = {str(q): (W_locked % q) for q in shear_candidates[:64]}

    payload = {
        "anchor_max": anchor_max,
        "drop_primes": sorted(drop_set),
        "unlock_primes": sorted(unlock_set),
        "locked_zero_primes": locked_zero_primes,
        "L": L,
        "R": R,
        "delta": delta,
        "W_locked_digits": len(str(W_locked)),
        "W_locked_bitlen": W_locked.bit_length(),
        "euler_retention_num": euler_retention.numerator,
        "euler_retention_den": euler_retention.denominator,
        "expected_rough_num": (delta * euler_retention).numerator,
        "expected_rough_den": (delta * euler_retention).denominator,
        "exact_rough_count": len(rough_offsets),
        "mod12_rail_counts": mod12_rail_counts,
        "shear_candidate_count": len(shear_candidates),
        "sample_burau_channel_steps": burau_steps,
    }
    precompute_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    return {
        "meta": payload,
        "locked_zero_primes": locked_zero_primes,
        "drop_primes": sorted(drop_set),
        "unlock_primes": sorted(unlock_set),
        "shear_candidates": shear_candidates,
        "L": L,
        "R": R,
        "delta": delta,
        "W_locked": W_locked,
        "euler_retention": euler_retention,
        "rough_offsets": rough_offsets,
    }


# =============================================================================
# 3. EXACT PHASE-SELECTOR + BIPARTITE-FLOOR COORDINATE DESCENT
# =============================================================================

def best_endpoint_safe_phase(
    q: int, uncovered: Set[int], L: int, R: int
) -> Tuple[int, List[int]]:
    """
    Find exact residue a = x mod q minimizing uncovered interior slots while
    strictly protecting endpoints -L and +R (a != L mod q and a != -R mod q).
    x + t === 0 (mod q) <==> a === (-t) mod q.
    """
    forbid_L = L % q
    forbid_R = (-R) % q
    buckets: Dict[int, List[int]] = {}
    for t in uncovered:
        a = (-t) % q
        if a == forbid_L or a == forbid_R:
            continue
        if a in buckets:
            buckets[a].append(t)
        else:
            buckets[a] = [t]

    if not buckets:
        # Pick smallest safe residue if q hits nothing currently uncovered
        for a in range(q):
            if a != forbid_L and a != forbid_R:
                return a, []
        return 0, []

    best_a = -1
    best_hits: List[int] = []
    # Deterministic tie-break: highest hit count, then smallest residue a
    for a, hits in buckets.items():
        if len(hits) > len(best_hits) or (len(hits) == len(best_hits) and a < best_a):
            best_a = a
            best_hits = hits
    return best_a, best_hits


def run_phase_selector_and_ratchet(
    space: Dict[str, object],
    min_hits_core: int = 2,
    max_tail_locks: int = 0,
    coord_descent_passes: int = 3,
) -> Dict[str, object]:
    """
    Stage 2:
    1) Greedy exact efficiency pass over unlocked small primes + medium shear primes
       requiring at least `min_hits_core` uncovered hits (blocks the singleton tax!).
    2) Coordinate-descent refinement passes: re-optimize each locked prime's phase
       given all other locked primes to tighten the bipartite floor.
    3) Optional bounded tail locks (`max_tail_locks`) if exact singleton sealing
       is requested.
    """
    L: int = space["L"]  # type: ignore[assignment]
    R: int = space["R"]  # type: ignore[assignment]
    locked_zero_primes: List[int] = space["locked_zero_primes"]  # type: ignore[assignment]
    unlock_set = set(space["unlock_primes"])  # type: ignore[arg-type]
    shear_candidates: List[int] = space["shear_candidates"]  # type: ignore[assignment]
    rough_offsets: List[int] = space["rough_offsets"]  # type: ignore[assignment]

    uncovered: Set[int] = set(rough_offsets)
    chosen_locks: List[Tuple[int, int, str]] = []  # (prime, residue, role)
    lock_records: List[PhaseLockRecord] = []

    # Step 2a: Always lock phase-unlocked small primes first (high density)
    for q in sorted(unlock_set):
        a_best, hits = best_endpoint_safe_phase(q, uncovered, L, R)
        for t in hits:
            uncovered.remove(t)
        cost = exact_bit_cost_weight(q)
        eff = Fraction(len(hits), cost)
        chosen_locks.append((q, a_best, "phase_unlocked"))
        lock_records.append(
            PhaseLockRecord(
                prime=q,
                residue_x_mod_p=a_best,
                hits_killed=len(hits),
                remaining_after=len(uncovered),
                bit_cost_scaled=cost,
                efficiency_num=eff.numerator,
                efficiency_den=eff.denominator,
                role="phase_unlocked",
            )
        )

    # Step 2b: Multi-hit core shear locks (strictly >= min_hits_core)
    remaining_pool = [q for q in shear_candidates if q not in unlock_set]
    used_primes: Set[int] = set(unlock_set)

    while uncovered:
        best_choice: Optional[Tuple[Fraction, int, int, int, List[int]]] = None
        for q in remaining_pool:
            if q in used_primes:
                continue
            a_best, hits = best_endpoint_safe_phase(q, uncovered, L, R)
            h = len(hits)
            if h < min_hits_core:
                continue
            cost = exact_bit_cost_weight(q)
            score = Fraction(h, cost)
            # Maximize exact rational hits/bit_cost, tie-break by more hits, smaller q
            if best_choice is None:
                best_choice = (score, h, -q, a_best, hits)
            else:
                if (score, h, -q) > (best_choice[0], best_choice[1], best_choice[2]):
                    best_choice = (score, h, -q, a_best, hits)

        if best_choice is None:
            break

        score, h, neg_q, a_best, hits = best_choice
        q = -neg_q
        used_primes.add(q)
        for t in hits:
            uncovered.remove(t)
        cost = exact_bit_cost_weight(q)
        chosen_locks.append((q, a_best, "shear_core"))
        lock_records.append(
            PhaseLockRecord(
                prime=q,
                residue_x_mod_p=a_best,
                hits_killed=h,
                remaining_after=len(uncovered),
                bit_cost_scaled=cost,
                efficiency_num=score.numerator,
                efficiency_den=score.denominator,
                role="shear_core",
            )
        )

    # Step 2c: Coordinate-descent phase refinement across all unlocked/shear primes
    # Recomputes exact hit coverage of each prime while holding others fixed.
    rough_set = set(rough_offsets)
    for _pass in range(coord_descent_passes):
        improved = False
        # Build coverage counts per offset
        cov_count: Dict[int, int] = {t: 0 for t in rough_offsets}
        for q, a_q, _role in chosen_locks:
            for t in rough_offsets:
                if (a_q + t) % q == 0:
                    cov_count[t] += 1

        for idx, (q, a_old, role) in enumerate(chosen_locks):
            # Temporarily remove q's hits
            for t in rough_offsets:
                if (a_old + t) % q == 0:
                    cov_count[t] -= 1
            currently_uncovered = {t for t, c in cov_count.items() if c == 0}
            a_new, new_hits = best_endpoint_safe_phase(q, currently_uncovered, L, R)
            old_hits = sum(1 for t in currently_uncovered if (a_old + t) % q == 0)
            if len(new_hits) > old_hits:
                chosen_locks[idx] = (q, a_new, role)
                a_active = a_new
                improved = True
            else:
                a_active = a_old
            for t in rough_offsets:
                if (a_active + t) % q == 0:
                    cov_count[t] += 1
        if not improved:
            break

    # Recompute exact surviving interior offsets after coordinate descent
    surviving = set(rough_set)
    for q, a_q, _role in chosen_locks:
        surviving = {t for t in surviving if (a_q + t) % q != 0}

    # Step 2d: Optional bounded tail sealing
    tail_used = 0
    for q in remaining_pool:
        if tail_used >= max_tail_locks or not surviving:
            break
        if q in used_primes:
            continue
        a_best, hits = best_endpoint_safe_phase(q, surviving, L, R)
        if hits:
            used_primes.add(q)
            for t in hits:
                surviving.remove(t)
            cost = exact_bit_cost_weight(q)
            eff = Fraction(len(hits), cost)
            chosen_locks.append((q, a_best, "shear_tail"))
            lock_records.append(
                PhaseLockRecord(
                    prime=q,
                    residue_x_mod_p=a_best,
                    hits_killed=len(hits),
                    remaining_after=len(surviving),
                    bit_cost_scaled=cost,
                    efficiency_num=eff.numerator,
                    efficiency_den=eff.denominator,
                    role="shear_tail",
                )
            )
            tail_used += 1

    # Assemble exact CRT base ray: x = k * M_CRT + r0
    congruences: List[Tuple[int, int]] = [(0, p) for p in locked_zero_primes]
    for q, a_q, _role in chosen_locks:
        congruences.append((a_q, q))

    r0, M_crt = crt_combine(congruences)

    # Exact verification assertion: neither endpoint is killed by any locked prime
    for a_p, p in congruences:
        assert (r0 - L) % p != 0, f"Endpoint -L violated mod {p}"
        assert (r0 + R) % p != 0, f"Endpoint +R violated mod {p}"

    # Verify exact interior coverage on r0
    unsealed_sorted = sorted(surviving)
    for t in rough_offsets:
        if t not in surviving:
            assert any((r0 + t) % p == 0 for _, p in congruences), (
                f"Internal audit mismatch at offset t={t}"
            )

    return {
        "r0": r0,
        "M_crt": M_crt,
        "M_crt_digits": len(str(M_crt)),
        "M_crt_bitlen": M_crt.bit_length(),
        "total_locked_primes": len(congruences),
        "shear_locks_count": len(chosen_locks),
        "unsealed_interior_offsets": unsealed_sorted,
        "unsealed_count": len(unsealed_sorted),
        "lock_records": [asdict(rec) for rec in lock_records],
    }


# =============================================================================
# 4. RESTARTABLE MULTI-WORKER RAY SWEEP & GAP CERTIFICATION
# =============================================================================

_WORKER_CTX: Dict[str, object] = {}


def _init_worker(
    r0: int,
    M_crt: int,
    L: int,
    R: int,
    unsealed_offsets: Tuple[int, ...],
    drop_primes: Tuple[int, ...],
    aux_primes: Tuple[int, ...],
) -> None:
    _WORKER_CTX["r0"] = r0
    _WORKER_CTX["M_crt"] = M_crt
    _WORKER_CTX["L"] = L
    _WORKER_CTX["R"] = R
    _WORKER_CTX["unsealed"] = unsealed_offsets
    _WORKER_CTX["drop"] = drop_primes
    _WORKER_CTX["aux"] = aux_primes


def _scan_k_chunk(args: Tuple[int, int]) -> Dict[str, object]:
    """
    Scan k in [k_start, k_end).
    Fast path:
    1) Check dropped primes & small auxiliary primes on left/right endpoints first.
    2) Strong PRP test on both endpoints (p1 = x - L, p2 = x + R).
    3) If both endpoints pass, check ALL unsealed interior offsets (strictly
       certifying that every interior slot is composite, OR recording true
       maximal sub-gaps if an interior prime splits the corridor).
    """
    k_start, k_end = args
    r0: int = _WORKER_CTX["r0"]  # type: ignore[assignment]
    M_crt: int = _WORKER_CTX["M_crt"]  # type: ignore[assignment]
    L: int = _WORKER_CTX["L"]  # type: ignore[assignment]
    R: int = _WORKER_CTX["R"]  # type: ignore[assignment]
    unsealed: Tuple[int, ...] = _WORKER_CTX["unsealed"]  # type: ignore[assignment]
    drop: Tuple[int, ...] = _WORKER_CTX["drop"]  # type: ignore[assignment]
    aux: Tuple[int, ...] = _WORKER_CTX["aux"]  # type: ignore[assignment]

    endpoint_filter = drop + aux
    dual_prp_hits = 0
    certified_hits: List[Dict[str, object]] = []

    for k in range(k_start, k_end):
        x = k * M_crt + r0
        p1 = x - L
        p2 = x + R
        if p1 <= 2:
            continue

        # Fast exact trial filter on endpoints
        bad = False
        for q in endpoint_filter:
            if p1 % q == 0 or p2 % q == 0:
                bad = True
                break
        if bad:
            continue

        if not is_strong_prp(p1):
            continue
        if not is_strong_prp(p2):
            continue

        dual_prp_hits += 1

        # Certify interior: check only unsealed offsets (all others are CRT-proven composite)
        interior_primes: List[int] = []
        for t in unsealed:
            cand = x + t
            # Dropped primes still eliminate many unsealed slots dynamically
            if any(cand % d == 0 for d in drop):
                continue
            if is_strong_prp(cand):
                interior_primes.append(t)

        # Compute exact realized maximal sub-gap inside [p1, p2]
        wall_offsets = [-L] + interior_primes + [R]
        best_gap = 0
        best_left_off = -L
        for i in range(len(wall_offsets) - 1):
            g = wall_offsets[i + 1] - wall_offsets[i]
            if g > best_gap:
                best_gap = g
                best_left_off = wall_offsets[i]

        p_real_start = x + best_left_off
        certified_hits.append(
            {
                "k": k,
                "p_start_str": str(p_real_start),
                "p_digits": len(str(p_real_start)),
                "realized_delta": best_gap,
                "target_delta": L + R,
                "interior_primes_count": len(interior_primes),
                "clean_full_corridor": len(interior_primes) == 0,
                "merit_display": round(merit_radar_display(best_gap, p_real_start), 6),
            }
        )

    return {
        "k_start": k_start,
        "k_end": k_end,
        "dual_prp_hits": dual_prp_hits,
        "hits": certified_hits,
    }


def load_last_checkpoint(ckpt_path: Path) -> int:
    if not ckpt_path.exists():
        return 1
    last_k = 1
    with ckpt_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            last_k = max(last_k, int(rec["k_end"]))
    return last_k


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Primorial-Shear & Burau Timing-Chain Merit 20+ Lab"
    )
    parser.add_argument("--outdir", type=Path, default=Path("prime_gaps_merit20"))
    parser.add_argument("--anchor-max", type=int, default=53, help="Primorial anchor P_k#")
    parser.add_argument(
        "--drop-primes",
        type=str,
        default="",
        help="Comma-separated primes dropped from CRT (e.g. '3,5,7,11' for 1155)",
    )
    parser.add_argument(
        "--unlock-primes",
        type=str,
        default="17,19,23",
        help="Comma-separated small primes kept in CRT but phase-unlocked off 0",
    )
    parser.add_argument("--shear-max", type=int, default=1200, help="Max medium shear prime")
    parser.add_argument("--L", type=int, default=1201, help="Left half-width (odd)")
    parser.add_argument("--R", type=int, default=1299, help="Right half-width (odd)")
    parser.add_argument("--min-hits-core", type=int, default=2, help="Min hits to avoid singleton tax")
    parser.add_argument("--max-tail-locks", type=int, default=0, help="Bounded tail locks")
    parser.add_argument("--k-chunks", type=int, default=20, help="Number of chunks to scan")
    parser.add_argument("--chunk-size", type=int, default=2500, help="k-values per chunk")
    parser.add_argument("--workers", type=int, default=min(10, os.cpu_count() or 4))
    args = parser.parse_args()

    pre_dir = args.outdir / "precompute"
    log_dir = args.outdir / "logs"
    ckpt_dir = args.outdir / "checkpoints"
    for d in (pre_dir, log_dir, ckpt_dir):
        d.mkdir(parents=True, exist_ok=True)

    drop_primes = [int(x) for x in args.drop_primes.split(",") if x.strip()]
    unlock_primes = [int(x) for x in args.unlock_primes.split(",") if x.strip()]

    t0 = time.monotonic()
    tag = f"p{args.anchor_max}_D{args.L + args.R}_drop{len(drop_primes)}_unl{len(unlock_primes)}"
    pre_path = pre_dir / f"carrier_{tag}.json"
    plan_path = log_dir / f"phase_plan_{tag}.json"
    csv_path = log_dir / f"certified_gaps_{tag}.csv"
    ckpt_path = ckpt_dir / f"ray_ckpt_{tag}.jsonl"

    space = precompute_carrier_and_burau_space(
        anchor_max=args.anchor_max,
        drop_primes=drop_primes,
        unlock_primes=unlock_primes,
        shear_max=args.shear_max,
        L_init=args.L,
        R_init=args.R,
        precompute_path=pre_path,
    )

    plan = run_phase_selector_and_ratchet(
        space=space,
        min_hits_core=args.min_hits_core,
        max_tail_locks=args.max_tail_locks,
        coord_descent_passes=3,
    )

    # Save exact phase-lock plan (without massive decimal r0/M_crt bloat in summary,
    # storing them as exact strings for full replay)
    plan_disk = dict(plan)
    plan_disk["r0_str"] = str(plan["r0"])
    plan_disk["M_crt_str"] = str(plan["M_crt"])
    del plan_disk["r0"]
    del plan_disk["M_crt"]
    plan_path.write_text(json.dumps(plan_disk, indent=2), encoding="utf-8")

    est_merit_k1 = merit_radar_display(space["delta"], plan["M_crt"] + plan["r0"])
    print(
        f"[PRECOMPUTE+SHEAR] anchor={args.anchor_max}# delta={space['delta']} "
        f"rough={len(space['rough_offsets'])} -> unsealed={plan['unsealed_count']} "
        f"locks={plan['total_locked_primes']} M_digits={plan['M_crt_digits']} "
        f"ceiling_merit(k=1)={est_merit_k1:.4f} ({time.monotonic()-t0:.2f}s)"
    )

    # Auxiliary fast-filter primes not already in CRT
    locked_set = set(space["locked_zero_primes"]) | {
        rec["prime"] for rec in plan["lock_records"]
    } | set(drop_primes)
    aux_primes = tuple(p for p in sieve_primes(5000) if p not in locked_set)[:128]

    k_begin = load_last_checkpoint(ckpt_path)
    chunks = [
        (k_begin + i * args.chunk_size, k_begin + (i + 1) * args.chunk_size)
        for i in range(args.k_chunks)
    ]

    csv_new = not csv_path.exists()
    best_merit = 0.0
    total_hits = 0

    with (
        mp.Pool(
            processes=args.workers,
            initializer=_init_worker,
            initargs=(
                plan["r0"],
                plan["M_crt"],
                space["L"],
                space["R"],
                tuple(plan["unsealed_interior_offsets"]),
                tuple(drop_primes),
                aux_primes,
            ),
        ) as pool,
        ckpt_path.open("a", encoding="utf-8") as ckpt_fh,
        csv_path.open("a", newline="", encoding="utf-8") as csv_fh,
    ):
        writer = csv.DictWriter(
            csv_fh,
            fieldnames=[
                "k",
                "p_digits",
                "realized_delta",
                "target_delta",
                "interior_primes_count",
                "clean_full_corridor",
                "merit_display",
                "p_start_str",
            ],
        )
        if csv_new:
            writer.writeheader()

        for res in pool.imap(_scan_k_chunk, chunks):
            ckpt_fh.write(
                json.dumps(
                    {
                        "k_start": res["k_start"],
                        "k_end": res["k_end"],
                        "dual_prp_hits": res["dual_prp_hits"],
                        "certified_count": len(res["hits"]),
                    }
                )
                + "\n"
            )
            ckpt_fh.flush()
            for hit in res["hits"]:
                writer.writerow(hit)
                total_hits += 1
                if hit["merit_display"] > best_merit:
                    best_merit = hit["merit_display"]
                    print(
                        f"  [NEW BEST] k={hit['k']} delta={hit['realized_delta']}/{hit['target_delta']} "
                        f"digits={hit['p_digits']} clean={hit['clean_full_corridor']} "
                        f"merit={hit['merit_display']:.6f}"
                    )
            csv_fh.flush()

    print(
        f"[DONE] scanned k=[{k_begin}, {chunks[-1][1]}) hits={total_hits} "
        f"best_merit={best_merit:.6f} elapsed={time.monotonic()-t0:.2f}s"
    )


if __name__ == "__main__":
    main()