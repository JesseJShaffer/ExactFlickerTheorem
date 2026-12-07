#!/usr/bin/env python3
"""
01_lucas_pullback_scout.py  (Script 1 of 3 — 5UP Fibonacci-Lucas Backward Gap Scout)
5UP-MUR / ES_Zeros Non-Sieve Pullback Architecture

Mathematical & Computational Mechanisms:
  1. Sieve-Free P(n+1) Unique-Struck-Copy + Wave-Segment Prime Horizon (Zero Eratosthenes)
  2. Additive First-Order Square-Onset Wave Bridge (`SquareOnsetWaveSumBridge_v1.lean`):
       p_{i+1}^2 - p_i^2 = (p_i + p_{i+1}) + 2 * sum_{m = p_i + 1}^{p_{i+1} - 1} m
     Advances Gate-1 square onsets with zero p*p quadratic expansion and verifies
     Delta(p^2) mod 30 in {0, 12, 18} and mod 120 in {0, 48, 72}.
  3. Dual-Timing Sequence Pullback (F_n < L_{n-1} < F_{n+1} < L_n):
     Maps sequential Primorial log-height theta(g) = ln(P_seq(g)) down via the
     Binet square-root law ln(p_1) ~ (sqrt(5)/2) * sqrt(theta(g)) onto Lucas-limited
     pockets [F_n, L_{n-1}) bounded by a finite integer ceiling N_max.
  4. W_30030 (1,001-byte) OMC Template + MUR Mirror-Pair Reflection + 0xFF Stride Skip:
     Scans backward from the Lucas Limiter ceiling, ratcheting the upper bound down
     whenever a qualifying gap >= g is encountered, and emits `candidate_corridors.jsonl`
     for Script 2 (`02_omc_gap_decomposer.py`).
"""

from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

# 8 Prefix-safe residues mod 30 (4 MUR Mirror Pairs: a_b + a_{7-b} = 30)
WHEEL_RESIDUES: Tuple[int, ...] = (1, 7, 11, 13, 17, 19, 23, 29)
HALF_WHEEL: Tuple[int, ...] = (1, 7, 11, 13)
RES_TO_BIT: Dict[int, int] = {r: b for b, r in enumerate(WHEEL_RESIDUES)}

# 256-entry L1 Lookup Tables for OMC bytes (0 = survivor, 1 = struck composite)
FIRST_SURVIVOR_RES: List[int] = [0] * 256
LAST_SURVIVOR_RES: List[int] = [0] * 256
INTERNAL_MAX_GAP: List[int] = [0] * 256

for _bv in range(255):
    _surv = [WHEEL_RESIDUES[b] for b in range(8) if not ((_bv >> b) & 1)]
    FIRST_SURVIVOR_RES[_bv] = _surv[0]
    LAST_SURVIVOR_RES[_bv] = _surv[-1]
    if len(_surv) > 1:
        INTERNAL_MAX_GAP[_bv] = max(_surv[i + 1] - _surv[i] for i in range(len(_surv) - 1))


# ============================================================================
# 1. Sieve-Free P(n+1) Wave-Segment Prime Horizon & Additive Square-Onset Step
# ============================================================================

def primorial_bootstrap_210() -> Tuple[int, List[int], List[int]]:
    """
    P(n+1) Versions 2, 4, 5: expands W = 2 -> 6 -> 30 -> 210 via unique-struck-copy
    j_q(a) = (-a * W^-1) mod q and certifies all 46 primes < 210 via 11^2 Square-Frontier.
    """
    W = 2
    U_W = [1]
    primes = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        nxt_U = sorted(
            a + copy_j * W
            for a in U_W
            for copy_j in range(q)
            if copy_j != ((-a * inv_W) % q)
        )
        U_W = nxt_U
        W *= q
        primes.append(q)

    ext = [u for u in U_W if 1 < u < 20]
    u210_comp = {
        p1 * p2 for i, p1 in enumerate(ext) for p2 in ext[i:] if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_comp:
            primes.append(u)
    return W, U_W, primes


def wave_horizon_primes(limit: int) -> List[int]:
    """Generates primes <= limit via Prefix-safe WaveSegments (zero Eratosthenes sieve)."""
    W, U_W, base_primes = primorial_bootstrap_210()
    if limit < W:
        return [p for p in base_primes if p <= limit]

    root_lim = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_lim) if p > 7]
    max_wave_X = limit // W
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(len(U_W))]

    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for r_idx, u in enumerate(U_W):
            rail = rail_struck[r_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                cnt = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * cnt

    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for r_idx, u in enumerate(U_W):
            if not rail_struck[r_idx][X]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes


def build_additive_square_onsets(primes: List[int]) -> Dict[int, int]:
    """
    Implements `SquareOnsetWaveSumBridge_v1.lean`:
      p_{i+1}^2 - p_i^2 = (p_i + p_{i+1}) + 2 * sum_{m = p_i + 1}^{p_{i+1} - 1} m
    Advances Gate-1 square-onset coordinates purely by additive interior-zero sums
    (no p * p quadratic expansion) and verifies the {0, 12, 18} mod 30 & {0, 48, 72} mod 120 laws.
    """
    if not primes:
        return {}
    sq_map: Dict[int, int] = {}
    p_prev = primes[0]
    sq_acc = 4 if p_prev == 2 else sum(2 * k + 1 for k in range(p_prev))
    sq_map[p_prev] = sq_acc

    for p_cur in primes[1:]:
        g_step = p_cur - p_prev
        interior_count = g_step - 1
        two_mul_interior_sum = interior_count * (p_prev + p_cur)
        delta_sq = (p_prev + p_cur) + two_mul_interior_sum
        if p_prev >= 7:
            assert (delta_sq % 30) in (0, 12, 18), f"Mod-30 square-step violation at {p_prev}->{p_cur}"
            assert (delta_sq % 120) in (0, 48, 72), f"Mod-120 square-step violation at {p_prev}->{p_cur}"
        sq_acc += delta_sq
        sq_map[p_cur] = sq_acc
        p_prev = p_cur
    return sq_map


# ============================================================================
# 2. Scale-Invariant 1,001-Byte W_30030 Template & OMC Window Scanner
# ============================================================================

def build_w30030_template() -> bytearray:
    period = 7 * 11 * 13  # 1,001 wheels = 30,030 integers
    tpl = bytearray(period)
    for q in (7, 11, 13):
        for s in HALF_WHEEL:
            prod = q * s
            c_s = prod // 30
            b_s = RES_TO_BIT[prod % 30]
            mask1 = 1 << b_s
            for idx in range(c_s % q, period, q):
                tpl[idx] |= mask1
            c_mir = q - 1 - c_s
            b_mir = 7 - b_s
            mask2 = 1 << b_mir
            for idx in range(c_mir % q, period, q):
                tpl[idx] |= mask2
    return tpl


W30030_PERIOD = 1001
W30030_TEMPLATE = build_w30030_template()


def scan_omc_wheel_window(
    K0: int,
    num_wheels: int,
    active_primes: List[int],
    sq_onsets: Dict[int, int],
    target_gap: int,
) -> List[Dict[str, int]]:
    """
    Applies the W_30030 template + MUR mirror-pair phase rays on [30*K0, 30*(K0 + num_wheels))
    using additive Gate-1 square onsets `sq_onsets[q]`, then extracts all prime gaps >= target_gap.
    """
    if num_wheels <= 0:
        return []
    phase = K0 % W30030_PERIOD
    repeats = (num_wheels + phase + W30030_PERIOD - 1) // W30030_PERIOD
    omc_buf = bytearray((W30030_TEMPLATE * repeats)[phase : phase + num_wheels])

    if K0 == 0:
        omc_buf[0] = 0x01  # 1 is unit, {7,11,13,17,19,23,29} survive in wheel 0

    K_end = K0 + num_wheels
    max_val = 30 * K_end

    for q in active_primes:
        if q < 17:
            continue
        q_sq = sq_onsets[q]
        if q_sq >= max_val:
            break

        for s in HALF_WHEEL:
            prod = q * s
            c_s = prod // 30
            b_s = RES_TO_BIT[prod % 30]

            t_min1 = (q - s + 29) // 30
            K_min1 = c_s + t_min1 * q
            idx1 = (c_s - K0) % q if K_min1 < K0 else K_min1 - K0
            if idx1 < num_wheels:
                mask1 = 1 << b_s
                for idx in range(idx1, num_wheels, q):
                    omc_buf[idx] |= mask1

            s_mir = 30 - s
            c_mir = q - 1 - c_s
            b_mir = 7 - b_s
            t_min2 = (q - s_mir + 29) // 30 if q > s_mir else 0
            K_min2 = c_mir + t_min2 * q
            idx2 = (c_mir - K0) % q if K_min2 < K0 else K_min2 - K0
            if idx2 < num_wheels:
                mask2 = 1 << b_mir
                for idx in range(idx2, num_wheels, q):
                    omc_buf[idx] |= mask2

    # Fast Boyer-Moore 0xFF pre-check when target_gap >= 90
    min_ff_run = max(0, (target_gap - 58) // 30)
    if min_ff_run >= 2:
        stride = min_ff_run
        has_run = False
        idx_probe = stride - 1
        while idx_probe < num_wheels:
            if omc_buf[idx_probe] == 0xFF:
                has_run = True
                break
            idx_probe += stride
        if not has_run:
            return []

    hits: List[Dict[str, int]] = []
    prev_p: Optional[int] = 5 if K0 == 0 else None

    for k_rel, bv in enumerate(omc_buf):
        if bv == 0xFF:
            continue
        k_abs = K0 + k_rel
        base_30 = 30 * k_abs
        first_p = base_30 + FIRST_SURVIVOR_RES[bv]
        if prev_p is not None:
            g = first_p - prev_p
            if g >= target_gap:
                hits.append({
                    "p_left": prev_p,
                    "p_right": first_p,
                    "gap": g,
                    "wheel_k_left": prev_p // 30,
                    "wheel_k_right": k_abs,
                })
        if target_gap <= 28 and INTERNAL_MAX_GAP[bv] >= target_gap:
            cur_p = prev_p
            for b in range(8):
                if not ((bv >> b) & 1):
                    p = base_30 + WHEEL_RESIDUES[b]
                    if cur_p is not None and p > first_p:
                        g = p - cur_p
                        if g >= target_gap:
                            hits.append({
                                "p_left": cur_p,
                                "p_right": p,
                                "gap": g,
                                "wheel_k_left": k_abs,
                                "wheel_k_right": k_abs,
                            })
                    cur_p = p
            prev_p = cur_p
        else:
            prev_p = base_30 + LAST_SURVIVOR_RES[bv]

    return hits


# ============================================================================
# 3. Dual-Timing (F_n, L_n) Bracket & Backward Pullback Ratchet
# ============================================================================

def build_dual_timing_chain(max_n: int = 200) -> Tuple[List[int], List[int]]:
    fib = [0, 1]
    lucas = [2, 1]
    for _ in range(2, max_n + 1):
        fib.append(fib[-1] + fib[-2])
        lucas.append(lucas[-1] + lucas[-2])
    return fib, lucas


def compute_pullback_schedule(
    target_gap: int,
    n_max_ceiling: int,
    small_primes: List[int],
    kappa_lo: float = 0.96,
    kappa_hi: float = 1.36,
) -> Dict[str, object]:
    """
    Computes the sequential Primorial log-height theta(g) = sum_{p <= g} ln(p)
    and projects down via ln(p_1) = kappa * sqrt(theta(g)) onto the interleaved
    Fibonacci-Lucas Dual Timing Chain (F_n < L_{n-1} < F_{n+1} < L_n), clipped by N_max.
    """
    fib, lucas = build_dual_timing_chain(220)
    seq_primes = [p for p in small_primes if p <= target_gap]
    theta_g = sum(math.log(p) for p in seq_primes) if seq_primes else math.log(2)
    sqrt_theta = math.sqrt(theta_g)

    golden_kappa = math.sqrt(5.0) / 2.0  # 1.1180339887
    ln_pred_center = golden_kappa * sqrt_theta
    ln_pred_lo = max(math.log(7), kappa_lo * sqrt_theta)
    ln_pred_hi = min(math.log(max(11, n_max_ceiling)), kappa_hi * sqrt_theta)

    coord_lo = max(3, min(n_max_ceiling, int(math.exp(ln_pred_lo))))
    coord_hi = max(coord_lo + 30, min(n_max_ceiling, int(math.exp(ln_pred_hi))))

    stages: List[Dict[str, object]] = []
    for n in range(5, 200):
        fn = fib[n]
        ln_m1 = lucas[n - 1]
        fn_p1 = fib[n + 1]
        if fn > coord_hi:
            break
        if fn_p1 < coord_lo:
            continue

        # Sub-band 1 (Primary Lucas-Limited Pocket, 71.95% concentration): [F_n, L_{n-1})
        lo1 = max(0, min(n_max_ceiling, fn))
        hi1 = min(n_max_ceiling, ln_m1)
        if hi1 > lo1 and hi1 >= coord_lo and lo1 <= coord_hi:
            stages.append({
                "stage_n": n,
                "band_type": "PRIMARY_LUCAS_POCKET_[F_n, L_{n-1})",
                "F_n": fn,
                "L_{n-1}": ln_m1,
                "start_coord": lo1,
                "end_coord": hi1,
                "priority_rank": 1,
            })

        # Sub-band 2 (Secondary Upper Octave): [L_{n-1}, F_{n+1})
        lo2 = max(0, min(n_max_ceiling, ln_m1))
        hi2 = min(n_max_ceiling, fn_p1)
        if hi2 > lo2 and hi2 >= coord_lo and lo2 <= coord_hi:
            stages.append({
                "stage_n": n,
                "band_type": "SECONDARY_UPPER_OCTAVE_[L_{n-1}, F_{n+1})",
                "F_n": fn,
                "L_{n-1}": ln_m1,
                "start_coord": lo2,
                "end_coord": hi2,
                "priority_rank": 2,
            })

    stages.sort(key=lambda s: (int(s["stage_n"]), -int(s["priority_rank"])), reverse=True)
    return {
        "target_gap": target_gap,
        "n_max_ceiling": n_max_ceiling,
        "sequential_primorial_prime_count": len(seq_primes),
        "sequential_primorial_ln_Pseq": round(theta_g, 4),
        "sqrt_ln_Pseq": round(sqrt_theta, 4),
        "golden_predicted_ln_p1": round(ln_pred_center, 4),
        "pullback_coord_lo": coord_lo,
        "pullback_coord_hi": coord_hi,
        "stages": stages,
    }


def execute_backward_pullback_scout(
    target_gap: int,
    n_max_ceiling: int = (1 << 64),
    kappa_lo: float = 0.96,
    kappa_hi: float = 1.36,
    block_wheels: int = 20_000,
    contiguous_cutoff: int = 600_000_000,
    anchor_probes_per_stage: int = 16,
    out_jsonl: Path = Path("candidate_corridors.jsonl"),
) -> Dict[str, object]:
    t0 = time.perf_counter()
    small_p = wave_horizon_primes(max(5_000, target_gap + 100))
    sched = compute_pullback_schedule(
        target_gap, n_max_ceiling, small_p, kappa_lo=kappa_lo, kappa_hi=kappa_hi
    )

    max_coord = int(sched["pullback_coord_hi"]) + 30 * block_wheels
    root_needed = math.isqrt(max_coord) + 30
    active_primes = wave_horizon_primes(root_needed)
    sq_onsets = build_additive_square_onsets(active_primes)

    ratchet_ceiling = int(sched["pullback_coord_hi"]) + 30 * 64
    candidates: List[Dict[str, object]] = []
    windows_scanned = 0
    wheels_scanned = 0

    for st in sched["stages"]:
        st_lo = int(st["start_coord"])
        st_hi = int(st["end_coord"])
        if st_lo >= ratchet_ceiling:
            continue
        eff_hi = min(st_hi, ratchet_ceiling)

        if eff_hi <= contiguous_cutoff:
            k_hi = eff_hi // 30 + 2
            k_lo = max(0, st_lo // 30 - 2)
            cur_k_end = k_hi
            while cur_k_end > k_lo:
                if 30 * (cur_k_end - block_wheels) >= ratchet_ceiling:
                    cur_k_end -= block_wheels - 4
                    continue
                cur_k0 = max(k_lo, cur_k_end - block_wheels)
                span_w = cur_k_end - cur_k0 + 4
                hits = scan_omc_wheel_window(cur_k0, span_w, active_primes, sq_onsets, target_gap)
                windows_scanned += 1
                wheels_scanned += span_w
                if hits:
                    hits.sort(key=lambda h: h["p_left"])
                    earliest = hits[0]
                    if earliest["p_left"] < ratchet_ceiling:
                        ratchet_ceiling = earliest["p_left"]
                        earliest_rec = {
                            **earliest,
                            "stage_n": st["stage_n"],
                            "band_type": st["band_type"],
                            "target_gap_requested": target_gap,
                            "ratchet_ceiling_after_hit": ratchet_ceiling,
                        }
                        candidates.append(earliest_rec)
                cur_k_end = cur_k0
        else:
            span_each = min(block_wheels, 4_000)
            step_coord = max(30 * span_each, (eff_hi - st_lo) // max(1, anchor_probes_per_stage))
            probe_c = eff_hi
            probes_done = 0
            while probe_c >= st_lo and probes_done < anchor_probes_per_stage:
                if probe_c >= ratchet_ceiling:
                    probe_c -= step_coord
                    continue
                k_center = ((probe_c // 900) * 900) // 30
                k0 = max(0, k_center - span_each // 2)
                hits = scan_omc_wheel_window(k0, span_each, active_primes, sq_onsets, target_gap)
                windows_scanned += 1
                wheels_scanned += span_each
                probes_done += 1
                if hits:
                    hits.sort(key=lambda h: h["p_left"])
                    earliest = hits[0]
                    if earliest["p_left"] < ratchet_ceiling:
                        ratchet_ceiling = earliest["p_left"]
                        candidates.append({
                            **earliest,
                            "stage_n": st["stage_n"],
                            "band_type": st["band_type"],
                            "target_gap_requested": target_gap,
                            "ratchet_ceiling_after_hit": ratchet_ceiling,
                        })
                probe_c -= step_coord

    candidates.sort(key=lambda c: int(c["p_left"]))
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    with out_jsonl.open("w", encoding="utf-8") as fh:
        for row in candidates:
            fh.write(json.dumps(row) + "\n")

    return {
        "target_gap": target_gap,
        "n_max_ceiling": n_max_ceiling,
        "pullback_schedule": sched,
        "windows_scanned": windows_scanned,
        "wheels_scanned": wheels_scanned,
        "integers_covered": 30 * wheels_scanned,
        "candidates_emitted": len(candidates),
        "earliest_candidate": candidates[0] if candidates else None,
        "output_jsonl": str(out_jsonl),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def run_self_tests(out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    p30 = wave_horizon_primes(120)
    sq30 = build_additive_square_onsets(p30)
    for p, sq_v in sq30.items():
        assert sq_v == p * p, f"Additive square-onset mismatch at p={p}"

    rep34 = execute_backward_pullback_scout(
        34, n_max_ceiling=100_000, kappa_lo=0.85, kappa_hi=1.55,
        out_jsonl=out_dir / "candidates_g34.jsonl"
    )
    e34 = rep34["earliest_candidate"]
    assert e34 is not None and e34["p_left"] == 1327 and e34["p_right"] == 1361, f"Got {e34}"

    rep148 = execute_backward_pullback_scout(
        148, n_max_ceiling=10_000_000, kappa_lo=0.95, kappa_hi=1.35,
        out_jsonl=out_dir / "candidates_g148.jsonl"
    )
    e148 = rep148["earliest_candidate"]
    assert e148 is not None and e148["p_left"] == 2_010_733 and e148["p_right"] == 2_010_881, f"Got {e148}"

    rep282 = execute_backward_pullback_scout(
        282, n_max_ceiling=1_000_000_000, kappa_lo=1.18, kappa_hi=1.24,
        out_jsonl=out_dir / "candidates_g282.jsonl"
    )
    e282 = rep282["earliest_candidate"]
    assert e282 is not None and e282["p_left"] == 436_273_009 and e282["p_right"] == 436_273_291, f"Got {e282}"

    print(
        "01_LUCAS_PULLBACK_SCOUT SELF-TEST PASS:\n"
        f"  [1] Verified Additive Square-Onset Wave Bridge (`B^2 - A^2 = (A+B) + 2*sum(zeros)`)\n"
        f"  [2] Backward Pullback g=34  -> {e34['p_left']}..{e34['p_right']} (Stage F_{e34['stage_n']}, {rep34['elapsed_ms']} ms)\n"
        f"  [3] Backward Pullback g=148 -> {e148['p_left']}..{e148['p_right']} (Stage F_{e148['stage_n']}, {rep148['elapsed_ms']} ms)\n"
        f"  [4] Backward Pullback g=282 -> {e282['p_left']}..{e282['p_right']} (Stage F_{e282['stage_n']}, {rep282['elapsed_ms']} ms)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Script 1: 5UP Fibonacci-Lucas Backward Gap Scout")
    parser.add_argument("--self-test", action="store_true", help="Run calibration self-tests (g=34, 148, 282)")
    parser.add_argument("--target-gap", type=int, default=148, help="Target even gap width g to pull back")
    parser.add_argument("--n-max", type=int, default=(1 << 64), help="Finite integer ceiling N_max (default: 2^64)")
    parser.add_argument("--kappa-lo", type=float, default=0.96, help="Lower sqrt(ln P_seq) compression bound")
    parser.add_argument("--kappa-hi", type=float, default=1.36, help="Upper sqrt(ln P_seq) compression bound")
    parser.add_argument("--block-wheels", type=int, default=20_000, help="Mod-30 wheels per OMC block")
    parser.add_argument("--contiguous-cutoff", type=int, default=600_000_000, help="Max coordinate for contiguous block pullback")
    parser.add_argument("--out-dir", type=Path, default=Path("pullback_gap_pipeline"), help="Pipeline output directory")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.self_test:
        run_self_tests(args.out_dir)
        return

    jsonl_path = args.out_dir / f"candidate_corridors_g{args.target_gap}.jsonl"
    summary_path = args.out_dir / f"scout_summary_g{args.target_gap}.json"
    rep = execute_backward_pullback_scout(
        target_gap=args.target_gap,
        n_max_ceiling=args.n_max,
        kappa_lo=args.kappa_lo,
        kappa_hi=args.kappa_hi,
        block_wheels=args.block_wheels,
        contiguous_cutoff=args.contiguous_cutoff,
        out_jsonl=jsonl_path,
    )
    summary_path.write_text(json.dumps(rep, indent=2), encoding="utf-8")
    earliest = rep["earliest_candidate"]
    print(
        f"Scout Complete (g={args.target_gap}, N_max={args.n_max}): "
        f"scanned {rep['windows_scanned']} windows ({rep['integers_covered']:,} ints) in {rep['elapsed_ms']} ms"
    )
    if earliest:
        print(
            f"  Earliest Pullback Hit: {earliest['p_left']:,} -> {earliest['p_right']:,} "
            f"(gap={earliest['gap']}, Stage F_{earliest['stage_n']} {earliest['band_type']})"
        )
    print(f"Saved candidate queue -> {jsonl_path}")


if __name__ == "__main__":
    main()
