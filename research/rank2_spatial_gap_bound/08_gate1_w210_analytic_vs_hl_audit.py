#!/usr/bin/env python3
"""
08_gate1_w210_analytic_vs_hl_audit.py
Research Path Step 8: Gate-1 Finite-Horizon + W_210 / W_2310 Phase-Template Analytic Upgrade
Head-to-Head vs. Classic Hardy-Littlewood (1923) on Exact First-Incidence Prime Gaps.

Zero Fitted Parameters — Pure Discrete 5UP First-Principles Laws:
  1. Typical First-Incidence Law (N_g(X) = 1):
       dN_g/dX = (S_Gate1(g; sqrt(X)) / W) * rho_W(X)^2 * sum_{u in A_W(g)} (1 - rho_W(X))^{N_W(g, u)}
     where rho_W(X) = (W / phi(W)) / ln(X), A_W(g) = {u in U_W : (u+g) mod W in U_W},
     N_W(g, u) is the exact count of coprime-to-W interior slots in (u, u+g), and
     S_Gate1(g; sqrt(X)) is the Gate-1 finite-horizon external pair product over p_s < q <= sqrt(X).
  2. Maximal Record Left-Tail Law (N_{>= g}(X) = 1):
       dN_{>= g}/dX = (1 / W) * rho_W(X) * sum_{u in U_W} (1 - rho_W(X))^{M_W(g, u)}
     directly modeling the extreme-value first occurrence of ANY gap >= g (the exact first-incidence floor!).

Strict 5UP / S1-Dextop Rules:
- Pure U_30 Zero-Fiber Wave-Byte prime scanner + P(n+1) Wave-Segment prime horizon
  (ZERO Eratosthenes sieves, ZERO trial division, ZERO Miller-Rabin)
- O(log pi) precomputed Gate-1 prefix products for millisecond quadrature
- Multiprocessing with os.nice(5), default --workers 6
- Substantive JSON + CSV ledgers saved to --out-dir
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
import json
import math
import os
from pathlib import Path
import statistics
import time
from typing import Dict, List, Tuple


# ============================================================================
# 1. Pure 5UP U_30 Zero-Fiber & P(n+1) Wave-Segment Engine
# ============================================================================
U30: Tuple[int, ...] = (1, 7, 11, 13, 17, 19, 23, 29)
RES30_TO_BIT: Dict[int, int] = {r: i for i, r in enumerate(U30)}

U_Q_TBL: List[List[int]] = [[0] * 8 for _ in range(8)]
C_TBL: List[List[int]] = [[0] * 8 for _ in range(8)]
for _bd, _ud in enumerate(U30):
    _inv = pow(_ud, -1, 30)
    for _b, _u in enumerate(U30):
        _uq = (_u * _inv) % 30
        U_Q_TBL[_bd][_b] = _uq
        C_TBL[_bd][_b] = (_ud * _uq - _u) // 30

ALL_SURV30: List[Tuple[int, ...]] = [()] * 256
for _bv in range(255):
    ALL_SURV30[_bv] = tuple(U30[b] for b in range(8) if not ((_bv >> b) & 1))


def build_w30030_template() -> bytearray:
    period = 7 * 11 * 13
    tpl = bytearray(period)
    for q in (7, 11, 13):
        td, ud = divmod(q, 30)
        bd = RES30_TO_BIT[ud]
        for b in range(8):
            tz = td * U_Q_TBL[bd][b] + C_TBL[bd][b]
            mask = 1 << b
            for idx in range(tz % q, period, q):
                tpl[idx] |= mask
    return tpl


W30030_PERIOD = 1001
W30030_TEMPLATE = build_w30030_template()


def primorial_bootstrap_210() -> Tuple[int, List[int], List[int]]:
    W, U_W, primes = 2, [1], [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        U_W = sorted(
            a + j * W
            for a in U_W
            for j in range(q)
            if j != ((-a * inv_W) % q)
        )
        W *= q
        primes.append(q)
    ext = [u for u in U_W if 1 < u < 20]
    comp = {p1 * p2 for i, p1 in enumerate(ext) for p2 in ext[i:] if p1 * p2 < W}
    primes.extend(u for u in U_W if u > 1 and u not in comp)
    return W, U_W, primes


def wave_horizon_primes(limit: int) -> List[int]:
    W, U_W, base_primes = primorial_bootstrap_210()
    if limit < W:
        return [p for p in base_primes if p <= limit]
    active = [p for p in wave_horizon_primes(math.isqrt(limit)) if p > 7]
    max_X = limit // W
    rails = [bytearray(max_X + 1) for _ in range(len(U_W))]
    for q in active:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for r_idx, u in enumerate(U_W):
            x_ph = (-u * inv_W) % q
            x_sq = max(1, (q_sq - u + W - 1) // W)
            x_f = x_sq + ((x_ph - x_sq) % q)
            if x_f <= max_X:
                rails[r_idx][x_f : max_X + 1 : q] = b"\x01" * ((max_X - x_f) // q + 1)
    primes = list(base_primes)
    for X in range(1, max_X + 1):
        bval = X * W
        for r_idx, u in enumerate(U_W):
            if not rails[r_idx][X]:
                v = bval + u
                if v <= limit:
                    primes.append(v)
    return primes


W210, U210, _ = primorial_bootstrap_210()
U210_SET = set(U210)
W2310 = 2310
U2310 = sorted(a + j * W210 for a in U210 for j in range(11) if j != ((-a * pow(W210, -1, 11)) % 11))
U2310_SET = set(U2310)
PREF_U2310 = [0] * (W2310 + 1)
for _x in range(W2310):
    PREF_U2310[_x + 1] = PREF_U2310[_x] + (1 if _x in U2310_SET else 0)

PRIMES_50K = wave_horizon_primes(50_000)
PRIMES_GT7 = [p for p in PRIMES_50K if p > 7]
PRIMES_GT11 = [p for p in PRIMES_50K if p > 11]
C2_TWIN = 0.6601618158468696


def _build_gate1_prefix_prod(ext_primes: List[int]) -> List[float]:
    pref = [1.0] * (len(ext_primes) + 1)
    acc = 1.0
    for i, q in enumerate(ext_primes):
        acc *= 1.0 - 1.0 / ((q - 1.0) * (q - 1.0))
        pref[i + 1] = acc
    return pref


PREF_GATE1_GT7 = _build_gate1_prefix_prod(PRIMES_GT7)
PREF_GATE1_GT11 = _build_gate1_prefix_prod(PRIMES_GT11)


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 2. Exact U_30 Zero-Fiber Parallel First-Incidence Extractor
# ============================================================================
def _worker_u30_scan(task: Dict[str, object]) -> Dict[str, object]:
    K0 = int(task["K0"])
    num_waves = int(task["num_waves"])
    max_val = 30 * (K0 + num_waves)
    primes = wave_horizon_primes(math.isqrt(max_val) + 30)

    phase = K0 % W30030_PERIOD
    reps = (num_waves + phase + W30030_PERIOD - 1) // W30030_PERIOD
    buf = bytearray((W30030_TEMPLATE * reps)[phase : phase + num_waves])
    if K0 == 0:
        buf[0] = 0x01

    for d in primes:
        if d < 17:
            continue
        if d * d >= max_val:
            break
        td, ud = divmod(d, 30)
        bd = RES30_TO_BIT[ud]
        for b in range(8):
            uq = U_Q_TBL[bd][b]
            tz = td * uq + C_TBL[bd][b]
            k_min = tz + (td + (1 if uq < ud else 0)) * d
            idx0 = (k_min - K0) if k_min >= K0 else ((tz - K0) % d)
            if idx0 < num_waves:
                mask = 1 << b
                for idx in range(idx0, num_waves, d):
                    buf[idx] |= mask

    local_first: Dict[int, int] = {}
    first_p = 0
    prev_p = 0
    if K0 == 0:
        local_first[1] = 2
        local_first[2] = 3
        first_p = 2
        prev_p = 5

    for kr, bv in enumerate(buf):
        if bv == 0xFF:
            continue
        base = 30 * (K0 + kr)
        survs = ALL_SURV30[bv]
        p0 = base + survs[0]
        if first_p == 0:
            first_p = p0
        if prev_p > 0:
            g = p0 - prev_p
            if g not in local_first:
                local_first[g] = prev_p
        cur = p0
        for r in survs[1:]:
            nxt = base + r
            g = nxt - cur
            if g not in local_first:
                local_first[g] = cur
            cur = nxt
        prev_p = cur

    return {"K0": K0, "first_p": first_p, "last_p": prev_p, "local_first": local_first}


def extract_first_incidence_map(x_scan: int, workers: int) -> Dict[int, int]:
    total_waves = (x_scan + 29) // 30
    chunk_waves = max(2_000, min(80_000, (total_waves + workers * 2 - 1) // (workers * 2)))
    tasks = [{"K0": k0, "num_waves": min(chunk_waves, total_waves - k0)} for k0 in range(0, total_waves, chunk_waves)]
    chunks: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_u30_scan, t) for t in tasks]):
            chunks.append(fut.result())
    chunks.sort(key=lambda c: int(c["K0"]))

    merged: Dict[int, int] = {}
    prev_last = 0
    for ch in chunks:
        fp, lp = int(ch["first_p"]), int(ch["last_p"])
        if prev_last > 0 and fp > 0:
            gb = fp - prev_last
            if gb not in merged or prev_last < merged[gb]:
                merged[gb] = prev_last
        for g, pv in ch["local_first"].items():  # type: ignore[union-attr]
            gi, pi = int(g), int(pv)
            if gi not in merged or pi < merged[gi]:
                merged[gi] = pi
        if lp > 0:
            prev_last = lp
    return merged


# ============================================================================
# 3. O(log pi) Analytic Predictors: Classic HL vs. 5UP Gate-1 + W_210 / W_2310
# ============================================================================
def distinct_odd_prime_factors(g: int) -> List[int]:
    facs: List[int] = []
    rem = g
    while (rem & 1) == 0:
        rem >>= 1
    for p in PRIMES_50K[1:]:
        if p * p > rem:
            break
        if rem % p == 0:
            facs.append(p)
            while rem % p == 0:
                rem //= p
    if rem > 2:
        facs.append(rem)
    return facs


def singular_series_hl(odd_facs: List[int]) -> float:
    prod = 2.0 * C2_TWIN
    for p in odd_facs:
        prod *= (p - 1.0) / (p - 2.0)
    return prod


def pred_hl_classic(g: int, Sg: float) -> float:
    y = max(3.0, math.sqrt(g) + 2.0)
    ln_s = math.log(Sg)
    for _ in range(50):
        f = y - 2.0 * math.log(y) + ln_s - g / y
        y = max(1.5, y - f / (1.0 - 2.0 / y + g / (y * y)))
    return y


def _w210_phase_hists(g: int) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]], int, int]:
    q_full, r_g = divmod(g, W210)
    # At an exact positive multiple the right endpoint is the initial unit again.
    full_period_interior = q_full * len(U210) - int(q_full > 0 and r_g == 0)
    adm_cnts: List[int] = []
    all_cnts: List[int] = []
    for u in U210:
        n_int = full_period_interior
        for off in range(1, r_g):
            if ((u + off) % W210) in U210_SET:
                n_int += 1
        all_cnts.append(n_int)
        if ((u + r_g) % W210) in U210_SET:
            adm_cnts.append(n_int)
    return list(Counter(adm_cnts).items()), list(Counter(all_cnts).items()), min(adm_cnts), max(adm_cnts)


def _w2310_adm_hist(g: int) -> List[Tuple[int, int]]:
    q_full, r_g = divmod(g, W2310)
    cnts: List[int] = []
    for u in U2310:
        if ((u + r_g) % W2310) in U2310_SET:
            b = u + r_g
            in_r = (PREF_U2310[b] - PREF_U2310[u + 1]) if b <= W2310 else ((PREF_U2310[W2310] - PREF_U2310[u + 1]) + PREF_U2310[b - W2310])
            cnts.append(q_full * len(U2310) + in_r)
    return list(Counter(cnts).items())


def _gate1_ext_fast(sqrt_x: float, ext_primes: List[int], pref_prod: List[float], g_ext_facs: List[int]) -> float:
    lim = min(int(sqrt_x), 50_000)
    idx = bisect_right(ext_primes, lim)
    val = pref_prod[idx]
    for q in g_ext_facs:
        if q <= lim:
            val *= (q - 1.0) / (q - 2.0)
    return val


def _solve_quad_target(cum_fn, u_lo: float, g: int, target: float = 1.0) -> float:
    lo = u_lo + 0.05
    hi = max(lo + 5.0, math.sqrt(g) * 1.6 + 10.0)
    while cum_fn(hi) < target:
        hi *= 1.5
    for _ in range(42):
        mid = 0.5 * (lo + hi)
        if cum_fn(mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def evaluate_gap_predictors(g: int, compute_w2310: bool = True) -> Dict[str, object]:
    odd_facs = distinct_odd_prime_factors(g)
    g_gt7 = [q for q in odd_facs if q > 7]
    g_gt11 = [q for q in odd_facs if q > 11]
    Sg = singular_series_hl(odd_facs)
    hl_y = pred_hl_classic(g, Sg)

    adm_hist_210, all_hist_210, min_int_210, max_int_210 = _w210_phase_hists(g)
    w210_ratio = W210 / len(U210)
    u_lo_210 = math.log(max(11, g))

    def cum_typ_210(y_hi: float) -> float:
        if y_hi <= u_lo_210:
            return 0.0
        steps = 150
        du = (y_hi - u_lo_210) / steps
        tot = 0.0
        for i in range(steps):
            u = u_lo_210 + (i + 0.5) * du
            rho = min(0.95, w210_ratio / u)
            s_ext = _gate1_ext_fast(math.exp(0.5 * u), PRIMES_GT7, PREF_GATE1_GT7, g_gt7)
            ps = sum(mult * ((1.0 - rho) ** n_int) for n_int, mult in adm_hist_210)
            tot += (s_ext / W210) * (rho * rho) * ps * math.exp(u)
        return tot * du

    def cum_max_210(y_hi: float) -> float:
        if y_hi <= u_lo_210:
            return 0.0
        steps = 150
        du = (y_hi - u_lo_210) / steps
        tot = 0.0
        for i in range(steps):
            u = u_lo_210 + (i + 0.5) * du
            rho = min(0.95, w210_ratio / u)
            ps = sum(mult * ((1.0 - rho) ** n_int) for n_int, mult in all_hist_210)
            tot += (1.0 / W210) * rho * ps * math.exp(u)
        return tot * du

    y_typ_210 = _solve_quad_target(cum_typ_210, u_lo_210, g, 1.0)
    y_max_210 = _solve_quad_target(cum_max_210, u_lo_210, g, 1.0)

    y_typ_2310 = y_typ_210
    if compute_w2310:
        adm_hist_2310 = _w2310_adm_hist(g)
        w2310_ratio = W2310 / len(U2310)
        u_lo_2310 = math.log(max(13, g))

        def cum_typ_2310(y_hi: float) -> float:
            if y_hi <= u_lo_2310:
                return 0.0
            steps = 140
            du = (y_hi - u_lo_2310) / steps
            tot = 0.0
            for i in range(steps):
                u = u_lo_2310 + (i + 0.5) * du
                rho = min(0.95, w2310_ratio / u)
                s_ext = _gate1_ext_fast(math.exp(0.5 * u), PRIMES_GT11, PREF_GATE1_GT11, g_gt11)
                ps = sum(mult * ((1.0 - rho) ** n_int) for n_int, mult in adm_hist_2310)
                tot += (s_ext / W2310) * (rho * rho) * ps * math.exp(u)
            return tot * du

        y_typ_2310 = _solve_quad_target(cum_typ_2310, u_lo_2310, g, 1.0)

    return {
        "S_hl": round(Sg, 4),
        "w210_min_int": min_int_210,
        "w210_max_int": max_int_210,
        "pred_hl_classic": round(hl_y, 4),
        "pred_5up_gate1_w210_typ": round(y_typ_210, 4),
        "pred_5up_gate1_w2310_typ": round(y_typ_2310, 4),
        "pred_5up_w210_max_tail": round(y_max_210, 4),
    }


def _worker_eval_gap_batch(task: Dict[str, object]) -> List[Dict[str, object]]:
    items: List[Tuple[int, int, bool]] = list(task["items"])  # type: ignore[arg-type]
    do_2310 = bool(task["compute_w2310"])
    out: List[Dict[str, object]] = []
    for g, p1_val, is_max in items:
        ln_p1 = math.log(p1_val)
        pr = evaluate_gap_predictors(g, compute_w2310=do_2310)
        out.append({
            "gap_g": g,
            "g_mod6": g % 6,
            "is_maximal": is_max,
            "first_incidence_p1": p1_val,
            "ln_p1": round(ln_p1, 4),
            **pr,
            "err_hl": round(ln_p1 - float(pr["pred_hl_classic"]), 4),
            "err_w210_typ": round(ln_p1 - float(pr["pred_5up_gate1_w210_typ"]), 4),
            "err_w2310_typ": round(ln_p1 - float(pr["pred_5up_gate1_w2310_typ"]), 4),
            "err_w210_max_tail": round(ln_p1 - float(pr["pred_5up_w210_max_tail"]), 4),
        })
    return out


VERIFIED_HIGH_SCALE_RECORDS: List[Tuple[int, int, int]] = [
    (10,   34, 1_327),
    (15,   72, 31_397),
    (18,  112, 370_261),
    (21,  148, 2_010_733),
    (26,  222, 122_164_747),
    (30,  282, 436_273_009),
    (50,  540, 738_832_927_927),
    (85, 1854, 101_412_319_996_363_309_069),
]


def summarize_errors(errs: List[float]) -> Dict[str, float]:
    n = len(errs)
    mean_v = sum(errs) / n
    mae_v = sum(abs(e) for e in errs) / n
    rmse_v = math.sqrt(sum(e * e for e in errs) / n)
    sd_v = statistics.stdev(errs) if n > 1 else 0.0
    return {
        "count": n,
        "mean": round(mean_v, 4),
        "mae": round(mae_v, 4),
        "rmse": round(rmse_v, 4),
        "sd": round(sd_v, 4),
        "min": round(min(errs), 4),
        "max": round(max(errs), 4),
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 8: Gate-1 Finite-Horizon + W_210/W_2310 Analytic Upgrade vs. Hardy-Littlewood"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification up to X=5M")
    parser.add_argument("--x-scan", type=int, default=100_000_000, help="Exact U_30 Zero-Fiber scan limit (default: 100M)")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    x_scan = 5_000_000 if args.self_test else args.x_scan
    t_sc = time.perf_counter()
    fmap = extract_first_incidence_map(x_scan, args.workers)
    ms_sc = round((time.perf_counter() - t_sc) * 1000.0, 1)

    even_pairs = sorted((p1_v, g) for g, p1_v in fmap.items() if g >= 6 and (g & 1) == 0)
    maximal_gs = set()
    cur_max = 0
    for p1_v, g in even_pairs:
        if g > cur_max:
            cur_max = g
            maximal_gs.add(g)

    items = [(g, fmap[g], g in maximal_gs) for g in sorted(fmap.keys()) if g >= 6 and (g & 1) == 0]
    n_w = max(1, min(args.workers, len(items)))
    chunk_sz = (len(items) + n_w - 1) // n_w
    tasks = [{"items": items[i : i + chunk_sz], "compute_w2310": True} for i in range(0, len(items), chunk_sz)]

    p1_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=n_w, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_eval_gap_batch, t) for t in tasks]):
            p1_rows.extend(fut.result())
    p1_rows.sort(key=lambda r: int(r["gap_g"]))

    s_all_hl = summarize_errors([float(r["err_hl"]) for r in p1_rows])
    s_all_210 = summarize_errors([float(r["err_w210_typ"]) for r in p1_rows])
    s_all_2310 = summarize_errors([float(r["err_w2310_typ"]) for r in p1_rows])

    max_rows = [r for r in p1_rows if bool(r["is_maximal"])]
    s_max_hl = summarize_errors([float(r["err_hl"]) for r in max_rows])
    s_max_210 = summarize_errors([float(r["err_w210_max_tail"]) for r in max_rows])

    above_tail = sum(1 for r in p1_rows if float(r["err_w210_max_tail"]) >= 0.0)
    mae_drop_pct = 100.0 * (1.0 - s_all_210["mae"] / s_all_hl["mae"])

    print(f"=== [PART 1] ALL {len(p1_rows)} EXACT FIRST-INCIDENCE GAPS UP TO {x_scan:,} (U_30 ZERO-FIBER in {ms_sc} ms, max g={max(r['gap_g'] for r in p1_rows)}) ===")
    print(f"  Classic Hardy-Littlewood (0 params):   Mean={s_all_hl['mean']:+.4f} | MAE={s_all_hl['mae']:.4f} | RMSE={s_all_hl['rmse']:.4f} | SD={s_all_hl['sd']:.4f} | Range=[{s_all_hl['min']:+.3f}, {s_all_hl['max']:+.3f}]")
    print(f"  5UP Gate-1 + W_210 Typical (0 params): Mean={s_all_210['mean']:+.4f} | MAE={s_all_210['mae']:.4f} | RMSE={s_all_210['rmse']:.4f} | SD={s_all_210['sd']:.4f} | Range=[{s_all_210['min']:+.3f}, {s_all_210['max']:+.3f}]  (-{mae_drop_pct:.1f}% MAE!)")
    print(f"  5UP Gate-1 + W_2310 Typical (0 params):Mean={s_all_2310['mean']:+.4f} | MAE={s_all_2310['mae']:.4f} | RMSE={s_all_2310['rmse']:.4f} | SD={s_all_2310['sd']:.4f} | Range=[{s_all_2310['min']:+.3f}, {s_all_2310['max']:+.3f}]")
    print(f"  First-Incidence Floor Check: {above_tail}/{len(p1_rows)} ({100.0*above_tail/len(p1_rows):.1f}%) occur AT OR ABOVE the 5UP W_210 Maximal Tail curve!")

    print(f"\n=== [PART 2] ALL {len(max_rows)} EXACT MAXIMAL RECORDS UP TO {x_scan:,} ===")
    print(f"  Classic Hardy-Littlewood:              Mean={s_max_hl['mean']:+.4f} | MAE={s_max_hl['mae']:.4f} | RMSE={s_max_hl['rmse']:.4f} | SD={s_max_hl['sd']:.4f}")
    print(f"  5UP W_210 Maximal Tail (N_>=g = 1):    Mean={s_max_210['mean']:+.4f} | MAE={s_max_210['mae']:.4f} | RMSE={s_max_210['rmse']:.4f} | SD={s_max_210['sd']:.4f}")

    p3_rows: List[Dict[str, object]] = []
    print("\n=== [PART 3] OUT-OF-SAMPLE HIGH-SCALE MAXIMAL RECORDS (4d .. 21d, g = 34 .. 1,854) ===")
    for rk, g, p1_v in VERIFIED_HIGH_SCALE_RECORDS:
        ln_p1 = math.log(p1_v)
        pr = evaluate_gap_predictors(g, compute_w2310=False)
        row = {
            "rank": rk,
            "gap_g": g,
            "digits": len(str(p1_v)),
            "first_incidence_p1": str(p1_v),
            "ln_p1": round(ln_p1, 4),
            "S_hl": pr["S_hl"],
            "pred_hl_classic": pr["pred_hl_classic"],
            "err_hl": round(ln_p1 - float(pr["pred_hl_classic"]), 4),
            "pred_5up_w210_max_tail": pr["pred_5up_w210_max_tail"],
            "err_w210_max_tail": round(ln_p1 - float(pr["pred_5up_w210_max_tail"]), 4),
            "pred_5up_gate1_w210_typ": pr["pred_5up_gate1_w210_typ"],
        }
        p3_rows.append(row)
        print(
            f"  Rank #{rk:2d} g={g:4d} ({row['digits']:2d}d) | True={row['ln_p1']:6.3f} | "
            f"HL={row['pred_hl_classic']:6.3f} (err={row['err_hl']:+.3f}) | "
            f"5UP W210-Tail={row['pred_5up_w210_max_tail']:6.3f} (err={row['err_w210_max_tail']:+.3f})"
        )

    s_hi_hl = summarize_errors([float(r["err_hl"]) for r in p3_rows])
    s_hi_210 = summarize_errors([float(r["err_w210_max_tail"]) for r in p3_rows])
    print(f"  High-Scale Summary | HL:  Mean={s_hi_hl['mean']:+.4f}, MAE={s_hi_hl['mae']:.4f}, RMSE={s_hi_hl['rmse']:.4f}, SD={s_hi_hl['sd']:.4f}")
    print(f"  High-Scale Summary | 5UP: Mean={s_hi_210['mean']:+.4f}, MAE={s_hi_210['mae']:.4f}, RMSE={s_hi_210['rmse']:.4f}, SD={s_hi_210['sd']:.4f}")

    (args.out_dir / "v08_gate1_w210_all_gaps.json").write_text(json.dumps(p1_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v08_gate1_w210_high_scale.json").write_text(json.dumps(p3_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v08_gate1_w210_summary.json").write_text(
        json.dumps({
            "x_scan": x_scan,
            "all_gaps_hl": s_all_hl,
            "all_gaps_5up_w210": s_all_210,
            "all_gaps_5up_w2310": s_all_2310,
            "maximal_in_scan_hl": s_max_hl,
            "maximal_in_scan_5up_w210": s_max_210,
            "high_scale_hl": s_hi_hl,
            "high_scale_5up_w210": s_hi_210,
        }, indent=2),
        encoding="utf-8",
    )

    for fname, data in [
        ("v08_gate1_w210_all_gaps.csv", p1_rows),
        ("v08_gate1_w210_high_scale.csv", p3_rows),
    ]:
        with (args.out_dir / fname).open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(data[0].keys()))
            writer.writeheader()
            writer.writerows(data)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved v08_* JSON/CSV logs to {args.out_dir}/")


if __name__ == "__main__":
    main()
