#!/usr/bin/env python3
"""
NSC-13: Applying G2.33 Fourth-Root Bipartite (A_mid x B_hi) & Moment Floors
Back to Gap-Placement Window Certification AND the Strict A.7 10! MUR Reset.

Pure Python standard library (zero external dependencies).
Strictly isolated in ExactFlickerTheorem/research/Antigravity_Newtons_Shadow_Clock/.
ZERO upper-prime oracle used to construct any certificate or floor; independent
prime sieve is used strictly post-hoc for verification/audit.
"""

import json
import math
import time
from array import array
from collections import defaultdict
from pathlib import Path

OUT_JSON = Path(__file__).resolve().parent / "nsc13_results.json"

CARRIERS = {
    "odd": (2, 1),
    "R+ mod 6": (6, 1),
    "R- mod 6": (6, 5),
    "R1 mod 12": (12, 1),
    "R5 mod 12": (12, 5),
    "R7 mod 12": (12, 7),
    "R11 mod 12": (12, 11),
}


def sieve_bytes(limit: int) -> bytearray:
    p = bytearray(b"\x01") * (limit + 1)
    p[0] = p[1] = 0
    for q in range(2, math.isqrt(limit) + 1):
        if p[q]:
            p[q * q :: q] = bytearray(len(range(q * q, limit + 1, q)))
    return p


def primes_up_to(limit: int) -> list[int]:
    p = sieve_bytes(limit)
    return [i for i in range(2, limit + 1) if p[i]]


def guarded_range(step: int, onset: int, lo: int, hi: int) -> range:
    first = ((max(lo, onset) + step - 1) // step) * step
    if first % 2 == 0:
        first += step
    if first > hi:
        return range(0, 0)
    return range((first - lo) // 2, (hi - lo) // 2 + 1, step)


def prefix_sum(arr) -> list[int]:
    res = [0] * (len(arr) + 1)
    s = 0
    for i, v in enumerate(arr):
        s += v
        res[i + 1] = s
    return res


def build_gap_placement_arrays(limit: int, v2_absorb: int = 13):
    lo = 3
    slots = (limit - lo) // 2 + 1
    sq = math.isqrt(limit)
    all_odd_p = [p for p in primes_up_to(sq) if p > 2]

    # 1. v2 arrays (absorb <= 13, path + star)
    avail_v2 = bytearray(b"\x01") * slots
    open_30030 = bytearray(b"\x01") * slots
    raw_v2 = array("h", [0]) * slots
    path_v2 = array("h", [0]) * slots
    star_v2 = array("h", [0]) * slots

    for p in all_odd_p:
        rng = guarded_range(p, p * p, lo, limit)
        if p <= v2_absorb:
            for idx in rng:
                avail_v2[idx] = 0
        else:
            for idx in rng:
                raw_v2[idx] += 1
        if 30030 % p == 0:
            for idx in rng:
                open_30030[idx] = 0

    tail_v2 = [p for p in all_odd_p if p > v2_absorb]
    if tail_v2:
        c0 = tail_v2[0]
        for a, b in zip(tail_v2, tail_v2[1:]):
            for idx in guarded_range(a * b, b * b, lo, limit):
                path_v2[idx] += 1
        for b in tail_v2[1:]:
            for idx in guarded_range(c0 * b, b * b, lo, limit):
                star_v2[idx] += 1

    # 2. G2.33 Static Global Fourth-Root Bipartite
    z4 = int(round(limit ** 0.25))
    while (z4 + 1) ** 4 <= limit:
        z4 += 1
    while z4 ** 4 > limit:
        z4 -= 1
    assert limit < (z4 + 1) ** 4
    c3 = int(round(limit ** (1.0 / 3.0)))
    while (c3 + 1) ** 3 <= limit:
        c3 += 1
    while c3 ** 3 > limit:
        c3 -= 1

    avail_bip = bytearray(b"\x01") * slots
    raw_bip = array("h", [0]) * slots
    bip_edges = array("h", [0]) * slots

    for p in all_odd_p:
        rng = guarded_range(p, p * p, lo, limit)
        if p <= z4:
            for idx in rng:
                avail_bip[idx] = 0
        else:
            for idx in rng:
                raw_bip[idx] += 1

    A_mid = [p for p in all_odd_p if z4 < p <= c3]
    B_hi = [p for p in all_odd_p if c3 < p <= sq]
    for p in A_mid:
        for q in B_hi:
            pq = p * q
            if pq > limit:
                break
            for idx in guarded_range(pq, max(pq, q * q), lo, limit):
                bip_edges[idx] += 1

    # 3. G2.33 Dyadic-Band Local Fourth-Root Bipartite
    band_edges = [3, max(100, limit // 16), max(400, limit // 4), limit]
    dyadic_bip = array("h", [0]) * slots
    for b_idx in range(len(band_edges) - 1):
        blo = band_edges[b_idx] if b_idx == 0 else (band_edges[b_idx] + 1)
        if blo % 2 == 0:
            blo += 1
        bhi = band_edges[b_idx + 1]
        if blo > bhi:
            continue
        bsq = math.isqrt(bhi)
        bz4 = int(round(bhi ** 0.25))
        while (bz4 + 1) ** 4 <= bhi:
            bz4 += 1
        while bz4 ** 4 > bhi:
            bz4 -= 1
        bc3 = int(round(bhi ** (1.0 / 3.0)))
        while (bc3 + 1) ** 3 <= bhi:
            bc3 += 1
        while bc3 ** 3 > bhi:
            bc3 -= 1
        sub_slots = (bhi - blo) // 2 + 1
        sub_avail = bytearray(b"\x01") * sub_slots
        sub_raw = array("h", [0]) * sub_slots
        sub_bip = array("h", [0]) * sub_slots
        sub_primes = [p for p in all_odd_p if p <= bsq]
        for p in sub_primes:
            rng = guarded_range(p, p * p, blo, bhi)
            if p <= bz4:
                for idx in rng:
                    sub_avail[idx] = 0
            else:
                for idx in rng:
                    sub_raw[idx] += 1
        sA = [p for p in sub_primes if bz4 < p <= bc3]
        sB = [p for p in sub_primes if bc3 < p <= bsq]
        for p in sA:
            for q in sB:
                pq = p * q
                if pq > bhi:
                    break
                for idx in guarded_range(pq, max(pq, q * q), blo, bhi):
                    sub_bip[idx] += 1
        off = (blo - lo) // 2
        for i in range(sub_slots):
            dyadic_bip[off + i] = (1 - sub_raw[i] + sub_bip[i]) if sub_avail[i] else 0

    # Build final arrays & verify soundness pointwise!
    v2_raw_arr = array("h", [0]) * slots
    v2_path_arr = array("h", [0]) * slots
    v2_star_arr = array("h", [0]) * slots
    v2_pt_arr = array("h", [0]) * slots
    bip_arr = array("h", [0]) * slots
    exact_arr = bytearray(slots)

    total_primes = 0
    total_v2_pt = 0
    total_bip = 0
    total_dyadic = 0
    for i in range(slots):
        ex = 1 if (avail_v2[i] and raw_v2[i] == 0) else 0
        exact_arr[i] = ex
        total_primes += ex
        if avail_v2[i]:
            vr = 1 - raw_v2[i]
            vp = path_v2[i]
            vs = star_v2[i]
            vpt = vr + (vp if vp >= vs else vs)
            v2_raw_arr[i] = vr
            v2_path_arr[i] = vp
            v2_star_arr[i] = vs
            v2_pt_arr[i] = vpt
            total_v2_pt += vpt
        bv = (1 - raw_bip[i] + bip_edges[i]) if avail_bip[i] else 0
        bip_arr[i] = bv
        total_bip += bv
        dv = dyadic_bip[i]
        total_dyadic += dv
        assert bv <= ex and dv <= ex and v2_pt_arr[i] <= ex, f"Soundness error at slot {i}"

    return {
        "meta": {
            "limit": limit,
            "v2_absorb": v2_absorb,
            "z4": z4,
            "c3": c3,
            "sq": sq,
            "len_A_mid": len(A_mid),
            "len_B_hi": len(B_hi),
            "exact_odd_primes": total_primes,
            "v2_pointwise_forest_total": total_v2_pt,
            "g233_static_bip_total": total_bip,
            "g233_dyadic_bip_total": total_dyadic,
            "v2_pointwise_recovery_pct": round(100.0 * total_v2_pt / total_primes, 3),
            "g233_static_bip_recovery_pct": round(100.0 * total_bip / total_primes, 3),
            "g233_dyadic_bip_recovery_pct": round(100.0 * total_dyadic / total_primes, 3),
        },
        "arrays": {
            "open_30030": open_30030,
            "v2_raw": v2_raw_arr,
            "v2_path": v2_path_arr,
            "v2_star": v2_star_arr,
            "v2_pointwise": v2_pt_arr,
            "g233_static_bip": bip_arr,
            "g233_dyadic_bip": dyadic_bip,
            "exact_set": exact_arr,
        },
    }


def min_window_margin(totals: dict[str, list[int]], n: int, length: int, method: str) -> int:
    if method == "v2_per_window_forest":
        vr = totals["v2_raw"]
        vp = totals["v2_path"]
        vs = totals["v2_star"]
        # Quick sample check first
        for i in range(0, n - length + 1, 64):
            j = i + length
            p = vp[j] - vp[i]
            s = vs[j] - vs[i]
            m = (vr[j] - vr[i]) + (p if p >= s else s)
            if m <= 0:
                return m
        mn = 10**9
        for i in range(n - length + 1):
            j = i + length
            p = vp[j] - vp[i]
            s = vs[j] - vs[i]
            m = (vr[j] - vr[i]) + (p if p >= s else s)
            if m <= 0:
                return m
            if m < mn:
                mn = m
        return mn
    arr = totals[method]
    for i in range(0, n - length + 1, 64):
        m = arr[i + length] - arr[i]
        if m <= 0:
            return m
    mn = 10**9
    for i in range(n - length + 1):
        m = arr[i + length] - arr[i]
        if m <= 0:
            return m
        if m < mn:
            mn = m
    return mn


def run_experiment_a(limit: int = 500_000, holdout: int = 100_000, max_slots: int = 1024):
    t0 = time.time()
    data = build_gap_placement_arrays(limit, v2_absorb=13)
    arrays = data["arrays"]
    oracle = sieve_bytes(limit)
    methods = ["v2_raw", "v2_per_window_forest", "v2_pointwise", "g233_static_bip", "g233_dyadic_bip"]
    carrier_res = {}

    for cname, (step, res) in CARRIERS.items():
        lo = 3 + (res - 3) % step
        coords = list(range(lo, limit + 1, step))
        n = len(coords)
        s0 = (lo - 3) // 2
        st = step // 2
        totals = {k: prefix_sum(v[s0::st]) for k, v in arrays.items()}
        open30 = arrays["open_30030"][s0::st]
        op = [x for x in coords if oracle[x]]
        gaps = [op[i + 1] - op[i] for i in range(len(op) - 1)]
        obs_max = max(gaps)
        obs_idx = gaps.index(obs_max)

        # Binary-search-like or linear scan (note: margin is NOT monotone in length for small jitter,
        # so scan upward from obs_max//step up to max_slots!)
        start_len = max(1, obs_max // step)
        certs = {}
        for m in methods:
            certs[m] = None
            for length in range(start_len, min(max_slots, n) + 1):
                mn = min_window_margin(totals, n, length, m)
                if mn > 0:
                    certs[m] = {
                        "gap_cap": step * length,
                        "slots": length,
                        "min_margin": mn,
                        "tightness_ratio": round(float(step * length) / obs_max, 3),
                    }
                    break

        # First-incidence earlier-start exclusion comparison (holdout -> limit)
        first_seen = {}
        for idx_g, g in enumerate(gaps):
            if g not in first_seen:
                first_seen[g] = op[idx_g]

        tot_earlier = 0
        excl_v2 = 0
        excl_bip = 0
        excl_dyad = 0
        n_fi_rows = 0
        t_v2 = totals["v2_pointwise"]
        t_bip = totals["g233_static_bip"]
        t_dyad = totals["g233_dyadic_bip"]

        for w, st_val in sorted(first_seen.items()):
            if st_val <= holdout:
                continue
            ticks = w // step
            first_pos = (st_val - coords[0]) // step
            if first_pos <= 0:
                continue
            n_fi_rows += 1
            for s in range(first_pos):
                if open30[s] and open30[s + ticks]:
                    tot_earlier += 1
                    e = s + ticks
                    il = s + 1
                    if t_v2[e] - t_v2[il] > 0:
                        excl_v2 += 1
                    if t_bip[e] - t_bip[il] > 0:
                        excl_bip += 1
                    if t_dyad[e] - t_dyad[il] > 0:
                        excl_dyad += 1

        carrier_res[cname] = {
            "observed_max_gap": obs_max,
            "first_max_pair": [op[obs_idx], op[obs_idx + 1]],
            "certs": certs,
            "first_incidence_exclusion": {
                "fi_widths_tested": n_fi_rows,
                "earlier_w30030_candidates": tot_earlier,
                "v2_pointwise_excluded": excl_v2,
                "g233_static_bip_excluded": excl_bip,
                "g233_dyadic_bip_excluded": excl_dyad,
                "v2_excl_pct": round(100.0 * excl_v2 / tot_earlier, 2) if tot_earlier else 0.0,
                "bip_excl_pct": round(100.0 * excl_bip / tot_earlier, 2) if tot_earlier else 0.0,
                "dyad_excl_pct": round(100.0 * excl_dyad / tot_earlier, 2) if tot_earlier else 0.0,
                "remaining_v2": tot_earlier - excl_v2,
                "remaining_bip": tot_earlier - excl_bip,
                "remaining_dyad": tot_earlier - excl_dyad,
            },
        }

    return {
        "runtime_s": round(time.time() - t0, 2),
        "meta": data["meta"],
        "carriers": carrier_res,
    }


def ls2_floor_int(vals: list[int]) -> int:
    n = len(vals)
    if n == 0:
        return 0
    if n == 1:
        return vals[0]
    S = sum(vals)
    Q = sum(x * x for x in vals)
    disc = (n - 1) * (n * Q - S * S)
    r = math.isqrt(disc)
    num = S - r
    return -((-num) // n)


def m4_floor_int(vals: list[int]) -> int:
    n = len(vals)
    if n <= 1:
        return vals[0] if n == 1 else 0
    S = sum(vals)
    M4 = sum((n * x - S) ** 4 for x in vals)
    d = int(round(M4 ** 0.25))
    while (d + 1) ** 4 <= M4:
        d += 1
    while d ** 4 > M4:
        d -= 1
    num = S - d
    return -((-num) // n)


def run_experiment_b():
    t0 = time.time()
    H = math.factorial(10)  # 3,628,800
    W_ext = math.factorial(9) // 4  # 90,720
    B_max = H + 720
    is_p = sieve_bytes(B_max)
    sq_B = math.isqrt(B_max)  # 1905
    all_odd_p = [p for p in range(3, sq_B + 1) if is_p[p]]

    z_mk2 = 153
    z4 = 43
    assert B_max < (z4 + 1) ** 4
    c3 = 153
    A_mid = [p for p in all_odd_p if z4 < p <= c3]
    B_hi = [p for p in all_odd_p if c3 < p <= sq_B]
    early_mk2 = [p for p in all_odd_p if p <= z_mk2]
    late_mk2 = [p for p in all_odd_p if z_mk2 < p <= sq_B]
    early_z4 = [p for p in all_odd_p if p <= z4]

    u_lo = H - W_ext - 100
    if u_lo % 2 == 0:
        u_lo += 1
    u_hi = B_max
    if u_hi % 2 == 0:
        u_hi -= 1
    u_slots = (u_hi - u_lo) // 2 + 1

    u_prime = array("h", [is_p[u_lo + 2 * i] for i in range(u_slots)])

    # MK.2 M_W (W=510,510)
    mk2_rz = bytearray(b"\x01") * u_slots
    for p in early_mk2:
        for idx in guarded_range(p, p * p, u_lo, u_hi):
            mk2_rz[idx] = 0
    mk2_lw = array("h", [0]) * u_slots
    for q in late_mk2:
        for idx in guarded_range(q, q * q, u_lo, u_hi):
            mk2_lw[idx] += 1
    mk2_w_clear = bytearray(b"\x01") * u_slots
    for p in [3, 5, 7, 11, 13, 17]:
        for idx in guarded_range(p, p * p, u_lo, u_hi):
            mk2_w_clear[idx] = 0
    u_mk2_val = array("h", [mk2_rz[i] - (mk2_lw[i] if mk2_w_clear[i] else 0) for i in range(u_slots)])

    # G2.33 Fourth-Root Bipartite M_bip
    bip_rz = bytearray(b"\x01") * u_slots
    for p in early_z4:
        for idx in guarded_range(p, p * p, u_lo, u_hi):
            bip_rz[idx] = 0
    bip_s1 = array("h", [0]) * u_slots
    for p in A_mid + B_hi:
        for idx in guarded_range(p, p * p, u_lo, u_hi):
            bip_s1[idx] += 1
    bip_e2 = array("h", [0]) * u_slots
    for p in A_mid:
        for q in B_hi:
            pq = p * q
            if pq > u_hi:
                break
            for idx in guarded_range(pq, max(pq, q * q), u_lo, u_hi):
                bip_e2[idx] += 1
    u_bip_val = array("h", [(1 - bip_s1[i] + bip_e2[i]) if bip_rz[i] else 0 for i in range(u_slots)])

    clip_primes = 0
    clip_mk2 = 0
    clip_bip = 0
    c_lo = H - W_ext + 720
    c_hi = H - 720
    for i in range(u_slots):
        assert u_mk2_val[i] <= u_prime[i] and u_bip_val[i] <= u_prime[i]
        b = u_lo + 2 * i
        if c_lo <= b < c_hi:
            clip_primes += u_prime[i]
            clip_mk2 += u_mk2_val[i]
            clip_bip += u_bip_val[i]

    resets = {}
    for Delta in (120, 720):
        a_lo = 2 * Delta + 1
        a_hi = W_ext - Delta - 1
        donors = [a for a in range(a_lo, a_hi + 1, 2) if is_p[a]]
        targets = list(range(H + 2, H + Delta + 1, 2))

        fam_data = defaultdict(lambda: {"E": [], "W": [], "mk2": [], "bip": []})
        for E in targets:
            w_cnt = 0
            mk2_cnt = 0
            bip_cnt = 0
            base = E - u_lo
            for a in donors:
                idx = (base - a) >> 1
                w_cnt += u_prime[idx]
                mk2_cnt += u_mk2_val[idx]
                bip_cnt += u_bip_val[idx]
            assert mk2_cnt <= w_cnt and bip_cnt <= w_cnt
            fam = f"E{E % 12:02d}"
            fam_data[fam]["E"].append(E)
            fam_data[fam]["W"].append(w_cnt)
            fam_data[fam]["mk2"].append(mk2_cnt)
            fam_data[fam]["bip"].append(bip_cnt)

        fam_summary = {}
        for fam in ["E00", "E02", "E04", "E06", "E08", "E10"]:
            d = fam_data[fam]
            W_vals, mk2_vals, bip_vals = d["W"], d["mk2"], d["bip"]
            n_f = len(bip_vals)
            mean_b = sum(bip_vals) / n_f
            var_b = sum((x - mean_b) ** 2 for x in bip_vals) / n_f
            std_b = math.sqrt(var_b)
            mk2_mod5 = min(ls2_floor_int(mk2_vals[r::5]) for r in range(5)) if n_f >= 10 else None
            bip_mod5 = min(ls2_floor_int(bip_vals[r::5]) for r in range(5)) if n_f >= 10 else None
            k_blk = n_f // 5 if n_f >= 10 else 0
            bip_contig5 = (
                min(ls2_floor_int(bip_vals[i * k_blk : (i + 1) * k_blk]) for i in range(5))
                if k_blk > 0
                else None
            )
            fam_summary[fam] = {
                "n_targets": n_f,
                "actual_min_W": min(W_vals),
                "mk2_min": min(mk2_vals),
                "bip_min": min(bip_vals),
                "bip_exact_pct_at_min": round(100.0 * min(bip_vals) / min(W_vals), 3),
                "mk2_whole_ls2": ls2_floor_int(mk2_vals),
                "bip_whole_ls2": ls2_floor_int(bip_vals),
                "mk2_whole_m4": m4_floor_int(mk2_vals),
                "bip_whole_m4": m4_floor_int(bip_vals),
                "mk2_mod5_ls2": mk2_mod5,
                "bip_mod5_ls2": bip_mod5,
                "bip_contig5_ls2": bip_contig5,
                "bip_mean": round(mean_b, 2),
                "bip_std": round(std_b, 2),
                "bip_cv_pct": round(100.0 * std_b / mean_b, 3),
            }

        # Check exact bipartite edge persistence across consecutive MUR lags E -> E+2, E+6, E+12
        edge_turnover = {}
        if Delta == 720:
            def active_bip_edges(E):
                base = E - u_lo
                edge_set = set()
                for a in donors:
                    idx = (base - a) >> 1
                    if bip_rz[idx] and bip_e2[idx] > 0:
                        b = E - a
                        for p in A_mid:
                            if b % p == 0:
                                r = b // p
                                for q in B_hi:
                                    if q > r:
                                        break
                                    if r % q == 0:
                                        edge_set.add((p, q))
                return edge_set

            E_sample = targets[:24]
            sets = [active_bip_edges(E) for E in E_sample]
            for step_lag, step_idx in [(2, 1), (6, 3), (12, 6)]:
                persisted = [len(sets[i] & sets[i + step_idx]) for i in range(len(E_sample) - step_idx)]
                totals_e = [len(sets[i]) for i in range(len(E_sample) - step_idx)]
                edge_turnover[f"step_+{step_lag}"] = {
                    "transitions": len(persisted),
                    "mean_active_edges": round(sum(totals_e) / len(totals_e), 1),
                    "mean_persisted_edges": round(sum(persisted) / len(persisted), 2),
                    "persistence_pct": round(100.0 * sum(persisted) / max(1, sum(totals_e)), 2),
                    "max_persisted": max(persisted),
                }

        resets[f"Delta_{Delta}"] = {
            "n_donors": len(donors),
            "n_targets": len(targets),
            "families": fam_summary,
            "edge_turnover": edge_turnover,
        }

    return {
        "runtime_s": round(time.time() - t0, 2),
        "upper_clip_audit": {
            "H": H,
            "W_ext": W_ext,
            "z4": z4,
            "c3": c3,
            "sq_B": sq_B,
            "clip_exact_primes": clip_primes,
            "clip_mk2_sum": clip_mk2,
            "clip_bip_sum": clip_bip,
            "clip_bip_slack_total": clip_primes - clip_bip,
            "clip_bip_exact_pct": round(100.0 * clip_bip / clip_primes, 4),
            "clip_mk2_recovery_pct": round(100.0 * clip_mk2 / clip_primes, 4),
        },
        "resets": resets,
    }


def main():
    t0 = time.time()
    print("=== NSC-13A: Gap-Placement Window Certification (v2 Forest vs G2.33 Fourth-Root Bipartite) ===")
    exp_a = run_experiment_a(limit=500_000, holdout=100_000, max_slots=1024)
    print(f"Meta: {exp_a['meta']} ({exp_a['runtime_s']}s)")
    for cname, row in exp_a["carriers"].items():
        c = row["certs"]
        fi = row["first_incidence_exclusion"]
        fmt = lambda k: f"{c[k]['gap_cap']} ({c[k]['tightness_ratio']}x)" if c[k] else "NONE"
        print(
            f"  {cname:10s} | obs={row['observed_max_gap']:3d} | "
            f"v2_raw={fmt('v2_raw'):13s} v2_win={fmt('v2_per_window_forest'):13s} "
            f"v2_pt={fmt('v2_pointwise'):13s} | "
            f"G233_bip={fmt('g233_static_bip'):13s} G233_dyad={fmt('g233_dyadic_bip'):13s} | "
            f"FI excl v2={fi['v2_excl_pct']:5.1f}% -> bip={fi['bip_excl_pct']:5.1f}% (rem {fi['remaining_v2']} -> {fi['remaining_bip']})"
        )

    print("\n=== NSC-13B: Strict A.7 10! Extremis Reset (MK.2 W=510,510 vs G2.33 Fourth-Root Bipartite) ===")
    exp_b = run_experiment_b()
    print(f"Upper clip audit ({exp_b['runtime_s']}s): {exp_b['upper_clip_audit']}")
    for rname, rdata in exp_b["resets"].items():
        print(f"\n  --- {rname} (donors={rdata['n_donors']}, targets={rdata['n_targets']}) ---")
        for fam, f in rdata["families"].items():
            print(
                f"    {fam}: actual_min={f['actual_min_W']:4d} | "
                f"MK2 min={f['mk2_min']:4d}, whole_ls2={f['mk2_whole_ls2']:5d}, mod5={str(f['mk2_mod5_ls2']):>5s} | "
                f"G233_bip min={f['bip_min']:4d} ({f['bip_exact_pct_at_min']:6.2f}%), "
                f"whole_ls2={f['bip_whole_ls2']:5d}, whole_m4={f['bip_whole_m4']:5d}, mod5={str(f['bip_mod5_ls2']):>5s}"
            )
        if rdata["edge_turnover"]:
            print(f"  Edge turnover on Delta=720: {rdata['edge_turnover']}")

    out = {
        "script": "nsc13_bipartite_gap_placement_and_a7_reset_hardening.py",
        "total_runtime_s": round(time.time() - t0, 2),
        "experiment_a_gap_placement_windows": exp_a,
        "experiment_b_strict_a7_10fact_reset": exp_b,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"\nSaved receipt to {OUT_JSON} (total {out['total_runtime_s']}s)")


if __name__ == "__main__":
    main()
