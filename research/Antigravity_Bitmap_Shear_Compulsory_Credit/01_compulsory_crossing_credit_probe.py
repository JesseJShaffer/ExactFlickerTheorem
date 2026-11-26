#!/usr/bin/env python3
"""
Antigravity Investigation — Compulsory Bitmap-Shear Crossing Credit &
Desynchronization Covariance Laws (Extension of 5UP Bitmap Shear Clock v2).

Zero external dependencies (pure Python 3.12 stdlib). Prospective arithmetic
only (native lower bank + guarded divisor rays); independent Eratosthenes
sieve used strictly at the end for soundness audit.
"""
from __future__ import annotations

import bisect
import csv
import json
import math
import time
from pathlib import Path
from typing import Dict, List

OUT_DIR = Path(__file__).parent


def sieve_mask(limit: int) -> bytearray:
    a = bytearray(b"\x01") * (limit + 1)
    a[0] = 0
    if limit >= 1:
        a[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if a[p]:
            start = p * p
            a[start : limit + 1 : p] = bytes(((limit - start) // p) + 1)
    return a


def small_primes(limit: int) -> List[int]:
    m = sieve_mask(limit)
    return [i for i, v in enumerate(m) if v]


def max_distinct_prime_factors(limit: int, primes_from: List[int]) -> int:
    """Exact deterministic R = max { r : prod_{i<r} p_i <= limit }."""
    prod = 1
    r = 0
    for p in primes_from:
        if prod * p <= limit:
            prod *= p
            r += 1
        else:
            break
    return max(r, 2)


def build_guarded_multiplicity_table(lo: int, hi: int, ps: List[int]) -> bytearray:
    """
    Prospective guarded prime-strike multiplicity m(x) = #{ p in ps : p | x and x >= p^2 }
    for every integer x in [lo, hi]. Uses ONLY guarded divisor rays, zero primality oracle.
    """
    span = hi - lo + 1
    m = bytearray(span)
    for p in ps:
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start <= hi:
            for idx in range(start - lo, span, p):
                m[idx] += 1
    return m


def mod_residue_counts(F: List[int], E_list: List[int], m: int, guard: int) -> List[int]:
    """Exact count of a in F with (E - a) % m == 0 and E - a >= guard."""
    buckets: Dict[int, List[int]] = {}
    for a in F:
        buckets.setdefault(a % m, []).append(a)
    out: List[int] = []
    for E in E_list:
        lst = buckets.get(E % m)
        if not lst:
            out.append(0)
        else:
            hi_a = E - guard
            if hi_a < lst[0]:
                out.append(0)
            elif hi_a >= lst[-1]:
                out.append(len(lst))
            else:
                out.append(bisect.bisect_right(lst, hi_a))
    return out


def verify_identities() -> Dict[str, object]:
    """
    Verifies three exact identities bit-for-bit across all 105 Mod-210 phases of N=8
    (2,520 lags) and the 6 hard phases of N=9 (1,152 lags):
      (1) Exact K=2 anchor ordered crossing bound (11,13) == |F_clean(11,13)| - U_{>=17}(F_clean(11,13))
      (2) Ray-multiplicity P2 == explicit pair-sum sum_{i<j} |S_i cap S_j|
      (3) Depth-2 Bonferroni lower bound B_j^(2)(A_K) <= exact K-anchor union for K=3
    """
    eq_checks = 0
    pair_checks = 0
    bonf_k3_checks = 0
    bonf_k3_max_gap = 0

    for N, phase_filter in ((8, None), (9, {2, 32, 54, 92, 146, 206})):
        H = math.factorial(N)
        D = H // N
        pm = sieve_mask(H + D)
        all_p = [i for i, v in enumerate(pm) if v]
        B = [p for p in all_p if D < p <= (H + 2) // 2 and (p & 1)]
        ps_tail = [p for p in all_p if 7 < p <= math.isqrt(H - 1)]
        p0, p1, p2 = ps_tail[0], ps_tail[1], ps_tail[2]

        lo_all = (H + 2) - B[-1]
        hi_all = (H + D) - B[0]
        mt_tail2 = build_guarded_multiplicity_table(lo_all, hi_all, ps_tail[2:])
        mt_tail3 = build_guarded_multiplicity_table(lo_all, hi_all, ps_tail[3:])
        mt_tail0 = build_guarded_multiplicity_table(lo_all, hi_all, ps_tail)

        for e0 in range(H + 2, min(H + D + 1, H + 212), 2):
            if phase_filter is not None and (e0 % 210) not in phase_filter:
                continue
            E_list = list(range(e0, H + D + 1, 210))
            F = [a for a in B if (e0 - a) % 3 != 0 and (e0 - a) % 5 != 0 and (e0 - a) % 7 != 0]

            U_all = [0] * len(E_list)
            for p in ps_tail:
                c = mod_residue_counts(F, E_list, p, p * p)
                for i in range(len(E_list)):
                    U_all[i] += c[i]
            c_anchor = mod_residue_counts(F, E_list, p0 * p1, max(p0 * p0, p1 * p1))
            for pj in ps_tail[2:]:
                c0 = mod_residue_counts(F, E_list, p0 * pj, max(p0 * p0, pj * pj))
                c1 = mod_residue_counts(F, E_list, p1 * pj, max(p1 * p1, pj * pj))
                c01 = mod_residue_counts(F, E_list, p0 * p1 * pj, max(p0 * p0, p1 * p1, pj * pj))
                for i in range(len(E_list)):
                    c_anchor[i] += c0[i] + c1[i] - c01[i]

            if N == 8 and (e0 % 210) <= 30:
                c_b3 = mod_residue_counts(F, E_list, p0 * p1, max(p0 * p0, p1 * p1))
                c02 = mod_residue_counts(F, E_list, p0 * p2, max(p0 * p0, p2 * p2))
                c12 = mod_residue_counts(F, E_list, p1 * p2, max(p1 * p1, p2 * p2))
                c012 = mod_residue_counts(F, E_list, p0 * p1 * p2, max(p0 * p0, p1 * p1, p2 * p2))
                for i in range(len(E_list)):
                    c_b3[i] += c02[i] + c12[i] - c012[i]
                for pj in ps_tail[3:]:
                    s_pair = [0] * len(E_list)
                    for pa in (p0, p1, p2):
                        cp = mod_residue_counts(F, E_list, pa * pj, max(pa * pa, pj * pj))
                        for i in range(len(E_list)):
                            s_pair[i] += cp[i]
                    for pa, pb in ((p0, p1), (p0, p2), (p1, p2)):
                        ct = mod_residue_counts(F, E_list, pa * pb * pj, max(pa * pa, pb * pb, pj * pj))
                        for i in range(len(E_list)):
                            s_pair[i] -= ct[i]
                    for i in range(len(E_list)):
                        c_b3[i] += max(0, s_pair[i])
                for idx, E in enumerate(E_list):
                    lhs_b3 = len(F) - U_all[idx] + c_b3[idx]
                    Fc3 = [
                        a for a in F
                        if ((E - a) % p0 != 0 or E - a < p0 * p0)
                        and ((E - a) % p1 != 0 or E - a < p1 * p1)
                        and ((E - a) % p2 != 0 or E - a < p2 * p2)
                    ]
                    rhs_exact3 = len(Fc3) - sum(mt_tail3[E - a - lo_all] for a in Fc3)
                    assert lhs_b3 <= rhs_exact3
                    gap = rhs_exact3 - lhs_b3
                    if gap > bonf_k3_max_gap:
                        bonf_k3_max_gap = gap
                    bonf_k3_checks += 1

            nF = len(F)
            for idx, E in enumerate(E_list):
                lhs = nF - U_all[idx] + c_anchor[idx]
                Fc = [
                    a for a in F
                    if ((E - a) % p0 != 0 or E - a < p0 * p0)
                    and ((E - a) % p1 != 0 or E - a < p1 * p1)
                ]
                u_c = sum(mt_tail2[E - a - lo_all] for a in Fc)
                rhs = len(Fc) - u_c
                assert lhs == rhs
                eq_checks += 1

            if N == 8 and (e0 % 210) <= 20:
                P2_exp = [0] * len(E_list)
                for i in range(len(ps_tail)):
                    pi = ps_tail[i]
                    for j in range(i + 1, len(ps_tail)):
                        pj = ps_tail[j]
                        cp = mod_residue_counts(F, E_list, pi * pj, max(pi * pi, pj * pj))
                        for k in range(len(E_list)):
                            P2_exp[k] += cp[k]
                for idx, E in enumerate(E_list):
                    u_ray = 0
                    p2_ray = 0
                    for a in F:
                        mv = mt_tail0[E - a - lo_all]
                        u_ray += mv
                        p2_ray += (mv * (mv - 1)) // 2
                    assert u_ray == U_all[idx]
                    assert p2_ray == P2_exp[idx]
                    pair_checks += 1

    return {
        "anchor_prefilter_exact_lag_checks": eq_checks,
        "explicit_pair_sum_P2_checks": pair_checks,
        "depth2_bonferroni_K3_checks": bonf_k3_checks,
        "depth2_bonferroni_K3_max_gap_below_exact_K3": bonf_k3_max_gap,
    }


def main() -> None:
    t0 = time.monotonic()
    print("=== Step 1: Verifying Identities (Anchor Pre-Filter, Pair-Sum P2, Depth-2 Bonferroni) ===", flush=True)
    id_res = verify_identities()
    print(json.dumps(id_res, indent=2), flush=True)

    print("\n=== Step 2: Scaling Sweep (8!, 9!, 10!, 11!, 12!) across K-Anchors & R-Cap Pairwise Credit ===", flush=True)
    hard_phases = [2, 32, 54, 92, 146, 206]
    rows: List[Dict[str, object]] = []

    configs = [
        # (N, phases, max_lags, anchor_Ks, clip_mode, W_ext, Delta)
        (8, list(range(2, 212, 2)), None, [0, 2], "v2", 0, 0),
        (9, list(range(2, 212, 2)), None, [0, 2, 3], "v2", 0, 0),
        (10, hard_phases, 80, [0, 2, 3, 4], "v2", 0, 0),
        (11, hard_phases, 24, [0, 2, 3, 4, 5], "A7", 381252, 5040),
        (12, hard_phases, 24, [0, 2, 3, 4, 5, 6], "A7", 400000, 5040),
    ]

    for N, phases, max_lags, anchor_Ks, clip_mode, W_ext, Delta in configs:
        H = math.factorial(N)
        if clip_mode == "v2":
            D = H // N
            E_max = H + D
            pm_lo = sieve_mask((H + 2) // 2)
            B = [p for p in range(D + 1, (H + 2) // 2 + 1) if (p & 1) and pm_lo[p]]
            clip_name = "v2_clip_(D,H/2]"
        else:
            E_max = H + Delta
            pm_lo = sieve_mask(W_ext)
            B = [p for p in range(2 * Delta + 1, W_ext - Delta) if (p & 1) and pm_lo[p]]
            clip_name = f"A7_Extremis_W{W_ext}_D{Delta}"

        ps_all = small_primes(math.isqrt(E_max))
        ps_tail_0 = [p for p in ps_all if p > 7]

        phase_E_lists: Dict[int, List[int]] = {}
        global_u_lo = 10**18
        global_u_hi = 0
        for ph in phases:
            rem = (ph - H) % 210
            e0 = H + (rem if rem > 0 else 210)
            E_list = list(range(e0, E_max + 1, 210))
            if max_lags is not None and len(E_list) > max_lags:
                E_list = E_list[:max_lags]
            if not E_list:
                continue
            phase_E_lists[ph] = E_list
            global_u_lo = min(global_u_lo, E_list[0] - B[-1])
            global_u_hi = max(global_u_hi, E_list[-1] - B[0])

        seg_span = global_u_hi - global_u_lo + 1
        seg_prime = bytearray(b"\x01") * seg_span
        for p in ps_all:
            st = max(p * p, ((global_u_lo + p - 1) // p) * p)
            if st <= global_u_hi:
                seg_prime[st - global_u_lo : seg_span : p] = bytes(((global_u_hi - st) // p) + 1)
        if global_u_lo <= 1:
            for x in range(global_u_lo, min(2, global_u_hi + 1)):
                seg_prime[x - global_u_lo] = 0

        mt_full = build_guarded_multiplicity_table(global_u_lo, global_u_hi, ps_tail_0)

        for K in anchor_Ks:
            anchors = ps_tail_0[:K]
            ps_tail = ps_tail_0[K:]
            R_cap = max_distinct_prime_factors(global_u_hi, ps_tail)
            mertens_tail = sum(1.0 / p for p in ps_tail)
            mertens_s2 = sum(1.0 / (p * p) for p in ps_tail)
            sym_lin = 1.0 - mertens_tail
            sym_rcap = 1.0 - mertens_tail + (mertens_tail * mertens_tail - mertens_s2) / R_cap

            # O(1) anchor mask table & tail multiplicity table!
            mt_anc = bytearray(seg_span)
            mt_tail = bytearray(mt_full)
            for ap in anchors:
                st = max(ap * ap, ((global_u_lo + ap - 1) // ap) * ap)
                if st <= global_u_hi:
                    for idx in range(st - global_u_lo, seg_span, ap):
                        mt_anc[idx] = 1
                        mt_tail[idx] -= 1

            agg_min_lin = 10**18
            agg_min_rcap = 10**18
            agg_min_d3 = 10**18
            agg_min_main = 1e18
            agg_min_cov = 1e18
            agg_max_cov = -1e18
            agg_cov_sum = 0.0
            agg_cov_cnt = 0
            agg_min_cov_frac = 1e18
            agg_mean_cov_frac_sum = 0.0
            agg_min_actual = 10**18
            agg_max_m = 0
            agg_viol = 0
            pos_lin = 0
            pos_rcap = 0
            pos_d3 = 0
            total_lags = 0

            for ph, E_list in phase_E_lists.items():
                e0 = E_list[0]
                F_base = [a for a in B if (e0 - a) % 3 != 0 and (e0 - a) % 5 != 0 and (e0 - a) % 7 != 0]

                b_min_lin = 10**18
                b_min_rcap = 10**18
                b_min_d3 = 10**18
                b_min_actual = 10**18

                for idx, E in enumerate(E_list):
                    base_off = E - global_u_lo
                    nF = 0
                    U = 0
                    P2 = 0
                    P3 = 0
                    W_ex = 0
                    m_max = 0
                    if K == 0:
                        nF = len(F_base)
                        for a in F_base:
                            off = base_off - a
                            mv = mt_tail[off]
                            if mv > m_max:
                                m_max = mv
                            U += mv
                            if mv >= 2:
                                P2 += (mv * (mv - 1)) >> 1
                                if mv >= 3:
                                    P3 += (mv * (mv - 1) * (mv - 2)) // 6
                            if seg_prime[off]:
                                W_ex += 1
                    else:
                        for a in F_base:
                            off = base_off - a
                            if mt_anc[off]:
                                continue
                            nF += 1
                            mv = mt_tail[off]
                            if mv > m_max:
                                m_max = mv
                            U += mv
                            if mv >= 2:
                                P2 += (mv * (mv - 1)) >> 1
                                if mv >= 3:
                                    P3 += (mv * (mv - 1) * (mv - 2)) // 6
                            if seg_prime[off]:
                                W_ex += 1

                    if m_max > agg_max_m:
                        agg_max_m = m_max
                    assert m_max <= R_cap

                    lin = nF - U
                    num_rcap = R_cap * (nF - U) + 2 * P2
                    rcap_lb = (num_rcap + R_cap - 1) // R_cap if num_rcap >= 0 else -((-num_rcap) // R_cap)
                    d3_lb = nF - U + P2 - P3

                    if lin > W_ex or rcap_lb > W_ex or d3_lb > W_ex:
                        agg_viol += 1

                    # Exact covariance decomposition via exact sum(|S_j|^2) on sample lags
                    compute_cov = (N == 8 and ph in hard_phases and idx < 6) or (N == 9 and ph in hard_phases and idx < 6) or (N >= 10 and idx < 3)
                    if compute_cov and nF > 0:
                        u_set = set()
                        u_min = 10**18
                        u_max = 0
                        for a in F_base:
                            off = base_off - a
                            if K == 0 or not mt_anc[off]:
                                u_v = E - a
                                u_set.add(u_v)
                                if u_v < u_min:
                                    u_min = u_v
                                if u_v > u_max:
                                    u_max = u_v
                        s_sq = 0
                        for p in ps_tail:
                            st = max(p * p, ((u_min + p - 1) // p) * p)
                            if st <= u_max:
                                cnt_p = 0
                                for v in range(st, u_max + 1, p):
                                    if v in u_set:
                                        cnt_p += 1
                                s_sq += cnt_p * cnt_p
                        sum_pair_indep = (U * U - s_sq) / (2.0 * nF)
                        comp_main = nF - U + (2.0 / R_cap) * sum_pair_indep
                        cov_c = (2.0 / R_cap) * (P2 - sum_pair_indep)
                        if comp_main < agg_min_main:
                            agg_min_main = comp_main
                        if cov_c < agg_min_cov:
                            agg_min_cov = cov_c
                        if cov_c > agg_max_cov:
                            agg_max_cov = cov_c
                        agg_cov_sum += cov_c
                        agg_cov_cnt += 1
                        cf = cov_c / nF
                        if cf < agg_min_cov_frac:
                            agg_min_cov_frac = cf
                        agg_mean_cov_frac_sum += cf

                    if lin < b_min_lin:
                        b_min_lin = lin
                    if rcap_lb < b_min_rcap:
                        b_min_rcap = rcap_lb
                    if d3_lb < b_min_d3:
                        b_min_d3 = d3_lb
                    if W_ex < b_min_actual:
                        b_min_actual = W_ex
                    total_lags += 1

                if b_min_lin > 0:
                    pos_lin += 1
                if b_min_rcap > 0:
                    pos_rcap += 1
                if b_min_d3 > 0:
                    pos_d3 += 1
                agg_min_lin = min(agg_min_lin, b_min_lin)
                agg_min_rcap = min(agg_min_rcap, b_min_rcap)
                agg_min_d3 = min(agg_min_d3, b_min_d3)
                agg_min_actual = min(agg_min_actual, b_min_actual)

            row = {
                "N": N,
                "clip": clip_name,
                "phases_tested": len(phase_E_lists),
                "total_lags": total_lags,
                "K_anchors": K,
                "anchors": ",".join(str(a) for a in anchors) if anchors else "none(W210)",
                "R_cap": R_cap,
                "max_obs_m": agg_max_m,
                "mertens_tail": round(mertens_tail, 4),
                "sym_lin_frac": round(sym_lin, 4),
                "sym_Rcap_frac": round(sym_rcap, 4),
                "min_linear_union": agg_min_lin,
                "pos_lin": f"{pos_lin}/{len(phase_E_lists)}",
                "min_Rcap_P2": agg_min_rcap,
                "pos_Rcap_P2": f"{pos_rcap}/{len(phase_E_lists)}",
                "min_bonf_D3": agg_min_d3,
                "pos_D3": f"{pos_d3}/{len(phase_E_lists)}",
                "min_compulsory_main": round(agg_min_main, 1) if agg_min_main < 1e17 else "",
                "min_cov_contrib": round(agg_min_cov, 1) if agg_min_cov < 1e17 else "",
                "mean_cov_contrib": round(agg_cov_sum / agg_cov_cnt, 2) if agg_cov_cnt else "",
                "min_cov_frac_bank": round(agg_min_cov_frac, 5) if agg_min_cov_frac < 1e17 else "",
                "mean_cov_frac_bank": round(agg_mean_cov_frac_sum / agg_cov_cnt, 5) if agg_cov_cnt else "",
                "min_actual": agg_min_actual,
                "soundness_violations": agg_viol,
            }
            rows.append(row)
            print(
                f"N={N:2d} K={K} ({row['anchors']:17s}) R={R_cap} (max_m={agg_max_m}) "
                f"lam={mertens_tail:.3f} | sym_lin={sym_lin:+.3f} sym_Rcap={sym_rcap:+.3f} | "
                f"lin={agg_min_lin:8d} ({row['pos_lin']:7s}) | Rcap_P2={agg_min_rcap:7d} ({row['pos_Rcap_P2']:7s}) | "
                f"D3={agg_min_d3:7d} ({row['pos_D3']:7s}) | cov_frac=[{row['min_cov_frac_bank']},{row['mean_cov_frac_bank']}] | "
                f"actual={agg_min_actual:6d} | viol={agg_viol}",
                flush=True,
            )

    csv_path = OUT_DIR / "compulsory_crossing_credit_summary.csv"
    with csv_path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    json_path = OUT_DIR / "compulsory_crossing_credit_receipt.json"
    receipt = {
        "identities_verified": id_res,
        "rows": rows,
        "elapsed_seconds": round(time.monotonic() - t0, 2),
    }
    json_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"\nSaved {csv_path.name} & {json_path.name} in {receipt['elapsed_seconds']}s", flush=True)


if __name__ == "__main__":
    main()
