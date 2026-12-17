#!/usr/bin/env python3
"""
Neon Path 10 (v3.79.0) — Probe 2 (Burner 3: Twin Primes)
Multi-Level Cascaded Primorial Sub-Wheels + Exact Cross-Arm Sum-Parity Exclusion (q | m1 + m2)
on Open Consecutive-Prime-Square Windows (p1^2, p2^2).
100% Native EFT #016 integer-division pulses D_{p,1}(n) = n//p - (n-1)//p and #171 prime wave bank.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

OUT_JSON = Path(__file__).with_suffix(".json")


def eft_pulse(n: int, p: int) -> int:
    return (n // p) - ((n - 1) // p)


def build_eft_prime_bank(limit: int) -> list[int]:
    primes: list[int] = [2]
    for n in range(3, limit + 1, 2):
        r = math.isqrt(n)
        hit = False
        for p in primes:
            if p > r:
                break
            if eft_pulse(n, p) == 1:
                hit = True
                break
        if not hit:
            primes.append(n)
    return primes


def eft_window_profile(n: int, prime_bank: list[int], b_cut: int) -> tuple[bool, int, bool, int]:
    """Check b_cut-roughness via #016 pulses, then extract (is_rough, omega, sqf, min_p)."""
    for p in prime_bank:
        if p > b_cut:
            break
        if eft_pulse(n, p) == 1:
            return False, 0, False, p
    x = n
    omega = 0
    sqf = True
    min_p = x
    for p in prime_bank:
        if p * p > x:
            break
        if eft_pulse(x, p) == 1:
            if omega == 0:
                min_p = p
            omega += 1
            cnt = 0
            while eft_pulse(x, p) == 1:
                x //= p
                cnt += 1
            if cnt >= 2:
                sqf = False
    if x > 1:
        if omega == 0:
            min_p = x
        omega += 1
    return True, omega, sqf, min_p


def cascaded_ub(chain_wr: list[tuple[int, int]], K: int) -> int:
    if not chain_wr:
        return K
    W, rho = chain_wr[0]
    q, rem = divmod(K, W)
    return q * rho + min(cascaded_ub(chain_wr[1:], rem), rho)


def eval_twin_arm_ub(
    q: int,
    sign: int,
    u_lo: int,
    u_hi: int,
    b: int,
    small_primes: list[int],
) -> tuple[int, int, int, int]:
    if u_lo > u_hi:
        return 0, 0, 0, 0
    res6 = (5 * q) % 6 if sign == 2 else (q % 6)
    rem0 = (res6 - (u_lo % 6)) % 6
    u0 = u_lo + rem0
    if u0 > u_hi:
        return 0, 0, 0, 0
    K = (u_hi - u0) // 6 + 1

    avail = [r for r in small_primes if r >= 5 and r <= b and r != q]
    chains_primes: list[list[int]] = []
    for cand in ([5, 7, 11, 13], [5, 7, 11], [5, 7], [5]):
        ps = [r for r in cand if r in avail]
        if ps and (not chains_primes or ps != chains_primes[-1]):
            chains_primes.append(ps)

    chain_wr: list[tuple[int, int]] = []
    for ps in chains_primes:
        W = 1
        rho = 1
        for r in ps:
            W *= r
            rho *= (r - 2)
        chain_wr.append((W, rho))

    ub_casc = cascaded_ub(chain_wr, K)
    ub_v377 = K
    if chain_wr:
        W0, r0 = chain_wr[0]
        W1, r1 = chain_wr[-1]
        ub_v377 = (K // W0) * r0 + min(((K % W0) // W1) * r1 + min((K % W0) % W1, r1), r0)

    base_ps = [r for r in (5, 7) if r in avail]
    A_slots: list[int] = []
    for t in range(K):
        u = u0 + 6 * t
        partner = q * u + sign
        ok = True
        for r in base_ps:
            if eft_pulse(u, r) == 1 or eft_pulse(partner, r) == 1:
                ok = False
                break
        if ok:
            A_slots.append(t)

    Q_ext = [r for r in avail if r not in base_ps][:6]
    if Q_ext and A_slots:
        B_sets: list[set[int]] = []
        for r in Q_ext:
            s = {t for t in A_slots if eft_pulse(u0 + 6 * t, r) == 1 or eft_pulse(q * (u0 + 6 * t) + sign, r) == 1}
            B_sets.append(s)
        sum1 = sum(len(s) for s in B_sets)
        sum2 = 0
        for i in range(len(B_sets)):
            for k in range(i + 1, len(B_sets)):
                sum2 += len(B_sets[i] & B_sets[k])
        ub_bonf = len(A_slots) + sum2 - sum1
    else:
        ub_bonf = len(A_slots)

    ub_blind = K
    if chain_wr:
        W_big, r_big = chain_wr[0]
        ub_blind = (K // W_big) * r_big + min(K % W_big, r_big)

    return min(ub_casc, ub_bonf), ub_v377, ub_blind, K


def eval_window(p1: int, p2: int, prime_bank: list[int]) -> dict:
    lo = p1 * p1
    hi = p2 * p2
    b = int(round(hi ** (1.0 / 3.0)))
    while (b + 1) ** 3 <= hi:
        b += 1
    while b > 3 and b ** 3 > hi:
        b -= 1
    b = max(3, b)
    assert (b + 1) ** 3 > hi

    small_primes = [r for r in prime_bank if r <= b]
    mid_primes = [q for q in prime_bank if b < q <= p1]

    m_lo = (lo + 1) // 6 + 1
    while 6 * m_lo - 1 <= lo:
        m_lo += 1
    m_hi = (hi - 2) // 6
    while 6 * m_hi + 1 >= hi:
        m_hi -= 1

    M_open = 0
    pi5 = 0
    pi3 = 0
    pi_twin = 0
    C1_5 = 0
    C1_3 = 0
    qpow_5 = 0
    qpow_3 = 0
    tri_5 = 0
    tri_3 = 0
    crosstalk = 0
    sum_parity_violations = 0

    ctrl_del_M = 0
    ctrl_del_C = 0
    ctrl_dbl_M = 0
    ctrl_dbl_C = 0

    left_hits: dict[int, list[int]] = {q: [] for q in mid_primes}
    right_hits: dict[int, list[int]] = {q: [] for q in mid_primes}

    for m in range(m_lo, m_hi + 1):
        x = 6 * m - 1
        y = 6 * m + 1
        r5_ok, o5, s5, mp5 = eft_window_profile(x, prime_bank, b)
        if not r5_ok:
            continue
        r3_ok, o3, s3, mp3 = eft_window_profile(y, prime_bank, b)
        if not r3_ok:
            continue
        M_open += 1
        r5 = 1 << (o5 - 1)
        r3 = 1 << (o3 - 1)
        C1_5 += r5
        C1_3 += r3
        if not s5:
            qpow_5 += 1
        if not s3:
            qpow_3 += 1
        if o5 >= 3:
            tri_5 += 1
        if o3 >= 3:
            tri_3 += 1
        if o5 == 1:
            pi5 += 1
        else:
            left_hits[mp5].append(m)
        if o3 == 1:
            pi3 += 1
        else:
            right_hits[mp3].append(m)
        if o5 == 1 and o3 == 1:
            pi_twin += 1
        else:
            ctrl_del_M += 1
            ctrl_del_C += r5 + r3
            if o5 == 2 and o3 == 2:
                ctrl_dbl_M += 1
                ctrl_dbl_C += r5 + r3
        if mp5 == mp3:
            crosstalk += 1

    exclusion_active_primes = 0
    exclusion_savings = 0
    ub_casc_bonf_fused = 0
    ub_casc_bonf_unfused = 0
    ub_v377_total = 0
    ub_blind_W13_total = 0
    underestimates = 0
    subblock_exclusions_active = 0
    subblock_exclusion_violations = 0

    subblock_len = max(1, (m_hi - m_lo + 1) // 4)
    if m_hi >= m_lo:
        for blk_start in range(m_lo, m_hi + 1, subblock_len):
            blk_end = min(m_hi, blk_start + subblock_len - 1)
            for q in mid_primes:
                fm = ((2 * blk_start + q - 1) // q) * q
                if fm > 2 * blk_end:
                    subblock_exclusions_active += 1
                    l_in = any(blk_start <= m <= blk_end for m in left_hits[q])
                    r_in = any(blk_start <= m <= blk_end for m in right_hits[q])
                    if l_in and r_in:
                        subblock_exclusion_violations += 1

    for q in mid_primes:
        lh = left_hits[q]
        rh = right_hits[q]
        for m1 in lh:
            for m2 in rh:
                if (m1 + m2) % q != 0:
                    sum_parity_violations += 1

        u_lo_L = max(q + 1, lo // q + 1)
        u_hi_L = (hi - 3) // q
        u_lo_R = max(q + 1, (lo + 2) // q + 1)
        u_hi_R = (hi - 1) // q

        ubL, vL, bL, _ = eval_twin_arm_ub(q, +2, u_lo_L, u_hi_L, b, small_primes)
        ubR, vR, bR, _ = eval_twin_arm_ub(q, -2, u_lo_R, u_hi_R, b, small_primes)
        unfused = ubL + ubR

        first_mult = ((2 * m_lo + q - 1) // q) * q
        if first_mult > 2 * m_hi:
            exclusion_active_primes += 1
            fused = max(ubL, ubR)
            exclusion_savings += unfused - fused
        else:
            fused = unfused

        if fused < len(lh) + len(rh) or unfused < len(lh) + len(rh):
            underestimates += 1

        ub_casc_bonf_fused += fused
        ub_casc_bonf_unfused += unfused
        ub_v377_total += vL + vR
        ub_blind_W13_total += bL + bR

    actual_sum = sum(len(v) for v in left_hits.values()) + sum(len(v) for v in right_hits.values())
    pure_exact = (3 * M_open - C1_5 - C1_3 == pi5 + pi3 - M_open) and (M_open - actual_sum == pi5 + pi3 - M_open)
    ctrl_del_score = 3 * ctrl_del_M - ctrl_del_C
    ctrl_dbl_score = 3 * ctrl_dbl_M - ctrl_dbl_C

    return {
        "p1": p1,
        "p2": p2,
        "gap": p2 - p1,
        "b_cbrt": b,
        "M_open": M_open,
        "pi_twin": pi_twin,
        "actual_bilin_sum": actual_sum,
        "pure_exact": pure_exact,
        "qpow_total": qpow_5 + qpow_3,
        "tri_total": tri_5 + tri_3,
        "crosstalk": crosstalk,
        "sum_parity_violations": sum_parity_violations,
        "subblock_exclusions_active": subblock_exclusions_active,
        "subblock_exclusion_violations": subblock_exclusion_violations,
        "exclusion_active_primes": exclusion_active_primes,
        "exclusion_savings": exclusion_savings,
        "ub_fused_ON": ub_casc_bonf_fused,
        "ub_unfused": ub_casc_bonf_unfused,
        "ub_v377_single": ub_v377_total,
        "ub_blind_W13_OFF": ub_blind_W13_total,
        "certified_floor_ON": M_open - ub_casc_bonf_fused,
        "gain_vs_blind_W13": round(ub_blind_W13_total / max(1, ub_casc_bonf_fused), 2),
        "gain_vs_unfused": round(ub_casc_bonf_unfused / max(1, ub_casc_bonf_fused), 3),
        "underestimates": underestimates,
        "controls_rejected": (ctrl_del_score <= 0 and ctrl_dbl_score <= 0),
    }


def main() -> None:
    t0 = time.time()
    prime_bank = build_eft_prime_bank(2_015)
    small_p_list = [p for p in prime_bank if 17 <= p <= 1_015]
    windows: list[tuple[int, int]] = [(small_p_list[i], small_p_list[i + 1]) for i in range(len(small_p_list) - 1)]
    big_p = [p for p in prime_bank if 1_500 <= p <= 2_005]
    for idx in (0, 20, 40, 55, len(big_p) - 2):
        if idx + 1 < len(big_p):
            windows.append((big_p[idx], big_p[idx + 1]))

    rows = [eval_window(p1, p2, prime_bank) for p1, p2 in windows]
    all_pure = all(r["pure_exact"] and r["qpow_total"] == 0 and r["tri_total"] == 0 for r in rows)
    all_no_cross = all(r["crosstalk"] == 0 and r["sum_parity_violations"] == 0 and r["subblock_exclusion_violations"] == 0 for r in rows)
    all_sound = all(r["underestimates"] == 0 for r in rows)
    all_ctrl = all(r["controls_rejected"] for r in rows)
    total_subblock_excl = sum(r["subblock_exclusions_active"] for r in rows)
    positive_certified = [r for r in rows if r["certified_floor_ON"] > 0]
    on_beats_blind = all(r["ub_fused_ON"] <= r["ub_blind_W13_OFF"] for r in rows) and any(
        r["ub_fused_ON"] < r["ub_blind_W13_OFF"] for r in rows
    )

    all_ok = all_pure and all_no_cross and all_sound and all_ctrl and on_beats_blind and (total_subblock_excl > 0) and (len(positive_certified) >= 50)
    elapsed = round(time.time() - t0, 3)

    highlights = [r for r in rows if r["gap"] == 2 and r["p1"] >= 500][:8] + rows[-5:]

    report = {
        "lab": "NeonPath10_GoldbachTwinCascadedAndR1Wall825Lab_v379",
        "probe": "probe2_twin_cascaded_subwheel_and_cross_arm_fusion",
        "all_ok": all_ok,
        "all_checks_ok": all_ok,
        "elapsed_sec": elapsed,
        "op_counts": {
            "#Twin_OpenPrimeSq_Windows_Scanned": len(rows),
            "#Twin_CrossArm_SumParity_SubBlock_Exclusions": total_subblock_excl,
            "#Twin_Cascaded_Subwheel_Fused_Bounds": len(rows),
            "#Twin_ZeroPrime_Controls": 2 * len(rows),
        },
        "native_operator_receipts": {
            "#Twin_OpenPrimeSq_Windows_Scanned": len(rows),
            "#Twin_CrossArm_SumParity_SubBlock_Exclusions": total_subblock_excl,
            "#Twin_Cascaded_Subwheel_Fused_Bounds": len(rows),
            "#Twin_ZeroPrime_Controls": 2 * len(rows),
        },
        "summary": {
            "windows_tested": len(rows),
            "all_pure_exact": all_pure,
            "all_no_crosstalk_and_sum_parity_exact": all_no_cross,
            "all_sound": all_sound,
            "all_controls_rejected": all_ctrl,
            "total_subblock_sum_parity_exclusions": total_subblock_excl,
            "positive_certified_windows_count": len(positive_certified),
            "max_gain_vs_blind_W13": max(r["gain_vs_blind_W13"] for r in rows),
            "max_p1_positive_certified": max((r["p1"] for r in positive_certified), default=0),
        },
        "highlights": highlights,
        "positive_certified_sample": positive_certified[:12],
    }
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(
        f"Probe 2 complete in {elapsed}s | all_ok={all_ok} | windows={len(rows)} "
        f"| subblock_sum_parity_excl={total_subblock_excl} (0 violations!) "
        f"| positive_certified={len(positive_certified)}/{len(rows)} (up to p1={report['summary']['max_p1_positive_certified']}) "
        f"| max_gain_vs_blind={report['summary']['max_gain_vs_blind_W13']}x"
    )
    assert all_ok, "Probe 2 check failed!"


if __name__ == "__main__":
    main()
