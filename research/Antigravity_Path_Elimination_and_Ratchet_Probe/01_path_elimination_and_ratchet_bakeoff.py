#!/usr/bin/env python3
"""
01_path_elimination_and_ratchet_bakeoff.py
Pure-stdlib (zero numpy) zero-approximation verification of:
  [1] Route A1 (V_b^{child}): exact |G|, |H|, |V_b| vs 1D ALL_semi(E) across E00..E10
  [2] Route A4 Reset-Circle Parseval AC tail vs DC mass
  [3] Fixed-k Anchor Forest uncredited Mertens tail crossovers
  [4] Fixed-h full-shell Laguerre-Samuelson (ls2) asymptotic failure regimes
  [5] Burau on screened carrier K_B(M): P3-E07 (Max-Gap) vs P3-E08 (Gap-Energy)
  [6] R025/R027 Core Margin (S_z - U_z == PP - SS) across all 6 mod-12 rails
  [7] H6 BS-2 / BS-3 Growing-Cutoff (z = E^{1/(R+1)}, R=2..7) Survival Bake-Off
  [8] Jesse's 4-Line Anchor MUR Ratchet (+2, +4, -2, +4, +4, -2, ...):
      - Exact bijective coverage of all evens >= N!
      - 4-rail activation on E00/E06 vs disjoint 2-rail split on A_k - 2 (E04/E10) & A_k + 2 (E08/E02)
      - 0% external LPF persistence across every step (+2, +4, -2)
      - Exact zero-retest twin/cousin carryover from A_k -> (A_k - 2, A_k + 2) -> A_{k+1}
      - Short-lag var/mean and ls2 comparison across all 6 rails and anchor trios
"""
from __future__ import annotations
from array import array
from bisect import bisect_left, bisect_right
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import time

C2_TWIN_PRIME = 0.6601618158468696


def build_sieve(n_max: int):
    t0 = time.time()
    spf = array("I", range(n_max + 1))
    spf[0] = 0
    spf[1] = 0
    limit = math.isqrt(n_max)
    for i in range(2, limit + 1):
        if spf[i] == i:
            for m in range(i * i, n_max + 1, i):
                if spf[m] == m:
                    spf[m] = i
    is_p = bytearray(n_max + 1)
    primes = []
    for x in range(2, n_max + 1):
        if spf[x] == x:
            is_p[x] = 1
            primes.append(x)
    return spf, is_p, primes, time.time() - t0


def test_route_a1(E: int, is_p: bytearray, primes: list[int]) -> dict:
    b = math.isqrt(E - 5) // 2
    Q = math.isqrt(E - 5)
    A = 120 * ((E - 5) // 480)
    lo_i = bisect_left(primes, 5)
    hi_i = bisect_left(primes, A)
    G_cnt = 0
    for i in range(lo_i, hi_i):
        a = primes[i]
        if E % a != 0 and is_p[E - a]:
            G_cnt += 1
    q_lo = bisect_left(primes, b + 1)
    q_hi = bisect_right(primes, Q)
    all_semi = 0
    H_cnt = 0
    for qi_idx in range(q_lo, q_hi):
        q = primes[qi_idx]
        if E % q == 0:
            continue
        r_min = max(q, (E - A) // q + 1)
        r_max = (E - 5) // q
        if r_min > r_max:
            continue
        ri_lo = bisect_left(primes, r_min)
        ri_hi = bisect_right(primes, r_max)
        for ri in range(ri_lo, ri_hi):
            r = primes[ri]
            if E % r == 0:
                continue
            all_semi += 1
            a_cand = E - q * r
            if is_p[a_cand] and E % a_cand != 0:
                H_cnt += 1
    Vb = G_cnt + H_cnt
    return {
        "E": E,
        "rail": f"E{E % 12:02d}",
        "G": G_cnt,
        "H": H_cnt,
        "Vb": Vb,
        "ALL_semi": all_semi,
        "ratio": round(all_semi / Vb, 4) if Vb else None,
        "pass": all_semi < Vb,
    }


def test_route_a4_parseval(H_list: list[int], primes: list[int]) -> list[dict]:
    out = []
    for H in H_list:
        X = H // 2
        C_size = bisect_left(primes, 3 * H // 4) - bisect_left(primes, H // 4)
        dc = (C_size * C_size) / X
        ac_tail = C_size - dc
        out.append({
            "H": H,
            "X": X,
            "C_size": C_size,
            "DC": round(dc, 2),
            "Parseval_AC_tail": round(ac_tail, 2),
            "tail_over_DC": round(ac_tail / dc, 3),
            "pass": ac_tail < dc,
        })
    return out


def test_fixed_anchor_forest_crossovers(primes: list[int]) -> list[dict]:
    out = []
    for label, start_p in [
        ("1-anchor (11; tail>=13)", 13),
        ("2-anchor (11,13; tail>=17)", 17),
        ("3-anchor (11..17; tail>=19)", 19),
        ("4-anchor (11..19; tail>=23)", 23),
        ("5-anchor (11..23; tail>=29)", 29),
    ]:
        s = 0.0
        cross_q = None
        for p in primes:
            if p >= start_p:
                s += 1.0 / p
                if s > 1.0:
                    cross_q = p
                    break
        out.append({
            "anchors": label,
            "tail_gt_1_at_q": cross_q,
            "approx_H": cross_q * cross_q if cross_q else None,
        })
    return out


def test_ls2_fixed_h_crossovers() -> list[dict]:
    out = []
    for name, h in [("h=210 (7#)", 210), ("h=2310 (11#)", 2310), ("h=30030 (13#)", 30030), ("h=510510 (17#)", 510510)]:
        fail_N = None
        fail_ratio = None
        for N_f in range(10, 100000):
            logH = math.lgamma(N_f + 1)
            ratio = (2.0 * C2_TWIN_PRIME * h * (N_f / 2.0 - 1.0)) / (0.92 * (logH - math.log(2.0)) * logH)
            if ratio < 1.0:
                fail_N = N_f
                fail_ratio = round(ratio, 4)
                break
        out.append({"modulus": name, "h": h, "fails_at_N_fac": fail_N, "ratio": fail_ratio})
    return out


def test_burau_on_KB(E: int, spf: array, primes: list[int]) -> dict:
    M = E // 2
    B = math.isqrt(M)
    lo = bisect_right(primes, B)
    hi = bisect_right(primes, M)
    R_r = []
    for i in range(lo, hi):
        a = primes[i]
        if spf[E - a] > B:
            R_r.append(M - a)
    R_r.sort()
    q_hi = bisect_right(primes, math.isqrt(E - 3))
    S_r = []
    for qi in range(lo, q_hi):
        p = primes[qi]
        q_min = max(p, (M + p - 1) // p)
        q_max = (E - 3) // p
        if q_min <= q_max:
            r_lo = bisect_left(primes, q_min)
            r_hi = bisect_right(primes, q_max)
            for ri in range(r_lo, r_hi):
                S_r.append(p * primes[ri] - M)
    S_r.sort()
    pts_R = [0] + R_r + [M - 2]
    pts_S = [0] + S_r + [M - 2]
    D_R = 0
    E_R = 0
    for i in range(len(pts_R) - 1):
        d = pts_R[i + 1] - pts_R[i]
        if d > D_R:
            D_R = d
        E_R += d * d
    D_S = 0
    for i in range(len(pts_S) - 1):
        d = pts_S[i + 1] - pts_S[i]
        if d > D_S:
            D_S = d
    return {
        "E": E,
        "KB": len(R_r),
        "SM": len(S_r),
        "D_R": D_R,
        "D_S": D_S,
        "P3_E07_pass": D_S > D_R,
        "D_S_sq": D_S * D_S,
        "E_R": E_R,
        "P3_E08_pass": D_S * D_S > E_R,
    }


def test_r027_margin(E: int, spf: array, is_p: bytearray) -> dict:
    M = E // 2
    z = int(round(E ** (1.0 / 3.0)))
    while (z + 1) ** 3 <= E:
        z += 1
    while z ** 3 > E:
        z -= 1
    start = z + 1 + (z % 2)
    pp = ps = sp = ss = 0
    for a in range(start, M + 1, 2):
        if spf[a] > z:
            u = E - a
            if spf[u] > z:
                ap = is_p[a]
                up = is_p[u]
                if ap and up:
                    pp += 1
                elif ap:
                    ps += 1
                elif up:
                    sp += 1
                else:
                    ss += 1
    S_z = pp + ps
    U_z = ps + ss
    assert S_z - U_z == pp - ss
    return {
        "E": E,
        "rail": f"E{E % 12:02d}",
        "z": z,
        "PP": pp,
        "SS": ss,
        "margin": pp - ss,
        "ratio": round((pp - ss) / pp, 4) if pp else None,
    }


def test_h6_bs2_bs3_growing_cutoff(E: int, spf: array, is_p: bytearray, primes: list[int]) -> list[dict]:
    """
    Tests H6 BS-2/BS-3 with growing rough cutoff z = floor(E^{1/(R+1)}) on lower-prime carrier
    F = {a prime in [5, E/2] : spf[E-a] > z} and channels q in (z, sqrt(E)].
    Every composite u = E - a in F has <= R prime factors > z (exact R-cap!).
    """
    M = E // 2
    sqE = math.isqrt(E)
    lo_a = bisect_left(primes, 5)
    hi_a = bisect_right(primes, M)
    out = []
    for R in [2, 3, 4, 5, 6, 7]:
        z = int(E ** (1.0 / (R + 1)))
        while (z + 1) ** (R + 1) <= E:
            z += 1
        while z ** (R + 1) > E:
            z -= 1
        # Collect exact F and exact distinct-prime-divisor counts m(a) for q in (z, sqE] with q^2 <= u
        # Note: for u <= E < (z+1)^(R+1) and spf[u] > z, every distinct prime divisor q | u with q <= sqE
        # has q > z, and the number of distinct prime divisors of u with q <= sqE is <= R!
        # Wait: exact BS-2 channels S_q = {a in F : q | (E-a) and q^2 <= E-a} (guarded!).
        F_card = 0
        W_card = 0
        U_sum = 0
        P2_sum = 0
        max_m = 0
        chan_counts: dict[int, int] = {}
        for i in range(lo_a, hi_a):
            a = primes[i]
            u = E - a
            if spf[u] <= z:
                continue
            F_card += 1
            if is_p[u]:
                W_card += 1
                continue
            # Factor u via spf to get exact guarded distinct prime divisors q with q*q <= u (all > z)
            tmp = u
            m_u = 0
            while tmp > 1:
                q = spf[tmp]
                while tmp % q == 0:
                    tmp //= q
                if q * q <= u:
                    m_u += 1
                    chan_counts[q] = chan_counts.get(q, 0) + 1
            if m_u > max_m:
                max_m = m_u
            U_sum += m_u
            P2_sum += (m_u * (m_u - 1)) // 2
        assert max_m <= R, f"R-cap violated: max_m={max_m} > R={R}"
        bs2_floor_num = R * (F_card - U_sum) + 2 * P2_sum
        assert bs2_floor_num <= R * W_card
        sum_Sj_sq = sum(c * c for c in chan_counts.values())
        main_num = R * F_card * (F_card - U_sum) + (U_sum * U_sum - sum_Sj_sq)
        desync_cov = F_card * (2 * P2_sum) - (U_sum * U_sum - sum_Sj_sq)
        assert main_num + desync_cov == F_card * bs2_floor_num
        s_asymp = math.log((R + 1) / 2.0)
        asymp_coeff = 1.0 - s_asymp + (s_asymp * s_asymp) / R
        out.append({
            "R": R,
            "z": z,
            "F": F_card,
            "W": W_card,
            "U": U_sum,
            "P2": P2_sum,
            "max_m": max_m,
            "bs2_floor": round(bs2_floor_num / R, 1),
            "bs2_ratio_of_F": round(bs2_floor_num / (R * F_card), 4) if F_card else None,
            "main_ratio_of_F": round(main_num / (R * F_card * F_card), 4) if F_card else None,
            "desync_ratio_of_F": round(desync_cov / (R * F_card * F_card), 4) if F_card else None,
            "asymp_limit_1_minus_s_plus_s2_over_R": round(asymp_coeff, 4),
            "asymp_survives": asymp_coeff > 0,
        })
    return out


def test_jesse_ratchet(E0: int, spf: array, is_p: bytearray, primes: list[int], n_blocks: int = 40, bank_hi: int = 10000) -> dict:
    """
    Jesse's exact MUR Ratchet starting on E0 = N! (12 | E0, lane E00/E12):
      Start at E0
      step +2 (E02)
      repeat: +4 (E06), -2 (E04), +4 (E08), +4 (E12), -2 (E10), +4 (E02)
    Each half-cycle (+4, +4, -2) advances by +6 across consecutive 4-line anchors E00 <-> E06!
    """
    assert E0 % 12 == 0
    # Generate Jesse's exact walk: start at E0, +2, then repeat (+4, -2, +4) per 6-block!
    # Wait: (+4, -2, +4) from E0+2:
    #   block 0: E0+2 -> (+4) E0+6 -> (-2) E0+4 -> (+4) E0+8
    #   block 1: E0+8 -> (+4) E0+12 -> (-2) E0+10 -> (+4) E0+14
    #   After block b ends at E0+6b+8, the preceding elements walk[:3*(b+1)+1] cover [E0, E0+6(b+1)] EXACTLY!
    walk = [E0, E0 + 2]
    steps = [+2]
    cur = E0 + 2
    for _ in range(n_blocks):
        for delta in (+4, -2, +4):
            cur += delta
            walk.append(cur)
            steps.append(delta)
    # Exact bijective check on every complete 6-block (ending after the -2 step, i.e., walk[:-1])
    prefix_evens = sorted(walk[:-1])
    expected = list(range(E0, E0 + 2 * len(prefix_evens), 2))
    bijective_exact = (prefix_evens == expected)
    assert bijective_exact, "Walk must be an exact bijection on evens!"

    # Active mod-12 rail check on one full cycle
    rail_table = {}
    for r12 in (0, 2, 4, 6, 8, 10):
        pairs = [(rL, (r12 - rL) % 12) for rL in (1, 5, 7, 11) if (r12 - rL) % 12 in (1, 5, 7, 11)]
        rail_table[f"E{r12:02d}"] = {"active_rails": len(pairs), "couplings": pairs}

    # Bank of lower primes in [5, bank_hi)
    lo_b = bisect_left(primes, 5)
    hi_b = bisect_left(primes, bank_hi)
    bank = primes[lo_b:hi_b]
    bank_1mod6 = [p for p in bank if p % 6 == 1]
    bank_5mod6 = [p for p in bank if p % 6 == 5]

    # Verify 0% external LPF persistence across EVERY single step in Jesse's walk (first 36 steps)
    max_shared_lpf = 0
    for idx in range(36):
        E_prev = walk[idx]
        E_next = walk[idx + 1]
        shared = 0
        for a in bank:
            q1 = spf[E_prev - a]
            q2 = spf[E_next - a]
            if q1 >= 5 and q1 == q2:
                shared += 1
        if shared > max_shared_lpf:
            max_shared_lpf = shared

    # Zero-retest twin & cousin carryover around 4-line anchors A_k = E0 + 6*k (k = 0..n_blocks-1)
    # Holding UPPER prime q fixed:
    #   From A_k (E00/E06) winner (p, q):
    #     - If p ≡ 5 (mod 6) and p+2 is prime -> (p+2, q) is AUTOMATICALLY a winner of A_k + 2!
    #     - If p ≡ 1 (mod 6) and p-2 is prime -> (p-2, q) is AUTOMATICALLY a winner of A_k - 2!
    #   From A_k + 2 winner (p, q) (where p ≡ 1 mod 6):
    #     - If p+4 is prime (cousin!) -> (p+4, q) is AUTOMATICALLY a winner of A_k + 6 = A_{k+1}!
    carry_back2 = []
    carry_fwd2 = []
    carry_cousin4 = []
    anchor_W = []
    minus2_W = []
    plus2_W = []
    trio_sum_W = []

    for k in range(n_blocks):
        Ak = E0 + 6 * k
        w_ak = 0
        w_m2 = 0
        w_p2 = 0
        cb2 = 0
        cf2 = 0
        cc4 = 0
        for p in bank:
            if is_p[Ak - p]:
                w_ak += 1
                if p % 6 == 1 and is_p[p - 2]:
                    cb2 += 1
                elif p % 6 == 5 and is_p[p + 2]:
                    cf2 += 1
        for p in bank_5mod6:
            if is_p[Ak - 2 - p]:
                w_m2 += 1
        for p in bank_1mod6:
            if is_p[Ak + 2 - p]:
                w_p2 += 1
                if is_p[p + 4]:
                    cc4 += 1
        anchor_W.append(w_ak)
        minus2_W.append(w_m2)
        plus2_W.append(w_p2)
        trio_sum_W.append(w_m2 + w_ak + w_p2)
        carry_back2.append(cb2)
        carry_fwd2.append(cf2)
        carry_cousin4.append(cc4)

    def stats(arr: list[int]):
        L = len(arr)
        mu = sum(arr) / L
        var = sum((x - mu) ** 2 for x in arr) / L
        sigma = math.sqrt(var)
        ls2 = mu - sigma * math.sqrt(L - 1)
        return {
            "L": L,
            "min": min(arr),
            "mean": round(mu, 2),
            "var_over_mean": round(var / mu, 3) if mu else None,
            "ls2_floor": round(ls2, 2),
            "ls2_pass": ls2 > 0,
        }

    # Compare per-rail +12 stepping vs Mod-35 (+420) phase-split vs 4-line anchor spine (+6) vs 3-point trio sum
    per_rail_stats = {}
    per_rail_mod35_stats = {}
    for r12 in (0, 2, 4, 6, 8, 10):
        ws = []
        ws420 = []
        for t in range(n_blocks):
            Et = E0 + r12 + 12 * t
            w = 0
            for p in bank:
                if is_p[Et - p]:
                    w += 1
            ws.append(w)
            Et420 = E0 + r12 + 420 * t
            w420 = 0
            for p in bank:
                if is_p[Et420 - p]:
                    w420 += 1
            ws420.append(w420)
        per_rail_stats[f"E{r12:02d}"] = stats(ws)
        per_rail_mod35_stats[f"E{r12:02d}"] = stats(ws420)

    return {
        "E0": E0,
        "bank_hi": bank_hi,
        "bank_size": len(bank),
        "n_blocks": n_blocks,
        "first_14_offsets": [x - E0 for x in walk[:14]],
        "first_13_steps": steps[:13],
        "bijective_exact_coverage": bijective_exact,
        "max_shared_ext_LPF_any_step": max_shared_lpf,
        "rail_activation": rail_table,
        "zero_retest_carryover": {
            "Ak_to_Ak_minus_2_via_lower_twin": {"min": min(carry_back2), "mean": round(sum(carry_back2) / len(carry_back2), 2)},
            "Ak_to_Ak_plus_2_via_upper_twin": {"min": min(carry_fwd2), "mean": round(sum(carry_fwd2) / len(carry_fwd2), 2)},
            "Ak_plus_2_to_next_Ak_via_cousin4": {"min": min(carry_cousin4), "mean": round(sum(carry_cousin4) / len(carry_cousin4), 2)},
        },
        "series_stats": {
            "anchor_4line_spine_step6": stats(anchor_W),
            "minus2_extremis_E04_E10": stats(minus2_W),
            "plus2_sqgroup_E02_E08": stats(plus2_W),
            "trio_sum_Ak_pm2": stats(trio_sum_W),
            "per_rail_step12": per_rail_stats,
            "per_rail_step420_mod35": per_rail_mod35_stats,
        },
    }


def main():
    max_e = 4_000_000
    out_dir = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Antigravity_Path_Elimination_and_Ratchet_Probe")
    out_dir.mkdir(parents=True, exist_ok=True)
    spf, is_p, primes, sieve_s = build_sieve(max_e + 10000)
    print(f"Sieve to {max_e + 10000:,} built in {sieve_s:.2f}s ({len(primes):,} primes)")

    scales = [100_000, 500_000, 1_000_000, 2_000_000, 3_628_800]
    a1_res = [test_route_a1((s // 12) * 12 + r12, is_p, primes) for s in [500_000, 1_000_000, 3_628_800] for r12 in (0, 2, 4)]
    a4_res = test_route_a4_parseval([2400, 10080, 40320, 362880, 1_000_000, 3_628_800], primes)
    forest_res = test_fixed_anchor_forest_crossovers(primes)
    ls2_res = test_ls2_fixed_h_crossovers()
    burau_res = [test_burau_on_KB(s, spf, primes) for s in [10_000, 100_000, 500_000, 1_000_000, 2_000_000]]
    r027_res = [test_r027_margin((s // 12) * 12 + r12, spf, is_p) for s in [1_000_000, 2_000_000] for r12 in (0, 2, 4)]
    h6_res = test_h6_bs2_bs3_growing_cutoff(3_628_800, spf, is_p, primes)
    ratchet_10fac = test_jesse_ratchet(3_628_800, spf, is_p, primes, n_blocks=60, bank_hi=10000)
    ratchet_1m = test_jesse_ratchet(999_996, spf, is_p, primes, n_blocks=60, bank_hi=5000)

    summary = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "max_e": max_e,
        "route_a1": a1_res,
        "route_a4_parseval": a4_res,
        "fixed_anchor_forest_crossovers": forest_res,
        "ls2_fixed_h_crossovers": ls2_res,
        "burau_on_KB": burau_res,
        "r027_core_margin": r027_res,
        "h6_bs2_bs3_growing_cutoff_at_10fac": h6_res,
        "jesse_ratchet_at_10fac": ratchet_10fac,
        "jesse_ratchet_at_1m": ratchet_1m,
    }
    (out_dir / "bakeoff_and_ratchet_summary.json").write_text(json.dumps(summary, indent=2))

    print("\n[1] Route A1 (ALL_semi / |V_b|)")
    for r in a1_res:
        print(f"  E={r['E']:9,d} ({r['rail']}): Vb={r['Vb']:6,d} ALL_semi={r['ALL_semi']:6,d} ratio={r['ratio']} pass={r['pass']}")
    print("\n[2] Route A4 Reset-Circle Parseval")
    for r in a4_res:
        print(f"  H={r['H']:9,d}: DC={r['DC']:9.2f} Tail={r['Parseval_AC_tail']:9.2f} ratio={r['tail_over_DC']}x pass={r['pass']}")
    print("\n[3] Fixed-k Anchor Forest Crossovers")
    for r in forest_res:
        print(f"  {r['anchors']:28s}: tail>1 at q={r['tail_gt_1_at_q']} (H~{r['approx_H']:,})")
    print("\n[4] Fixed-h Full-Shell ls2 Crossovers")
    for r in ls2_res:
        print(f"  {r['modulus']:16s}: fails at N={r['fails_at_N_fac']}! (ratio={r['ratio']})")
    print("\n[5] Burau P3-E07 (Max-Gap) vs P3-E08 (Energy)")
    for r in burau_res:
        print(f"  E={r['E']:9,d}: D_S={r['D_S']:5d} vs D_R={r['D_R']:4d} (E07={r['P3_E07_pass']}) | D_S^2={r['D_S_sq']:10,d} vs E_R={r['E_R']:10,d} (E08={r['P3_E08_pass']})")
    print("\n[6] R025/R027 Core Margin")
    for r in r027_res:
        print(f"  E={r['E']:9,d} ({r['rail']}, z={r['z']}): PP-SS={r['margin']:6,d} / PP={r['PP']:6,d} (ratio={r['ratio']})")
    print("\n[7] H6 BS-2/BS-3 Growing Cutoff z = E^{1/(R+1)} at 10! = 3,628,800")
    for r in h6_res:
        print(f"  R={r['R']} (z={r['z']:4d}): F={r['F']:6,d} W={r['W']:5,d} BS2={r['bs2_floor']:8.1f} (bs2/F={r['bs2_ratio_of_F']:+.4f}, main/F={r['main_ratio_of_F']:+.4f}, cov/F={r['desync_ratio_of_F']:+.4f}) | E->inf limit={r['asymp_limit_1_minus_s_plus_s2_over_R']:+.4f} survives={r['asymp_survives']}")
    print("\n[8] Jesse 4-Line Anchor MUR Ratchet at 10! = 3,628,800 (bank < 10,000, 60 blocks)")
    print("  Offsets:", ratchet_10fac["first_14_offsets"])
    print("  Steps:  ", ratchet_10fac["first_13_steps"])
    print("  Bijective exact:", ratchet_10fac["bijective_exact_coverage"], "| max shared ext LPF (any step):", ratchet_10fac["max_shared_ext_LPF_any_step"])
    print("  Zero-retest carryover:", ratchet_10fac["zero_retest_carryover"])
    for k, v in ratchet_10fac["series_stats"].items():
        if k not in ("per_rail_step12", "per_rail_step420_mod35"):
            print(f"  {k:28s}: {v}")
    for rail, v in ratchet_10fac["series_stats"]["per_rail_step12"].items():
        print(f"  step12  {rail}: {v}")
    for rail, v in ratchet_10fac["series_stats"]["per_rail_step420_mod35"].items():
        print(f"  step420 {rail}: {v}")


if __name__ == "__main__":
    main()
