#!/usr/bin/env python3
"""v3.77.0 Neon Path 08 — Probe 2 (Burner 3: Twin Primes).

NFF-LAW-2c pure native EFT probe using `#016` integer-division pulse (`eft_pulse`),
`#171` recursive prime-wave bank (`recursive_prime_wave_bank`), `#052` disjoint LPF
cross-arm zero crosstalk, `#024` Exact Species decomposition, `#010/#013` phase-free
periodic block/tail bounds, and universal pure-N 2-Ray Bonferroni across all 163
open consecutive-prime-square windows `(p_n^2, p_{n+1}^2)` (`17 <= p_n <= 1,009`).
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
if str(V365_DIR) not in sys.path:
    sys.path.insert(0, str(V365_DIR))

from ouroboros_assembly_core import (  # noqa: E402
    eft_pulse,
    icbrt_nat,
    recursive_prime_wave_bank,
)


def is_prime_wave(x: int, bank: List[int], op_counts: Dict[str, int]) -> bool:
    if x < 2:
        return False
    op_counts["#016_DivPulse_PrimeCheck"] += 1
    for p in bank:
        if p * p > x:
            return True
        if eft_pulse(p, x) == 1:
            return x == p
    return True


def is_b_rough_wave(x: int, b_primes: List[int], op_counts: Dict[str, int]) -> bool:
    op_counts["#052_BRough_WaveFilter"] += 1
    for p in b_primes:
        if eft_pulse(p, x) == 1:
            return False
    return True


def factor_species_wave(x: int, bank: List[int], op_counts: Dict[str, int]) -> Tuple[int, bool, List[int]]:
    op_counts["#024_ExactSpecies_PulseDecomp"] += 1
    rem = x
    ps: List[int] = []
    sqf = True
    for p in bank:
        if p * p > rem:
            break
        if eft_pulse(p, rem) == 1:
            ps.append(p)
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            if cnt >= 2:
                sqf = False
    if rem > 1:
        ps.append(rem)
    return len(ps), sqf, ps


def eval_open_twin_window(
    p1: int,
    p2: int,
    b: int,
    bank: List[int],
    op_counts: Dict[str, int],
    do_shortprog: bool,
) -> Dict[str, object]:
    lo = p1 * p1
    hi = p2 * p2
    b_primes = [q for q in bank if q <= b]
    M = C1_5 = C1_3 = Q5 = Q3 = tri5 = tri3 = pi5 = pi3 = pi_twin = 0
    cofactor_checked = 0
    cofactor_failures = 0
    cross_arm_hits = 0
    ctrl_pd_score = 0
    ctrl_de_score = 0

    x0 = lo + 1
    x0 += (5 - x0 % 6) % 6

    for x in range(x0, hi - 2, 6):
        y5 = x
        y3 = x + 2
        if not is_b_rough_wave(y5, b_primes, op_counts) or not is_b_rough_wave(y3, b_primes, op_counts):
            continue
        M += 1
        om5, sq5, ps5 = factor_species_wave(y5, bank, op_counts)
        om3, sq3, ps3 = factor_species_wave(y3, bank, op_counts)
        if ps5[0] == ps3[0]:
            cross_arm_hits += 1

        if om5 == 1 and sq5:
            C1_5 += 1
            pi5 += 1
        elif om5 == 1 and not sq5:
            C1_5 += 1
            Q5 += 1
        else:
            C1_5 += 1 << (om5 - 1)
            if not sq5:
                Q5 += 1
            if om5 == 3:
                tri5 += 1
            for q in ps5:
                u = y5 // q
                if u > 1:
                    cofactor_checked += 1
                    if not is_prime_wave(u, bank, op_counts):
                        cofactor_failures += 1

        if om3 == 1 and sq3:
            C1_3 += 1
            pi3 += 1
        elif om3 == 1 and not sq3:
            C1_3 += 1
            Q3 += 1
        else:
            C1_3 += 1 << (om3 - 1)
            if not sq3:
                Q3 += 1
            if om3 == 3:
                tri3 += 1
            for q in ps3:
                u = y3 // q
                if u > 1:
                    cofactor_checked += 1
                    if not is_prime_wave(u, bank, op_counts):
                        cofactor_failures += 1

        if om5 == 1 and sq5 and om3 == 1 and sq3:
            pi_twin += 1

        if not (om5 == 1 and sq5) and not (om3 == 1 and sq3):
            ctrl_pd_score += 3 - (1 << (om5 - 1)) - (1 << (om3 - 1))
        if om5 % 2 == 0 and om3 % 2 == 0:
            ctrl_de_score += 2 * (3 - (1 << (om5 - 1)) - (1 << (om3 - 1)))

    pure_score = 3 * M - C1_5 - C1_3
    exact_ok = (pure_score == pi5 + pi3 - M) and (pure_score <= pi_twin) and (Q5 == 0) and (Q3 == 0) and (tri5 == 0) and (tri3 == 0)

    sp_data: Dict[str, object] = {}
    if do_shortprog:
        small_ps = [r for r in bank if r <= b]
        sub_wheels = [
            (6, [2, 3]),
            (30, [2, 3, 5]),
            (210, [2, 3, 5, 7]),
            (2310, [2, 3, 5, 7, 11]),
        ]
        ps13 = [r for r in [2, 3, 5, 7, 11, 13] if r <= b]

        sum_actual_hits = 0
        sum_unscr = 0
        sum_blind = 0
        sum_anch = 0
        sum_bonf2 = 0
        sum_best = 0
        underest = 0

        for q in bank:
            if q <= b:
                continue
            if q > p1:
                break
            for arm_tag, delta_sign in ((5, +2), (3, -2)):
                if arm_tag == 5:
                    y_min, y_max = lo + 1, hi - 3
                    u_mod6 = (5 * q) % 6
                else:
                    y_min, y_max = lo + 3, hi - 1
                    u_mod6 = q % 6
                u_lo = max(q + 1, (y_min + q - 1) // q)
                u_hi = y_max // q
                if u_hi < u_lo:
                    continue
                u0 = u_lo + ((u_mod6 - u_lo % 6) % 6)
                if u0 > u_hi:
                    continue
                K = (u_hi - u0) // 6 + 1
                sum_unscr += K

                actual_hits = 0
                for t in range(K):
                    u = u0 + 6 * t
                    if is_prime_wave(u, bank, op_counts) and is_b_rough_wave(q * u + delta_sign, b_primes, op_counts):
                        actual_hits += 1
                sum_actual_hits += actual_hits

                def pf_ub(plist: List[int]) -> int:
                    op_counts["#010_PhaseFree_PeriodicBlockTail"] += 1
                    ps_ge5 = [r for r in plist if r >= 5]
                    W_per = 1
                    for r in ps_ge5:
                        W_per *= r
                    rho = 0
                    for t in range(W_per):
                        u_r = u0 + 6 * t
                        ok = True
                        for r in ps_ge5:
                            if u_r % r == 0 or (q * u_r + delta_sign) % r == 0:
                                ok = False
                                break
                        if ok:
                            rho += 1
                    return (K // W_per) * rho + min(K % W_per, rho)

                ub_blind = pf_ub(ps13)
                sum_blind += ub_blind

                ub_anch = K
                best_base = [2, 3]
                for _, qs_s in sub_wheels:
                    if qs_s[-1] <= b:
                        val = pf_ub(qs_s)
                        if val < ub_anch:
                            ub_anch = val
                            best_base = qs_s
                sum_anch += ub_anch

                op_counts["#168_TwoRayBonf_ShortProgSlice"] += 1
                ps_b_ge5 = [r for r in best_base if r >= 5]
                A_ts = []
                for t in range(K):
                    u = u0 + 6 * t
                    ok = True
                    for r in ps_b_ge5:
                        if u % r == 0 or (q * u + delta_sign) % r == 0:
                            ok = False
                            break
                    if ok:
                        A_ts.append(t)
                Q_ext = [r for r in small_ps if r not in best_base][:6]
                strikes: Dict[int, set] = {}
                for r in Q_ext:
                    st = set()
                    for t in A_ts:
                        u = u0 + 6 * t
                        if u % r == 0 or (q * u + delta_sign) % r == 0:
                            st.add(t)
                    strikes[r] = st
                s1 = sum(len(strikes[r]) for r in Q_ext)
                s2 = 0
                for i in range(len(Q_ext)):
                    for j in range(i + 1, len(Q_ext)):
                        s2 += len(strikes[Q_ext[i]] & strikes[Q_ext[j]])
                ub_bonf2 = len(A_ts) - s1 + s2
                sum_bonf2 += ub_bonf2
                ub_best = min(ub_anch, ub_bonf2)
                sum_best += ub_best
                if ub_best < actual_hits or ub_anch < actual_hits or ub_bonf2 < actual_hits or ub_blind < actual_hits:
                    underest += 1

        assert 2 * M + sum_actual_hits == C1_5 + C1_3, f"Bilinear mismatch at ({p1},{p2})"
        sp_data = {
            "bilinear_hits_actual": sum_actual_hits,
            "C1_total_exact": C1_5 + C1_3,
            "ub_unscr_off": sum_unscr,
            "ub_blind_w13_off": sum_blind,
            "ub_anch_on": sum_anch,
            "ub_bonf2_on": sum_bonf2,
            "ub_best_on": sum_best,
            "certified_twin_floor_on": M - sum_best,
            "certified_twin_floor_blind_off": M - sum_blind,
            "ratio_vs_blind": round(sum_blind / max(sum_best, 1), 3),
            "ratio_vs_unscr": round(sum_unscr / max(sum_best, 1), 3),
            "underestimates": underest,
        }

    return {
        "p1": p1, "p2": p2, "b": b, "M": M,
        "C1_5": C1_5, "C1_3": C1_3, "Q5": Q5, "Q3": Q3,
        "tri5": tri5, "tri3": tri3, "pi5": pi5, "pi3": pi3, "pi_twin": pi_twin,
        "pure_score": pure_score, "exact_ok": exact_ok,
        "cofactor_checked": cofactor_checked, "cofactor_failures": cofactor_failures,
        "cross_arm_hits": cross_arm_hits,
        "ctrl_pd_fp": int(ctrl_pd_score > 0), "ctrl_de_fp": int(ctrl_de_score > 0),
        "short_prog": sp_data,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#171_RecursivePrimeWaveBank": 1,
        "#016_DivPulse_PrimeCheck": 0,
        "#052_BRough_WaveFilter": 0,
        "#024_ExactSpecies_PulseDecomp": 0,
        "#010_PhaseFree_PeriodicBlockTail": 0,
        "#168_TwoRayBonf_ShortProgSlice": 0,
    }
    bank = recursive_prime_wave_bank(1020)
    idx_start = bank.index(17)
    idx_end = bank.index(1009)
    windows = [(bank[i], bank[i + 1]) for i in range(idx_start, idx_end + 1)]
    assert len(windows) == 163

    sp_indices = set(range(0, 10)) | set(range(10, 163, 15)) | {162}

    exact_ok_cnt = 0
    cof_checked = 0
    cof_fail = 0
    cross_hits = 0
    pd_fp = 0
    de_fp = 0
    sp_under = 0
    off_4th_leaks = 0
    off_4th_qpow = 0
    off_4th_tri = 0
    sp_samples = []

    for wi, (p1, p2) in enumerate(windows):
        b = icbrt_nat(p2 * p2)
        assert p2 * p2 < (b + 1) ** 3
        res = eval_open_twin_window(p1, p2, b, bank, op_counts, do_shortprog=(wi in sp_indices))
        if res["exact_ok"]:
            exact_ok_cnt += 1
        cof_checked += res["cofactor_checked"]
        cof_fail += res["cofactor_failures"]
        cross_hits += res["cross_arm_hits"]
        pd_fp += res["ctrl_pd_fp"]
        de_fp += res["ctrl_de_fp"]
        if res["short_prog"]:
            sp_under += res["short_prog"]["underestimates"]
            sp_samples.append({
                "window": f"({p1}^2, {p2}^2)", "b": b, "M": res["M"],
                "pure_score": res["pure_score"], "pi_twin": res["pi_twin"],
                **res["short_prog"],
            })

        b_off = max(3, math.isqrt(p2))
        res_off = eval_open_twin_window(p1, p2, b_off, bank, op_counts, do_shortprog=False)
        off_4th_qpow += res_off["Q5"] + res_off["Q3"]
        off_4th_tri += res_off["tri5"] + res_off["tri3"]
        if not res_off["exact_ok"]:
            off_4th_leaks += 1

    all_ok = (
        exact_ok_cnt == len(windows)
        and cof_fail == 0
        and cross_hits == 0
        and pd_fp == 0
        and de_fp == 0
        and sp_under == 0
    )
    receipt = {
        "probe": "probe2_twin_open_primesq_cofactor_prime_and_shortprog_ip",
        "version": "v3.77-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "windows_tested": len(windows),
        "exact_zero_correction_ok": f"{exact_ok_cnt}/{len(windows)}",
        "cofactor_primality_checks": cof_checked,
        "cofactor_primality_failures": cof_fail,
        "cross_arm_hits": cross_hits,
        "ctrl_prime_deleted_fp": pd_fp,
        "ctrl_doubled_even_fp": de_fp,
        "short_prog_windows_benchmarked": len(sp_samples),
        "short_prog_underestimates": sp_under,
        "eft_off_4throot_Q_pow": off_4th_qpow,
        "eft_off_4throot_tri": off_4th_tri,
        "eft_off_4throot_non_exact_windows": off_4th_leaks,
        "short_prog_samples": sp_samples,
    }
    out = Path(__file__).with_name("receipt_probe2_twin_v377.json")
    out.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in receipt.items() if k != "short_prog_samples"}, indent=2))
    assert all_ok, "Probe 2 assertion failed!"


if __name__ == "__main__":
    main()
