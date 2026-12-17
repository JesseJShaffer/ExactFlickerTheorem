#!/usr/bin/env python3
"""v3.77.0 Neon Path 08 — Probe 1 (Burner 1: Binary Goldbach).

NFF-LAW-2c pure native EFT probe using `#016` integer-division pulse (`eft_pulse`),
`#171` recursive prime-wave bank (`recursive_prime_wave_bank`), `#052` disjoint LPF
ownership, `#024` Exact Species squarefreeness, `#010/#013` phase-free periodic
block/tail bounds, and universal pure-N 2-Ray Bonferroni on Goldbach's mirror carrier.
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
    """Exact Species decomposition (#024/#052) using native `#016` division pulses (zero flat LPF table)."""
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


def chiral_no_sq(E: int, a: int) -> bool:
    y = E - a
    return (y % 3 == 2) or (y % 4 == 3)


def eval_goldbach_mirror(
    E: int,
    b: int,
    bank: List[int],
    primes_E: List[int],
    use_chiral: bool,
    op_counts: Dict[str, int],
    mode: str = "physical",
) -> Dict[str, int]:
    b_primes = [q for q in bank if q <= b]
    M = C1 = Q_pow = tri = pi_mir = 0
    cofactor_checked = 0
    cofactor_all_prime = 1
    qpow_non_diag = 0
    total_unfiltered = 0

    for a in primes_E:
        if a <= b:
            continue
        if a >= E:
            break
        y = E - a
        if y <= b:
            continue
        if not is_b_rough_wave(y, b_primes, op_counts):
            continue
        total_unfiltered += 1
        if use_chiral and not chiral_no_sq(E, a):
            continue

        om, sqf, ps = factor_species_wave(y, bank, op_counts)
        if mode == "ctrl_prime_deleted" and om == 1 and sqf:
            continue
        if mode == "ctrl_doubled_even" and (om % 2 == 1):
            continue
        wt = 2 if (mode == "ctrl_doubled_even" and om % 2 == 0) else 1

        M += wt
        if om == 1 and sqf:
            C1 += wt
            pi_mir += wt
        elif om == 1 and not sqf:
            C1 += wt
            Q_pow += wt
            if ps[0] * ps[0] != y:
                qpow_non_diag += wt
        elif om == 2:
            C1 += 2 * wt
            if not sqf:
                Q_pow += wt
                qpow_non_diag += wt
        elif om == 3:
            tri += wt
            C1 += 4 * wt
            if not sqf:
                Q_pow += wt
                qpow_non_diag += wt
        else:
            C1 += (1 << (om - 1)) * wt
            if not sqf:
                Q_pow += wt
                qpow_non_diag += wt

        if mode == "physical" and not (om == 1 and sqf):
            for p in ps:
                u = y // p
                if u > 1:
                    cofactor_checked += 1
                    if not is_prime_wave(u, bank, op_counts):
                        cofactor_all_prime = 0

    pure_lin = 2 * M - C1
    lvl1_lin = 2 * M - C1 - Q_pow
    return {
        "E": E,
        "mod12": E % 12,
        "b": b,
        "total_unfiltered": total_unfiltered,
        "M": M,
        "C1": C1,
        "Q_pow": Q_pow,
        "tri": tri,
        "pi_mir": pi_mir,
        "pure_lin": pure_lin,
        "lvl1_lin": lvl1_lin,
        "pure_exact": int(pure_lin == pi_mir),
        "cofactor_checked": cofactor_checked,
        "cofactor_all_prime": cofactor_all_prime,
        "qpow_non_diag": qpow_non_diag,
    }


def short_prog_mirror_bounds(
    E: int,
    b: int,
    bank: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, object]:
    isq = math.isqrt(E)
    small_ps = [q for q in bank if q <= b]
    sub_wheels = [
        (6, [2, 3]),
        (30, [2, 3, 5]),
        (210, [2, 3, 5, 7]),
        (2310, [2, 3, 5, 7, 11]),
    ]
    ps13 = [2, 3, 5, 7, 11, 13]

    sum_actual_hp = 0
    sum_unscreened_off = 0
    sum_blind_w13_off = 0
    sum_anchored_on = 0
    sum_bonf2_on = 0
    sum_best_on = 0
    underestimates = 0
    slices_tested = 0

    for p in bank:
        if p <= b:
            continue
        if p > isq:
            break
        u_lo = p + 1
        u_hi = (E - b - 1) // p
        if u_hi < u_lo:
            continue
        slices_tested += 1
        K = u_hi - u_lo + 1
        sum_unscreened_off += K

        actual_hp = 0
        for u in range(u_lo, u_hi + 1):
            if not is_prime_wave(u, bank, op_counts):
                continue
            a = E - p * u
            if a <= b or not chiral_no_sq(E, a):
                continue
            if is_prime_wave(a, bank, op_counts):
                actual_hp += 1
        sum_actual_hp += actual_hp

        def phase_free_ub(W_base: int, p_list: List[int]) -> int:
            op_counts["#010_PhaseFree_PeriodicBlockTail"] += 1
            W_per = math.lcm(W_base, 12)
            rho = 0
            p_mod = p % W_per
            E_mod = E % W_per
            for r in range(W_per):
                y = (p_mod * r) % W_per
                if not ((y % 3 == 2) or (y % 4 == 3)):
                    continue
                ok = True
                for q in p_list:
                    if r % q == 0 or (E_mod - y) % q == 0:
                        ok = False
                        break
                if ok:
                    rho += 1
            return (K // W_per) * rho + min(K % W_per, rho)

        use_ps13 = [q for q in ps13 if q <= b]
        W_off = 1
        for q in use_ps13:
            W_off *= q
        ub_blind = phase_free_ub(W_off, use_ps13)
        sum_blind_w13_off += ub_blind

        ub_anch = K
        best_base_set = [2, 3]
        for W_s, qs_s in sub_wheels:
            if qs_s[-1] <= b:
                val = phase_free_ub(W_s, qs_s)
                if val < ub_anch:
                    ub_anch = val
                    best_base_set = qs_s
        sum_anchored_on += ub_anch

        op_counts["#168_TwoRayBonf_ShortProgSlice"] += 1
        A_set = []
        for u in range(u_lo, u_hi + 1):
            y = p * u
            if not ((y % 3 == 2) or (y % 4 == 3)):
                continue
            ok = True
            for q in best_base_set:
                if u % q == 0 or (E - y) % q == 0:
                    ok = False
                    break
            if ok:
                A_set.append(u)
        Q_ext = [q for q in small_ps if q not in best_base_set][:6]
        strike_sets: Dict[int, set] = {}
        for q in Q_ext:
            st = set()
            for u in A_set:
                if u % q == 0 or (E - p * u) % q == 0:
                    st.add(u)
            strike_sets[q] = st
        s1 = sum(len(strike_sets[q]) for q in Q_ext)
        s2 = 0
        for i in range(len(Q_ext)):
            for j in range(i + 1, len(Q_ext)):
                s2 += len(strike_sets[Q_ext[i]] & strike_sets[Q_ext[j]])
        ub_bonf2 = len(A_set) - s1 + s2
        sum_bonf2_on += ub_bonf2

        ub_best = min(ub_anch, ub_bonf2)
        sum_best_on += ub_best
        if ub_best < actual_hp or ub_anch < actual_hp or ub_bonf2 < actual_hp or ub_blind < actual_hp:
            underestimates += 1

    return {
        "E": E,
        "mod12": E % 12,
        "b": b,
        "slices": slices_tested,
        "actual_hp_sum": sum_actual_hp,
        "C1_chiral_semiprime_hits": sum_actual_hp,
        "ub_unscreened_off": sum_unscreened_off,
        "ub_blind_w13_off": sum_blind_w13_off,
        "ub_anchored_on": sum_anchored_on,
        "ub_bonf2_on": sum_bonf2_on,
        "ub_best_on": sum_best_on,
        "ratio_vs_blind": round(sum_blind_w13_off / max(sum_best_on, 1), 3),
        "ratio_vs_unscreened": round(sum_unscreened_off / max(sum_best_on, 1), 3),
        "underestimates": underestimates,
    }


def main() -> None:
    landmarks = [
        210, 420, 1000, 1004, 1006, 2310, 10000, 10002, 10004, 30030,
        50002, 50004, 50008, 100000, 100002, 100006, 250000, 250004,
        500002, 500004, 500008,
    ]
    max_E = max(landmarks)
    op_counts: Dict[str, int] = {
        "#171_RecursivePrimeWaveBank": 1,
        "#016_DivPulse_PrimeCheck": 0,
        "#052_BRough_WaveFilter": 0,
        "#024_ExactSpecies_PulseDecomp": 0,
        "#010_PhaseFree_PeriodicBlockTail": 0,
        "#168_TwoRayBonf_ShortProgSlice": 0,
    }
    bank_sqrt = recursive_prime_wave_bank(math.isqrt(max_E) + 2)
    primes_all = recursive_prime_wave_bank(max_E)

    dense_Es = list(range(30, 602, 2))
    all_Es = sorted(set(dense_Es + landmarks))

    chiral_exact_ok = 0
    chiral_qpow_total = 0
    chiral_tri_total = 0
    mod6_4_full_exact = 0
    mod6_4_total = 0
    cofactor_checks_total = 0
    cofactor_failures = 0
    qpow_non_diag_total = 0
    ctrl_pd_fp = 0
    ctrl_de_fp = 0
    off_4throot_leaks = 0
    off_4throot_qpow = 0
    off_4throot_tri = 0

    landmark_rows = []
    for E in all_Es:
        b = icbrt_nat(E)
        assert b >= 3 and E < (b + 1) ** 3
        res_ch = eval_goldbach_mirror(E, b, bank_sqrt, primes_all, use_chiral=True, op_counts=op_counts, mode="physical")
        res_full = eval_goldbach_mirror(E, b, bank_sqrt, primes_all, use_chiral=False, op_counts=op_counts, mode="physical")
        res_pd = eval_goldbach_mirror(E, b, bank_sqrt, primes_all, use_chiral=True, op_counts=op_counts, mode="ctrl_prime_deleted")
        res_de = eval_goldbach_mirror(E, b, bank_sqrt, primes_all, use_chiral=True, op_counts=op_counts, mode="ctrl_doubled_even")
        b_off = max(2, math.isqrt(math.isqrt(E)))
        res_off = eval_goldbach_mirror(E, b_off, bank_sqrt, primes_all, use_chiral=False, op_counts=op_counts, mode="physical")

        chiral_exact_ok += res_ch["pure_exact"]
        chiral_qpow_total += res_ch["Q_pow"]
        chiral_tri_total += res_ch["tri"]
        cofactor_checks_total += res_full["cofactor_checked"]
        if not res_full["cofactor_all_prime"]:
            cofactor_failures += 1
        qpow_non_diag_total += res_full["qpow_non_diag"]

        if E % 6 == 4:
            mod6_4_total += 1
            assert res_full["Q_pow"] == 0 and res_full["tri"] == 0 and res_full["M"] == res_ch["M"]
            mod6_4_full_exact += res_full["pure_exact"]

        if res_pd["pure_lin"] > 0:
            ctrl_pd_fp += 1
        if res_de["pure_lin"] > 0:
            ctrl_de_fp += 1

        off_4throot_qpow += res_off["Q_pow"]
        off_4throot_tri += res_off["tri"]
        if res_off["pure_lin"] != res_off["pi_mir"]:
            off_4throot_leaks += 1

        if E in landmarks:
            landmark_rows.append({
                "E": E, "mod12": E % 12, "b": b,
                "M_full": res_full["M"], "Q_full": res_full["Q_pow"], "pi_full": res_full["pi_mir"],
                "M_chiral": res_ch["M"], "C1_chiral": res_ch["C1"], "pi_chiral": res_ch["pi_mir"],
                "chiral_retention_pct": round(100.0 * res_ch["M"] / max(res_full["M"], 1), 2),
                "pure_lin_chiral": res_ch["pure_lin"],
                "off_4th_Q": res_off["Q_pow"], "off_4th_tri": res_off["tri"],
            })

    sp_Es = [1000, 1004, 2310, 10000, 10004, 30030, 50002, 50004, 50008, 100000, 100006, 250004]
    lm_by_E = {r["E"]: r for r in landmark_rows}
    sp_rows = []
    for E in sp_Es:
        row = short_prog_mirror_bounds(E, icbrt_nat(E), bank_sqrt, op_counts)
        M_ch = lm_by_E[E]["M_chiral"]
        pi_ch = lm_by_E[E]["pi_chiral"]
        row["M_chiral"] = M_ch
        row["pi_chiral"] = pi_ch
        row["certified_goldbach_floor_on"] = M_ch - row["ub_best_on"]
        row["certified_goldbach_floor_blind_off"] = M_ch - row["ub_blind_w13_off"]
        assert M_ch - row["actual_hp_sum"] == pi_ch
        assert row["certified_goldbach_floor_on"] <= pi_ch
        sp_rows.append(row)
    total_sp_underest = sum(r["underestimates"] for r in sp_rows)

    all_ok = (
        chiral_exact_ok == len(all_Es)
        and chiral_qpow_total == 0
        and chiral_tri_total == 0
        and mod6_4_full_exact == mod6_4_total
        and cofactor_failures == 0
        and qpow_non_diag_total == 0
        and ctrl_pd_fp == 0
        and ctrl_de_fp == 0
        and total_sp_underest == 0
    )
    receipt = {
        "probe": "probe1_goldbach_mod6_qpow_extinction_and_shortprog_mirror",
        "version": "v3.77-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "total_E_tested": len(all_Es),
        "chiral_pure_zero_correction_exact": f"{chiral_exact_ok}/{len(all_Es)}",
        "chiral_Q_pow_total": chiral_qpow_total,
        "chiral_tri_total": chiral_tri_total,
        "mod6_4_full_carrier_exact": f"{mod6_4_full_exact}/{mod6_4_total}",
        "cofactor_primality_checks": cofactor_checks_total,
        "cofactor_primality_failures": cofactor_failures,
        "qpow_non_diagonal_total": qpow_non_diag_total,
        "ctrl_prime_deleted_fp": ctrl_pd_fp,
        "ctrl_doubled_even_fp": ctrl_de_fp,
        "eft_off_4throot_Q_pow": off_4throot_qpow,
        "eft_off_4throot_tri": off_4throot_tri,
        "eft_off_4throot_non_exact_shells": off_4throot_leaks,
        "short_prog_underestimates": total_sp_underest,
        "landmarks": landmark_rows,
        "short_prog_benchmarks": sp_rows,
    }
    out = Path(__file__).with_name("receipt_probe1_goldbach_v377.json")
    out.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in receipt.items() if k not in ("landmarks", "short_prog_benchmarks")}, indent=2))
    assert all_ok, "Probe 1 assertion failed!"


if __name__ == "__main__":
    main()
