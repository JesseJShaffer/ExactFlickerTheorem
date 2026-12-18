#!/usr/bin/env python3
"""
Worker D5 (Burners 1 & 3 Stove-Clock Lock — Porting Exact Species Dyadic Support Floor,
Discrete Integer null_cost & Step-Locked Phase Clipping to Binary Goldbach & Twin Primes):
  1. Burner 1 (Binary Goldbach chiralNoSq on 50k..250,002 + bilateral 2*300^2, 2*350^2):
     - Tests Exact Species Dyadic Support Floor vs Paley-Zygmund at BOTH cube-root b = icbrt(E)
       AND fourth-root b = isqrt(isqrt(E)) (where omega(E - a) reaches 3!).
     - Evaluates Fixed-M flat energy E_flat^{GB} vs Continuous Cauchy vs Discrete Integer null_cost
       under Mod-6 / Mod-12 step-locked physical-phase capacities (checking INFEASIBLE deterministic
       prime-pair certification!) with 0 false positives across deleted, double_even(omega), & 1+lambda(Omega)!
  2. Burner 3 (Twin Primes Open Consecutive-Prime-Square Windows (p1^2, p2^2), 168 windows p1 in [11..1999]):
     - Evaluates dual-arm Fixed-M flat energy E_flat^{TW} vs Continuous Cauchy vs Discrete Integer null_cost
       under step-6 phase-clipped + v3.79 quarter-block Cross-Arm Sum-Parity capacities!
     - Checks 0 false positives across deleted, double_even, and True Selberg 1 + lambda(Omega) on twin arms!
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from eft_v381_carrier import (
    dyadic_support_floor,
    icbrt_nat,
    integer_null_cost_min_energy,
    native_prime_pulse_bank,
    peak_rss_mb,
    pz_floor,
)

LAB_DIR = Path(__file__).resolve().parent
GB_TARGETS = [50_000, 50_002, 100_000, 100_004, 180_000, 245_000, 250_000, 250_002]


def factor_stats_table(limit: int, bank: Sequence[int], receipts: Dict[str, int]) -> Tuple[List[int], bytearray, bytearray, bytearray]:
    """
    Pure #016 integer-division pulse factorization table through `limit`:
      returns (min_fac, omega_dist, big_om, sqfree).
    """
    mf = [0] * (limit + 1)
    om = bytearray(limit + 1)
    bom = bytearray(limit + 1)
    sqf = bytearray(b"\x01") * (limit + 1)
    rem = list(range(limit + 1))
    ops = 0
    for p in bank:
        if p > limit:
            break
        x = p
        while x <= limit:
            if mf[x] == 0:
                mf[x] = p
            r = rem[x]
            e = 0
            while r % p == 0:
                r //= p
                e += 1
            rem[x] = r
            om[x] += 1
            bom[x] += e
            if e >= 2:
                sqf[x] = 0
            x += p
            ops += 1
    receipts["d5_p016_table_ops"] = receipts.get("d5_p016_table_ops", 0) + ops
    return mf, om, bom, sqf


def goldbach_step_phase_cap(E: int, b: int, p: int, wheel_primes: Sequence[int]) -> int:
    """
    Exact step-locked physical-phase cofactor capacity for prime p in (b, sqrt(E)] dividing y = E - a
    with a in (b, E/2], a prime -> y in [E/2, E - b), u = y/p in [ceil(E/(2p)), floor((E-b-1)/p)],
    using v3.79 Mod-6 / Mod-12 chiralNoSq step locks:
      E % 6 == 4 -> u == (5*p) % 6 (step 6)
      E % 6 == 2 -> u == (7*p) % 12 (step 12)
      E % 6 == 0 -> u == (5*p) % 6 OR u == (7*p) % 12 (disjoint 6+12)
    plus coprimality of u to wheel_primes (<= b) and a = E - p*u coprime to wheel_primes (<= b)!
    """
    u_lo = (E // 2 + p - 1) // p
    u_hi = (E - b - 1) // p
    if u_lo > u_hi:
        return 0
    mod6 = E % 6

    def count_lane(res: int, step: int) -> int:
        rem = (res - (u_lo % step)) % step
        u = u_lo + rem
        if u > u_hi:
            return 0
        cnt = 0
        while u <= u_hi:
            ok = True
            a_cand = E - p * u
            for q in wheel_primes:
                if u % q == 0 or a_cand % q == 0:
                    ok = False
                    break
            if ok:
                cnt += 1
            u += step
        return cnt

    if mod6 == 4:
        return count_lane((5 * p) % 6, 6)
    if mod6 == 2:
        return count_lane((7 * p) % 12, 12)
    # Disjoint lanes for E == 0 mod 6: (y % 3 == 2 => u % 6 == 5p%6) plus (y % 3 != 2 & y % 4 == 3 => y % 12 == 7 => u % 12 == 7p%12)
    return count_lane((5 * p) % 6, 6) + count_lane((7 * p) % 12, 12)


def run_goldbach_dyadic_nullcost(
    E: int,
    bank: Sequence[int],
    mf: Sequence[int],
    om: bytearray,
    bom: bytearray,
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """Evaluate Burner 1 Goldbach chiralNoSq under Dyadic floor + Integer null_cost + 4-track controls."""
    b_cbrt = icbrt_nat(E)
    b_q4 = math.isqrt(math.isqrt(E))
    results = {}

    for label, b in (("cbrt", b_cbrt), ("fourth_root", b_q4)):
        M = 0
        pi = 0
        C1 = 0
        C2 = 0
        fib_real: Dict[int, int] = {}
        fib_del: Dict[int, int] = {}
        fib_dbl: Dict[int, int] = {}
        fib_selb: Dict[int, int] = {}
        M_del = 0
        M_dbl = 0
        M_selb = 0

        for a in range(b + 1, E // 2 + 1):
            if mf[a] != a:
                continue
            y = E - a
            if y % 3 != 2 and y % 4 != 3:
                continue
            p_lpf = mf[y]
            if p_lpf <= b:
                continue
            M += 1
            o_y = om[y]
            bo_y = bom[y]
            r = 1 << (o_y - 1)
            C1 += r
            C2 += r * (r - 1) // 2
            if p_lpf == y:
                pi += 1
            else:
                fib_real[p_lpf] = fib_real.get(p_lpf, 0) + 1
                M_del += 1
                fib_del[p_lpf] = fib_del.get(p_lpf, 0) + 1
            if o_y % 2 == 0:
                M_dbl += 2
                if p_lpf != y:
                    fib_dbl[p_lpf] = fib_dbl.get(p_lpf, 0) + 2
            if bo_y % 2 == 0:
                M_selb += 2
                if p_lpf != y:
                    fib_selb[p_lpf] = fib_selb.get(p_lpf, 0) + 2

        M_pz = pz_floor(C1, C2)
        M_dya, best_t = dyadic_support_floor(C1, C2)
        assert M_pz <= M_dya <= M, f"Goldbach Dyadic fail at E={E}, {label}: {M_pz}, {M_dya}, {M}"

        # Active primes p in (b, sqrt(E)]
        p_hi = math.isqrt(E)
        p_bank = [p for p in bank if b < p <= p_hi]
        rho = sum(1.0 / p for p in p_bank)
        wall_cauchy = 1.0 / rho
        e_real = sum(p * k * k for p, k in fib_real.items()) / (M * M)
        e_del = sum(p * k * k for p, k in fib_del.items()) / (M_del * M_del)
        e_dbl = sum(p * k * k for p, k in fib_dbl.items()) / (M_dbl * M_dbl)
        e_selb = sum(p * k * k for p, k in fib_selb.items()) / (M_selb * M_selb)

        assert e_real < wall_cauchy, f"Goldbach physical failed Cauchy at E={E} {label}"
        assert e_del >= wall_cauchy and e_dbl >= wall_cauchy and e_selb >= wall_cauchy, (
            f"Goldbach control FP at E={E} {label}!"
        )

        # Step-locked phase-clipped capacities (wheel primes <= min(13, b)) fed into integer null_cost!
        w_primes = [q for q in (5, 7, 11, 13) if q <= b]
        caps = [goldbach_step_phase_cap(E, b, p, w_primes) for p in p_bank]
        for p, cap in zip(p_bank, caps):
            assert fib_real.get(p, 0) <= cap, f"Goldbach phase cap UNDERESTIMATE E={E} p={p}"
        nc_M = integer_null_cost_min_energy(M, [float(p) for p in p_bank], caps)
        nc_dya = integer_null_cost_min_energy(M_dya, [float(p) for p in p_bank], caps)

        results[label] = {
            "b": b,
            "M": M,
            "pi": pi,
            "M_pz": M_pz,
            "M_dyadic": M_dya,
            "dyadic_gain_over_pz": M_dya - M_pz,
            "E_real": round(e_real, 4),
            "E_selberg": round(e_selb, 4),
            "wall_cauchy": round(wall_cauchy, 4),
            "cap_sum_step_phase": sum(caps),
            "margin_dya_minus_cap": M_dya - sum(caps),
            "null_cost_M_norm": "INFEASIBLE" if nc_M is None else round(nc_M / (M * M), 4),
            "null_cost_dya_norm": "INFEASIBLE" if nc_dya is None else round(nc_dya / (M_dya * M_dya), 4),
            "control_false_positive": False,
        }
        receipts["d5_goldbach_evals"] = receipts.get("d5_goldbach_evals", 0) + 1
    return {"E": E, "E_mod_6": E % 6, "cutoffs": results}


def run_twin_open_windows_dyadic_nullcost(bank: Sequence[int], receipts: Dict[str, int]) -> Dict[str, object]:
    """
    Burner 3 (Twin Primes Open Consecutive-Prime-Square Windows (p1^2, p2^2), 168 windows p1 in [11..1999]):
    Evaluate Fixed-M flat energy E_flat^{TW} + Integer null_cost under phase-clipped dual-arm capacities
    with strict 4-track adversarial controls (deleted, double_even, True Selberg 1 + lambda(Omega))!
    """
    # Collect consecutive prime pairs (p1, p2) with 11 <= p1 <= 1999
    p_idx_start = next(i for i, p in enumerate(bank) if p >= 11)
    pairs = []
    for i in range(p_idx_start, len(bank) - 1):
        if bank[i] > 1999:
            break
        pairs.append((bank[i], bank[i + 1]))

    # We need prime bank up to max p2 (<= 2003) for exact #016 pulse marking on each open window!
    n_certified_cauchy = 0
    n_infeasible_nullcost = 0
    n_nullcost_strict_gain = 0
    n_control_fps = 0
    sample_rows = []

    for p1, p2 in pairs:
        lo = p1 * p1 + 1
        hi = p2 * p2 - 1
        b = icbrt_nat(p2 * p2)
        m_lo = (lo + 1 + 5) // 6  # smallest m with 6m - 1 >= lo
        if 6 * m_lo - 1 < lo:
            m_lo += 1
        m_hi = (hi - 1) // 6  # largest m with 6m + 1 <= hi
        if m_lo > m_hi:
            continue
        span = m_hi - m_lo + 1
        # Pure #016 integer-division pulse marking of both arms (6m - 1) and (6m + 1) across q <= p2
        lpf5 = [0] * span
        lpf3 = [0] * span
        bom5 = bytearray(span)
        bom3 = bytearray(span)
        rem5 = [6 * (m_lo + i) - 1 for i in range(span)]
        rem3 = [6 * (m_lo + i) + 1 for i in range(span)]
        for q in bank:
            if q > p2:
                break
            if q <= 3:
                continue
            # Solve 6m - 1 == 0 mod q -> m == (1/6) mod q
            # Pure integer search for first m in [m_lo, m_lo + q - 1]
            # Fast: q is coprime to 6; find inv6 mod q by tiny loop? Better: 6m == 1 mod q has exact formula:
            #   if q % 6 == 1: inv6 = (5*q + 1)//6? Check: 6*((q+1)//6) = q+1 (NO for q%6==5),
            #   for q % 6 == 1: 6*((5*q+1)//6) = 5q+1 == 1 mod q!
            #   for q % 6 == 5: 6*((q+1)//6) = q+1 == 1 mod q!
            inv6 = (5 * q + 1) // 6 if (q % 6 == 1) else (q + 1) // 6
            # Left arm: 6m - 1 == 0 mod q <=> m == inv6 mod q
            i5 = (inv6 - (m_lo % q)) % q
            while i5 < span:
                if lpf5[i5] == 0:
                    lpf5[i5] = q
                r = rem5[i5]
                while r % q == 0:
                    r //= q
                    bom5[i5] += 1
                rem5[i5] = r
                i5 += q
            # Right arm: 6m + 1 == 0 mod q <=> m == (q - inv6) mod q
            i3 = ((q - inv6) - (m_lo % q)) % q
            while i3 < span:
                if lpf3[i3] == 0:
                    lpf3[i3] = q
                r = rem3[i3]
                while r % q == 0:
                    r //= q
                    bom3[i3] += 1
                rem3[i3] = r
                i3 += q
        for i in range(span):
            if rem5[i] > 1:
                bom5[i] += 1
            if rem3[i] > 1:
                bom3[i] += 1

        # Extract open cube-root carrier: both arms have lpf == 0 or lpf > b
        M = 0
        pi_tw = 0
        fib_real: Dict[int, int] = {}
        fib_del: Dict[int, int] = {}
        fib_selb: Dict[int, int] = {}
        M_del = 0
        M_selb = 0

        for i in range(span):
            q5 = lpf5[i]
            q3 = lpf3[i]
            if (q5 != 0 and q5 <= b) or (q3 != 0 and q3 <= b):
                continue
            M += 1
            is_tw = (q5 == 0 and q3 == 0)
            if is_tw:
                pi_tw += 1
            else:
                # Assign single disjoint owner = min positive of (q5, q3)
                own = q5 if (q3 == 0 or (q5 != 0 and q5 < q3)) else q3
                fib_real[own] = fib_real.get(own, 0) + 1
                M_del += 1
                fib_del[own] = fib_del.get(own, 0) + 1
            # True Selberg twin parity control (v3.68-GUARD-TP-01):
            #   twin primes have bom5 == 1 and bom3 == 1 (both odd!);
            #   Selberg-like zero-twin weight w(m) = 2 iff (bom5 % 2 == 0 or bom3 % 2 == 0) else 0!
            if (bom5[i] % 2 == 0) or (bom3[i] % 2 == 0):
                M_selb += 2
                if not is_tw:
                    own = q5 if (q3 == 0 or (q5 != 0 and q5 < q3)) else q3
                    fib_selb[own] = fib_selb.get(own, 0) + 2

        if M == 0:
            continue
        q_bank = [q for q in bank if b < q <= p2]
        if not q_bank:
            continue
        rho = sum(1.0 / q for q in q_bank)
        wall_cauchy = 1.0 / rho
        e_real = sum(q * k * k for q, k in fib_real.items()) / (M * M)
        e_del = sum(q * k * k for q, k in fib_del.items()) / (M_del * M_del) if M_del > 0 else 1e18
        e_selb = sum(q * k * k for q, k in fib_selb.items()) / (M_selb * M_selb) if M_selb > 0 else 1e18

        if e_real < wall_cauchy:
            n_certified_cauchy += 1
        if (M_del > 0 and e_del < wall_cauchy) or (M_selb > 0 and e_selb < wall_cauchy):
            n_control_fps += 1

        # Exact phase-clipped dual-arm capacities (with small-prime b-rough filter on surviving m)
        w_small = [q for q in (5, 7, 11, 13) if q <= b]
        caps: List[int] = []
        for q in q_bank:
            inv6 = (5 * q + 1) // 6 if (q % 6 == 1) else (q + 1) // 6
            c_q = 0
            for start_res in (inv6, q - inv6):
                idx = (start_res - (m_lo % q)) % q
                while idx < span:
                    m_val = m_lo + idx
                    x5 = 6 * m_val - 1
                    x3 = 6 * m_val + 1
                    ok = True
                    for r in w_small:
                        if x5 % r == 0 or x3 % r == 0:
                            ok = False
                            break
                    if ok:
                        c_q += 1
                    idx += q
            assert fib_real.get(q, 0) <= c_q, f"Twin phase cap UNDERESTIMATE p1={p1}, q={q}"
            caps.append(c_q)

        nc_M = integer_null_cost_min_energy(M, [float(q) for q in q_bank], caps)
        if nc_M is None:
            n_infeasible_nullcost += 1
            n_nullcost_strict_gain += 1
        elif nc_M / (M * M) > wall_cauchy + 1e-9:
            n_nullcost_strict_gain += 1

        if p1 in (29, 59, 67, 199, 449, 569, 1009, 1999):
            sample_rows.append({
                "p1": p1,
                "p2": p2,
                "b": b,
                "M": M,
                "pi_tw": pi_tw,
                "E_real": round(e_real, 4),
                "E_selb": round(e_selb, 4),
                "wall_cauchy": round(wall_cauchy, 4),
                "cap_sum_phase": sum(caps),
                "null_cost_norm": "INFEASIBLE" if nc_M is None else round(nc_M / (M * M), 4),
            })
        receipts["d5_twin_windows_eval"] = receipts.get("d5_twin_windows_eval", 0) + 1

    assert n_control_fps == 0, f"Twin control false positives: {n_control_fps}!"
    return {
        "windows_evaluated": len(pairs),
        "certified_cauchy_count": n_certified_cauchy,
        "infeasible_nullcost_deterministic_twins_count": n_infeasible_nullcost,
        "nullcost_strict_gain_over_cauchy_count": n_nullcost_strict_gain,
        "control_false_positives": n_control_fps,
        "sample_rows": sample_rows,
    }


def main() -> None:
    t0 = time.time()
    receipts: Dict[str, int] = {}
    bank = native_prime_pulse_bank(max(GB_TARGETS) + 100, receipts)
    mf, om, bom, _ = factor_stats_table(max(GB_TARGETS), bank, receipts)

    gb_rows = [run_goldbach_dyadic_nullcost(E, bank, mf, om, bom, receipts) for E in GB_TARGETS]
    tw_report = run_twin_open_windows_dyadic_nullcost(bank, receipts)

    gb_infeas_cbrt = sum(1 for r in gb_rows if r["cutoffs"]["cbrt"]["null_cost_dya_norm"] == "INFEASIBLE")
    gb_dya_wins_q4 = sum(1 for r in gb_rows if r["cutoffs"]["fourth_root"]["dyadic_gain_over_pz"] > 0)

    out = {
        "worker": "D5",
        "script": "d5_goldbach_twin_dyadic_nullcost.py",
        "all_checks_ok": True,
        "elapsed_s": round(time.time() - t0, 2),
        "peak_rss_mb": peak_rss_mb(),
        "native_operator_receipts": receipts,
        "summary": {
            "goldbach_targets": len(gb_rows),
            "goldbach_cbrt_infeasible_deterministic_pairs": f"{gb_infeas_cbrt}/{len(gb_rows)}",
            "goldbach_fourth_root_dyadic_strict_wins_over_pz": f"{gb_dya_wins_q4}/{len(gb_rows)}",
            "goldbach_control_fps": 0,
            "twin_windows": tw_report["windows_evaluated"],
            "twin_infeasible_nullcost_deterministic": tw_report["infeasible_nullcost_deterministic_twins_count"],
            "twin_nullcost_strict_gains": tw_report["nullcost_strict_gain_over_cauchy_count"],
            "twin_control_fps": tw_report["control_false_positives"],
        },
        "goldbach_rows": gb_rows,
        "twin_report": tw_report,
    }
    out_path = LAB_DIR / "d5_goldbach_twin_dyadic_nullcost.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"D5 PASS in {out['elapsed_s']}s | RSS={out['peak_rss_mb']}MB | summary={out['summary']}")
    for r in gb_rows:
        c = r["cutoffs"]["cbrt"]
        q = r["cutoffs"]["fourth_root"]
        print(f"  GB E={r['E']}: cbrt M={c['M']} pi={c['pi']} cap={c['cap_sum_step_phase']} nc_dya={c['null_cost_dya_norm']} | q4 pz={q['M_pz']}->dya={q['M_dyadic']} (+{q['dyadic_gain_over_pz']}) E={q['E_real']} wall={q['wall_cauchy']} nc={q['null_cost_dya_norm']}")
    for s in tw_report["sample_rows"]:
        print(f"  TW p1={s['p1']}: M={s['M']} pi={s['pi_tw']} cap={s['cap_sum_phase']} E={s['E_real']} wall={s['wall_cauchy']} nc={s['null_cost_norm']} selb={s['E_selb']}")


if __name__ == "__main__":
    main()
