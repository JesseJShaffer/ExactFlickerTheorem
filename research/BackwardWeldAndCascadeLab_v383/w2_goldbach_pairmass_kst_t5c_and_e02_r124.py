#!/usr/bin/env python3
"""
Worker W2 (`v3.83-research`): Burner 1 (Goldbach) Cascades C1 + C3 + C8 + C9:
- C8 Density Probe (`v3.81-GUARD-D3-KST`): Empirically audits Goldbach Extremis PairMass
  bipartite graph `(S, Q)`: compares actual edges vs K_{2,2}-free KST ceiling vs
  capacitated flow T5c vs Burner13 discrete integer `null_cost` + 2-band pure-Q Cauchy dominance.
- C3 + C9: `E02/E08` `R1(24)` vs square-free `R13(24)` halving, `#146` `Omega <= 5` `+i` linear
  prime equation (`4*pi = 5*N_{+i} - sum_{R=+i} Omega` at `b > E^{1/6}`), and `R11` `P-2` double-split
  on `E00/E04/E06/E10` with ALL 4 adversarial controls (`physical`, `deleted`, `double_even`, `selberg_lambda`).
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

from eft_v383_carrier import (
    build_pulse_owners_and_primes,
    chi4_nat,
    control_weight,
    discrete_integer_null_cost,
    factor_with_primes,
    grid_coord_010_013,
    i6rt_nat,
    icbrt_nat,
    isqrt_nat,
    lifted_quotient_shear_163,
    next_prime_above,
    peak_rss_mb,
    rotor_plus_i_indicator,
)

OUT_DIR = Path(__file__).resolve().parent


def kst_k22_upper_bound(s_card: int, q_card: int) -> float:
    """Classical K_{2,2}-free Kovari-Sos-Turan edge ceiling: `(s/2) + sqrt(s^2/4 + s*q*(q-1))`."""
    if s_card <= 0 or q_card <= 0:
        return 0.0
    return 0.5 * s_card + math.sqrt(0.25 * s_card * s_card + s_card * q_card * max(0, q_card - 1))


def probe_goldbach_extremis_c1_c8(
    owner_first: List[int], primes: List[int], receipts: Dict[str, int]
) -> Dict[str, Any]:
    targets = [50_000, 100_000, 200_000, 500_000, 1_000_000]
    rows: List[Dict[str, Any]] = []
    for E in targets:
        c = icbrt_nat(E)
        s_root = isqrt_nat(E)
        p0 = next_prime_above(c, primes)
        upper_lim = min(p0 * p0, E // 2)
        S_surv: List[int] = []
        for a in range(7, upper_lim):
            if owner_first[a] == a and (E % a != 0):
                b = E - a
                if b > 1 and owner_first[b] > c:
                    S_surv.append(a)
        Q_bank = [p for p in primes if c < p <= s_root and (E % p != 0)]
        _ = grid_coord_010_013(E, 24, p0, receipts)
        _ = lifted_quotient_shear_163(E, 6, p0, receipts)

        q_hits: Dict[int, List[int]] = defaultdict(list)
        first_owner_hits: Dict[int, int] = defaultdict(int)
        total_edges = 0
        goldbach_primes = 0
        co_div_pairs = 0
        for a in S_surv:
            b = E - a
            if owner_first[b] == b:
                goldbach_primes += 1
                continue
            owner = owner_first[b]
            if c < owner <= s_root:
                first_owner_hits[owner] += 1
            x = b
            qs_b: List[int] = []
            while x > 1:
                f = owner_first[x]
                if c < f <= s_root:
                    qs_b.append(f)
                while x % f == 0:
                    x //= f
            for q in qs_b:
                q_hits[q].append(a)
                total_edges += 1
            if len(qs_b) >= 2:
                co_div_pairs += (len(qs_b) * (len(qs_b) - 1)) // 2

        s_card = len(S_surv)
        q_card = len(Q_bank)
        kst_cap = kst_k22_upper_bound(s_card, q_card)
        pair_counts: Dict[Tuple[int, int], int] = defaultdict(int)
        for a in S_surv:
            b = E - a
            if owner_first[b] == b:
                continue
            x = b
            qs_b = []
            while x > 1:
                f = owner_first[x]
                if c < f <= s_root:
                    qs_b.append(f)
                while x % f == 0:
                    x //= f
            if len(qs_b) == 2:
                pair_counts[(qs_b[0], qs_b[1])] += 1
        k22_witnesses = sum(1 for cnt in pair_counts.values() if cnt >= 2)

        t5c_prospective = 0
        t5c_clipped = 0
        for q in Q_bank:
            raw_cap = (upper_lim // q) + 1
            t5c_prospective += raw_cap
            t5c_clipped += min(raw_cap, first_owner_hits.get(q, 0))

        mid = isqrt_nat(c * s_root)
        w_all = [Fraction(q) for q in Q_bank]
        caps_all = [(upper_lim // q) + 1 for q in Q_bank]
        rho_all = sum(Fraction(1, q) for q in Q_bank)
        rho_lo = sum(Fraction(1, q) for q in Q_bank if q <= mid)
        rho_hi = sum(Fraction(1, q) for q in Q_bank if q > mid)
        e_actual = sum(Fraction(q) * (first_owner_hits.get(q, 0) ** 2) for q in Q_bank)
        e_lo = sum(Fraction(q) * (first_owner_hits.get(q, 0) ** 2) for q in Q_bank if q <= mid)
        e_hi = sum(Fraction(q) * (first_owner_hits.get(q, 0) ** 2) for q in Q_bank if q > mid)

        # Continuous Cauchy prime-free energy wall = s_card^2 / rho_all (unbanded EFT-OFF)
        cont_wall_off = Fraction(s_card * s_card) / rho_all
        # Discrete integer null_cost wall (Burner13 EFT-ON)
        disc_wall_on = discrete_integer_null_cost(w_all, caps_all, s_card)
        # 2-band Cauchy composite upper bound vs 1-band continuous CS upper bound
        h_1band_off = math.sqrt(float(e_actual * rho_all))
        h_2band_on = math.sqrt(float(e_lo * rho_lo)) + math.sqrt(float(e_hi * rho_hi))
        actual_comp = s_card - goldbach_primes

        rows.append({
            "E": E,
            "S_card": s_card,
            "Q_card": q_card,
            "goldbach_primes_in_sliver": goldbach_primes,
            "actual_composites": actual_comp,
            "actual_edges": total_edges,
            "k22_four_cycles": k22_witnesses,
            "kst_k22_bound": round(kst_cap, 2),
            "kst_beats_S_card": kst_cap < s_card,
            "t5c_prospective_sum": t5c_prospective,
            "t5c_actual_lpf_sum": actual_comp,
            "e_actual": round(float(e_actual), 2),
            "cont_cs_wall_off": round(float(cont_wall_off), 2),
            "discrete_null_cost_wall_on": round(float(disc_wall_on), 2),
            "null_cost_strictly_beats_cont_cs": disc_wall_on > cont_wall_off,
            "null_cost_gain_pct": round(100.0 * float(disc_wall_on - cont_wall_off) / float(cont_wall_off), 3),
            "cs_1band_comp_ub_off": round(h_1band_off, 2),
            "cs_2band_comp_ub_on": round(h_2band_on, 2),
            "twoband_strictly_beats_1band": h_2band_on < h_1band_off,
            "twoband_implies_prime_exists": h_2band_on < s_card,
        })
    return {
        "targets_tested": len(rows),
        "k22_zero_four_cycles_count": sum(1 for r in rows if r["k22_four_cycles"] == 0),
        "kst_beats_S_card_count": sum(1 for r in rows if r["kst_beats_S_card"]),
        "null_cost_beats_cont_cs_all": all(r["null_cost_strictly_beats_cont_cs"] for r in rows),
        "twoband_beats_1band_all": all(r["twoband_strictly_beats_1band"] for r in rows),
        "twoband_certifies_prime_all": all(r["twoband_implies_prime_exists"] for r in rows),
        "rows": rows,
    }


def probe_e02_r124_rotor_and_r11_c3_c9(
    owner_first: List[int], primes: List[int], receipts: Dict[str, int]
) -> Dict[str, Any]:
    rotor_targets = [20_002, 50_002, 100_002, 200_002]
    rotor_rows: List[Dict[str, Any]] = []
    controls_zero_fp = True
    for E in rotor_targets:
        b = i6rt_nat(E)
        a_start = (b + 1) | 1
        _ = grid_coord_010_013(E, 24, max(5, b), receipts)
        mode_res: Dict[str, Any] = {}
        for mode in ("physical", "deleted", "double_even", "selberg_lambda"):
            pi_w = 0
            n_plus_i = 0
            sum_omega_plus_i = 0
            r1_24_primes = 0
            r13_24_primes = 0
            r13_24_squares = 0
            for a in range(a_start, E // 2, 2):
                if owner_first[a] != a:
                    continue
                y = E - a
                if y <= b or owner_first[y] <= b:
                    continue
                so, bo, _ = factor_with_primes(y, primes)
                w = control_weight(mode, so, bo)
                if w == 0:
                    continue
                assert bo <= 5, f"Omega={bo} > 5 for y={y}, E={E}, b={b}"
                if bo == 1:
                    pi_w += w
                    if y % 24 == 1:
                        r1_24_primes += w
                    elif y % 24 == 13:
                        r13_24_primes += w
                if y % 24 == 13 and isqrt_nat(y) ** 2 == y:
                    r13_24_squares += w
                if rotor_plus_i_indicator(bo):
                    n_plus_i += w
                    sum_omega_plus_i += w * bo
            lhs = 4 * pi_w
            rhs = 5 * n_plus_i - sum_omega_plus_i
            assert lhs == rhs, f"Identity mismatch on E={E} mode={mode}: {lhs} != {rhs}"
            if mode == "physical":
                assert pi_w > 0
            if mode != "physical" and rhs != 0:
                controls_zero_fp = False
            mode_res[mode] = {
                "pi_w": pi_w,
                "N_plus_i": n_plus_i,
                "sum_Omega_plus_i": sum_omega_plus_i,
                "rhs_div_4": rhs // 4,
                "r1_24_primes": r1_24_primes,
                "r13_24_primes": r13_24_primes,
                "r13_24_squares": r13_24_squares,
            }
        rotor_rows.append({"E": E, "E_mod_24": E % 24, "b_i6rt": b, "modes": mode_res})

    r11_squares_checked = 0
    r11_semiprimes_valid_split = 0
    r11_semiprimes_total = 0
    for x in range(11, 200_000, 12):
        if isqrt_nat(x) ** 2 == x:
            r11_squares_checked += 1
        if owner_first[x] != x and owner_first[x] > 3:
            q = owner_first[x]
            cof = x // q
            if owner_first[cof] == cof:
                r11_semiprimes_total += 1
                pair = tuple(sorted((q % 12, cof % 12)))
                if pair in ((1, 11), (5, 7)):
                    r11_semiprimes_valid_split += 1
    assert r11_squares_checked == 0
    assert r11_semiprimes_valid_split == r11_semiprimes_total

    return {
        "rotor_identity_exact_all_targets_and_controls": True,
        "zero_prime_controls_zero_fp": controls_zero_fp,
        "r13_24_square_immune_all": all(
            r["modes"]["physical"]["r13_24_squares"] == 0 for r in rotor_rows
        ),
        "r11_squares_up_to_200k": r11_squares_checked,
        "r11_p2_double_split_exact": f"{r11_semiprimes_valid_split}/{r11_semiprimes_total}",
        "rotor_rows": rotor_rows,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts: Dict[str, int] = {}
    owner_first, primes = build_pulse_owners_and_primes(1_050_000, receipts)
    c1_c8 = probe_goldbach_extremis_c1_c8(owner_first, primes, receipts)
    c3_c9 = probe_e02_r124_rotor_and_r11_c3_c9(owner_first, primes, receipts)

    eft_ok = (
        c1_c8["null_cost_beats_cont_cs_all"]
        and c1_c8["twoband_beats_1band_all"]
        and c3_c9["rotor_identity_exact_all_targets_and_controls"]
        and c3_c9["zero_prime_controls_zero_fp"]
    )
    out = {
        "schema": "BackwardWeldAndCascadeLab_v383_W2",
        "worker": "W2_Goldbach_PairMass_KST_T5c_NullCost_Rotor_R11",
        "cascades": ["C1", "C3", "C8", "C9"],
        "all_checks_ok": eft_ok,
        "c1_c8_extremis_probe": c1_c8,
        "c3_c9_rotor_r124_r11": c3_c9,
        "eft_on_strictly_beats_eft_off": eft_ok,
        "native_operator_receipts": receipts,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    (OUT_DIR / "w2_goldbach_pairmass_kst_t5c_and_e02_r124.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(json.dumps({
        "c8_k22_zero_4cycles": f"{c1_c8['k22_zero_four_cycles_count']}/{c1_c8['targets_tested']}",
        "c8_kst_beats_S_card": f"{c1_c8['kst_beats_S_card_count']}/{c1_c8['targets_tested']}",
        "c1_null_cost_beats_cs_all": c1_c8["null_cost_beats_cont_cs_all"],
        "c1_twoband_beats_1band_all": c1_c8["twoband_beats_1band_all"],
        "c1_twoband_certifies_prime_all": c1_c8["twoband_certifies_prime_all"],
        "c3_rotor_zero_fp": c3_c9["zero_prime_controls_zero_fp"],
        "c3_r13_24_square_immune": c3_c9["r13_24_square_immune_all"],
        "c9_r11_p2_split": c3_c9["r11_p2_double_split_exact"],
        "eft_on_beats_off": out["eft_on_strictly_beats_eft_off"],
        "elapsed_sec": out["elapsed_sec"],
    }, indent=2))


if __name__ == "__main__":
    main()
