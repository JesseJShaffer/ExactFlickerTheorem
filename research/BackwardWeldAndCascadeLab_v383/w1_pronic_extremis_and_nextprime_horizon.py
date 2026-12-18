#!/usr/bin/env python3
"""
Worker W1 (`v3.83-research`): Cascades C4 (`ExtremisScales` + `PronicRungBracket`)
and C6 (`PowerStretchBackfill` `(z+1)^k -> (nextPrimeAbove z)^k` Onset Horizon).

Paired EFT-ON vs EFT-OFF Ablation:
- C4: `EFT-OFF` = bare `min(fLog, pLog)` `harmonicUpper` vs
      `EFT-ON`  = `min(fLog, pLog, pronicFloor)` `harmonicUpperPronic` on exact Goldbach Extremis banks.
- C6: `EFT-OFF` = `(z + 1)^k` horizon vs
      `EFT-ON`  = `(nextPrimeAbove z)^k` horizon (`0` extra primes struck, `0` misclassified composites).
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List

from eft_v383_carrier import (
    build_pulse_owners_and_primes,
    flexp_nat,
    flog_nat,
    grid_coord_010_013,
    icbrt_nat,
    isqrt_nat,
    lifted_quotient_shear_163,
    next_prime_above,
    peak_rss_mb,
    plog_and_pexp_nat,
    pronic_floor_nat,
    pronic_nat,
)

OUT_DIR = Path(__file__).resolve().parent


def harmonic_bounds_for_bank(
    bank: List[int], primes: List[int]
) -> Dict[str, Fraction]:
    h_exact = Fraction(0)
    h_off = Fraction(0)
    h_on = Fraction(0)
    for q in bank:
        h_exact += Fraction(1, q)
        f_up = Fraction(1, flexp_nat(flog_nat(q)))
        _, p_anc = plog_and_pexp_nat(q, primes)
        p_up = Fraction(1, p_anc)
        pr_up = Fraction(1, pronic_nat(pronic_floor_nat(q)))
        u_off = min(f_up, p_up)
        u_on = min(u_off, pr_up)
        h_off += u_off
        h_on += u_on
    return {"exact": h_exact, "off_flog_plog": h_off, "on_with_pronic": h_on}


def run_c4_extremis_pronic(primes: List[int], receipts: Dict[str, int]) -> Dict[str, Any]:
    # 37 landmarks spanning E = 1,000 up to E = 223,093,290 (Stage23DonorWindow) and 250,000,000
    landmarks = [
        1_000, 2_000, 4_000, 8_000, 12_000, 20_000, 30_000, 50_000, 75_000, 100_000,
        150_000, 200_000, 300_000, 500_000, 750_000, 1_000_000, 1_500_000, 2_000_000,
        3_000_000, 5_000_000, 8_000_000, 12_000_000, 18_000_000, 25_000_000, 35_000_000,
        50_000_000, 70_000_000, 90_000_000, 110_000_000, 130_000_000, 150_000_000,
        175_000_000, 195_000_000, 210_000_000, 223_093_290, 235_000_000, 250_000_000,
    ]
    rows: List[Dict[str, Any]] = []
    off_lt1 = 0
    on_lt1 = 0
    strict_wins = 0
    for E in landmarks:
        c = icbrt_nat(E)
        s = isqrt_nat(E)
        # Anchor check via #010/#013 and #163
        p0 = next_prime_above(c, primes)
        _ = grid_coord_010_013(E, flexp_nat(flog_nat(c)), p0, receipts)
        _ = lifted_quotient_shear_163(E, 6, p0, receipts)
        bank = [p for p in primes if c < p <= s and (E % p != 0)]
        hb = harmonic_bounds_for_bank(bank, primes)
        ex_f = float(hb["exact"])
        off_f = float(hb["off_flog_plog"])
        on_f = float(hb["on_with_pronic"])
        if hb["off_flog_plog"] < 1:
            off_lt1 += 1
        if hb["on_with_pronic"] < 1:
            on_lt1 += 1
        if hb["on_with_pronic"] < hb["off_flog_plog"]:
            strict_wins += 1
        assert hb["exact"] <= hb["on_with_pronic"] <= hb["off_flog_plog"]
        rows.append({
            "E": E,
            "icbrt": c,
            "isqrt": s,
            "bank_size": len(bank),
            "h_exact": round(ex_f, 6),
            "h_off_flog_plog": round(off_f, 6),
            "h_on_with_pronic": round(on_f, 6),
            "off_head_lt_1": hb["off_flog_plog"] < 1,
            "on_head_lt_1": hb["on_with_pronic"] < 1,
            "overshoot_off_ratio": round(off_f / ex_f, 4) if ex_f > 0 else 1.0,
            "overshoot_on_ratio": round(on_f / ex_f, 4) if ex_f > 0 else 1.0,
            "compression_gain_x": round(off_f / on_f, 4) if on_f > 0 else 1.0,
        })
    # Also evaluate the ACTUAL full `extremis_curve_cs` `hcs` inequality
    # `H_up * G < (1 - H_up - D/V)^2` on exact Extremis windows up to E = 1,000,000!
    hcs_targets = [10_000, 20_000, 50_000, 100_000, 200_000, 500_000, 1_000_000]
    hcs_rows: List[Dict[str, Any]] = []
    hcs_off_pass = 0
    hcs_on_pass = 0
    pset = set(primes)
    for E in hcs_targets:
        c = icbrt_nat(E)
        s = isqrt_nat(E)
        p0 = next_prime_above(c, primes)
        upper_lim = min(p0 * p0, E // 2)
        bank = [p for p in primes if c < p <= s and (E % p != 0)]
        # Match Lean `extremisCarrierV E` (bilatHeadRough on [7, p0^2): both a and E-a are c-rough)
        # and `extremisDivisorHits E` (a in V where some prime q > c dividing E also divides E - a; usually 0!)
        carrier_v: List[int] = []
        for a in range(7, upper_lim, 2):
            if a not in pset:
                continue
            b = E - a
            if b <= 1:
                continue
            # Check both a and b have no prime factor <= c
            ok_b = True
            for p in primes:
                if p > c:
                    break
                if b % p == 0:
                    ok_b = False
                    break
            if ok_b:
                carrier_v.append(a)
        v_card = len(carrier_v)
        # extremisDivisorHits: prime q in (c, sqrt(E)] dividing E and E - a
        e_div_primes = [p for p in primes if c < p <= s and (E % p == 0)]
        div_hits = sum(1 for a in carrier_v if any((E - a) % q == 0 for q in e_div_primes))
        gram_num = Fraction(0)
        v_frac = Fraction(v_card)
        for q in bank:
            hits_q = sum(1 for a in carrier_v if (E - a) % q == 0)
            diff = Fraction(hits_q) - v_frac / Fraction(q)
            gram_num += Fraction(q) * diff * diff
        gram_rat = gram_num / (v_frac * v_frac)
        hb = harmonic_bounds_for_bank(bank, primes)
        d_over_v = Fraction(div_hits, v_card)
        # Check exact `hhead` and `hcs` for OFF (fLog ∩ pLog) vs ON (fLog ∩ pLog ∩ pronic)
        off_ok = (hb["off_flog_plog"] + d_over_v < 1) and (
            hb["off_flog_plog"] * gram_rat < (1 - hb["off_flog_plog"] - d_over_v) ** 2
        )
        on_ok = (hb["on_with_pronic"] + d_over_v < 1) and (
            hb["on_with_pronic"] * gram_rat < (1 - hb["on_with_pronic"] - d_over_v) ** 2
        )
        if off_ok:
            hcs_off_pass += 1
        if on_ok:
            hcs_on_pass += 1
        hcs_rows.append({
            "E": E,
            "V_card": v_card,
            "D_over_V": round(float(d_over_v), 5),
            "gram_rat": round(float(gram_rat), 6),
            "h_off": round(float(hb["off_flog_plog"]), 5),
            "h_on": round(float(hb["on_with_pronic"]), 5),
            "off_margin_lhs_minus_rhs": round(
                float(hb["off_flog_plog"] * gram_rat - (1 - hb["off_flog_plog"] - d_over_v) ** 2), 6
            ),
            "on_margin_lhs_minus_rhs": round(
                float(hb["on_with_pronic"] * gram_rat - (1 - hb["on_with_pronic"] - d_over_v) ** 2), 6
            ),
            "hcs_off_pass": off_ok,
            "hcs_on_pass": on_ok,
        })

    return {
        "landmarks_tested": len(landmarks),
        "eft_off_head_lt_1_count": off_lt1,
        "eft_on_head_lt_1_count": on_lt1,
        "eft_on_strictly_tighter_count": strict_wins,
        "max_on_overshoot_ratio": max(r["overshoot_on_ratio"] for r in rows),
        "min_compression_gain_x": min(r["compression_gain_x"] for r in rows),
        "max_compression_gain_x": max(r["compression_gain_x"] for r in rows),
        "hcs_targets_tested": len(hcs_rows),
        "hcs_off_pass_count": hcs_off_pass,
        "hcs_on_pass_count": hcs_on_pass,
        "hcs_rows": hcs_rows,
        "samples": rows,
    }


def run_c6_nextprime_horizon(
    owner_first: List[int], primes: List[int], receipts: Dict[str, int]
) -> Dict[str, Any]:
    # Test exact z-rough square (k=2) and cubic (k=3) horizons
    z_list = [11, 19, 31, 61, 97, 131, 199, 241, 307, 397, 509]
    cases: List[Dict[str, Any]] = []
    total_k2_extra_primes = 0
    total_k3_extra_band_width = 0
    zero_misclassifications = True
    for z in z_list:
        p_next = next_prime_above(z, primes)
        _ = grid_coord_010_013(p_next * p_next, 6, p_next, receipts)
        # k = 2 exact square cutoff: EVERY z-rough x in (z, p_next^2) MUST be prime!
        off_hi_2 = (z + 1) ** 2
        on_hi_2 = p_next ** 2
        extra_primes_k2 = 0
        for x in range(off_hi_2, on_hi_2):
            if owner_first[x] > z:
                if owner_first[x] != x:
                    zero_misclassifications = False
                else:
                    extra_primes_k2 += 1
        total_k2_extra_primes += extra_primes_k2

        # k = 3 exact cubic cutoff: EVERY z-rough x < p_next^3 MUST have bigOmega(x) <= 2!
        off_hi_3 = (z + 1) ** 3
        on_hi_3 = p_next ** 3
        extra_width_k3 = on_hi_3 - off_hi_3
        total_k3_extra_band_width += extra_width_k3
        gain_k2_pct = round(100.0 * (on_hi_2 - off_hi_2) / off_hi_2, 2)
        gain_k3_pct = round(100.0 * extra_width_k3 / off_hi_3, 2)

        # Exhaustively verify bigOmega < 3 on the bonus cubic strip when on_hi_3 <= len(owner_first)
        cubic_verified_exact = False
        cubic_extra_survivors = 0
        if on_hi_3 <= len(owner_first):
            cubic_verified_exact = True
            for x in range(off_hi_3, on_hi_3):
                if owner_first[x] > z:
                    q = owner_first[x]
                    cof = x // q
                    if cof > 1 and owner_first[cof] != cof:
                        zero_misclassifications = False
                    cubic_extra_survivors += 1

        cases.append({
            "z": z,
            "next_prime_above_z": p_next,
            "gap_p_minus_z": p_next - z,
            "k2_off_hi": off_hi_2,
            "k2_on_hi": on_hi_2,
            "k2_horizon_gain_pct": gain_k2_pct,
            "k2_extra_free_primes": extra_primes_k2,
            "k3_off_hi": off_hi_3,
            "k3_on_hi": on_hi_3,
            "k3_horizon_gain_pct": gain_k3_pct,
            "k3_verified_exact_in_table": cubic_verified_exact,
            "k3_extra_zrough_survivors": cubic_extra_survivors,
        })
    return {
        "z_cases_tested": len(z_list),
        "zero_misclassifications": zero_misclassifications,
        "total_k2_extra_free_primes": total_k2_extra_primes,
        "z199_to_211_k3_gain_pct": next(c["k3_horizon_gain_pct"] for c in cases if c["z"] == 199),
        "eft_on_beats_off_all_cases": all(c["k3_on_hi"] > c["k3_off_hi"] for c in cases),
        "cases": cases,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts: Dict[str, int] = {}
    owner_first, primes = build_pulse_owners_and_primes(1_100_000, receipts)
    c4 = run_c4_extremis_pronic(primes, receipts)
    c6 = run_c6_nextprime_horizon(owner_first, primes, receipts)

    eft_ok = (
        c4["eft_on_strictly_tighter_count"] == c4["landmarks_tested"]
        and c4["min_compression_gain_x"] > 1.5
        and c4["hcs_on_pass_count"] > c4["hcs_off_pass_count"]
        and c6["zero_misclassifications"]
        and c6["eft_on_beats_off_all_cases"]
    )
    out = {
        "schema": "BackwardWeldAndCascadeLab_v383_W1",
        "worker": "W1_PronicExtremis_And_NextPrimeHorizon",
        "cascades": ["C4", "C6"],
        "all_checks_ok": eft_ok,
        "c4_pronic_extremis": c4,
        "c6_nextprime_horizon": c6,
        "eft_on_strictly_beats_eft_off": eft_ok,
        "native_operator_receipts": receipts,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    out_path = OUT_DIR / "w1_pronic_extremis_and_nextprime_horizon.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps({
        "c4_off_lt1": f"{c4['eft_off_head_lt_1_count']}/{c4['landmarks_tested']}",
        "c4_on_lt1": f"{c4['eft_on_head_lt_1_count']}/{c4['landmarks_tested']}",
        "c4_hcs_off_vs_on": f"{c4['hcs_off_pass_count']}/{c4['hcs_targets_tested']} -> {c4['hcs_on_pass_count']}/{c4['hcs_targets_tested']}",
        "c4_max_on_overshoot": c4["max_on_overshoot_ratio"],
        "c4_gain_range_x": [c4["min_compression_gain_x"], c4["max_compression_gain_x"]],
        "c6_zero_misclass": c6["zero_misclassifications"],
        "c6_z199_k3_gain_pct": c6["z199_to_211_k3_gain_pct"],
        "c6_total_k2_extra_primes": c6["total_k2_extra_free_primes"],
        "eft_on_beats_off": out["eft_on_strictly_beats_eft_off"],
        "elapsed_sec": out["elapsed_sec"],
    }, indent=2))


if __name__ == "__main__":
    main()
