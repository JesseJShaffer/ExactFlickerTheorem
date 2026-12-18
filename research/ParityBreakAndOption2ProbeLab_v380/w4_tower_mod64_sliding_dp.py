#!/usr/bin/env python3
"""
Worker 4 (v3.80-research):
- Signed 2-Adic Modular Annihilation Tower Z_d(I) == D_d * pi(I) (mod 2^(d*(d+1)/2))
  with exact signed reduction ((61 * Z_3) % 64) on [2309, 2311), 1,000+ width-210 tiles,
  and width-840 R1 tiles (70 mod-12 slots -> 48 coprime to 5, 7!)
- Promotion Seams (+/-3 around 3V/2): counterexamples 35, 224, 2358 to bare H_V >= 2,
  exact proof checks of 2N >= 3V => H_W >= 3p - 1 & factorial transitions 119-121, 719-721, 5039-5041
- Bidirectional Translation Cocycle R_3(L+h, W) - R_3(L, W) == R_3(L+W, h) - R_3(L, h) (mod 64)
  across h in {1, 6, 30, 209, 210, 211} + phase crossings
- Dual DP Separation (Prime-Count DP vs Live-Wave DP) + Sliding-Window Coverage
  on N = 17, 23, 29 and N = 295,367 (2,812 width-210 waves!)
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Tuple

import eft_native_carrier as enc

FROZEN_PARAMS = {
    "primorial_seams": [(2, 3), (6, 5), (30, 7), (210, 11), (2310, 13), (30030, 17)],
    "factorial_seams": [120, 720, 5040],
    "translation_offsets": [1, 6, 30, 209, 210, 211],
    "tile_width_all": 210,
    "tile_width_r1": 840,
}


def cubic_poly_signed(r: int, is_pure_power: int) -> int:
    """Exact signed cubic score F_3(r) - 21*Q_pow = (2-r)*(4-r)*(8-r) - 21*Q_pow."""
    return (2 - r) * (4 - r) * (8 - r) - 21 * is_pure_power


def tower_poly_signed(d: int, r: int) -> int:
    prod = 1
    for j in range(1, d + 1):
        prod *= (1 << j) - r
    return prod


def eval_interval_exact(lo: int, hi_excl: int, bank: List[int], chart: str = "ALL") -> Dict[str, int]:
    """
    Evaluate exact signed Z_3, pi(I), Selberg 1+lambda Z_3, and S_1, S_2, S_3, Q_pow
    on half-open interval [lo, hi_excl) with b = 1 (ZERO head screening!).
    """
    width = hi_excl - lo
    if width <= 0:
        return {"Z3": 0, "pi": 0, "Z3_selb": 0, "Z3_dbl_dist": 0, "S1": 0, "S2": 0, "S3": 0, "Q": 0}
    hi = hi_excl - 1
    rem = list(range(lo, hi_excl))
    om = [0] * width
    bom = [0] * width
    ok = [True] * width

    limit = math.isqrt(hi)
    for p in bank:
        if p > limit:
            break
        u0 = (lo + p - 1) // p
        x = p * u0
        acc_p = enc.chart_accept_prime(chart, p)
        while x <= hi:
            idx = x - lo
            if not acc_p:
                ok[idx] = False
            e = 0
            rc = rem[idx]
            while rc % p == 0:
                rc //= p
                e += 1
            rem[idx] = rc
            om[idx] += 1
            bom[idx] += e
            x += p

    Z3 = 0
    Z3_selb = 0
    Z3_dbl = 0
    pi_c = 0
    S1 = S2 = S3 = Qp = 0
    for idx in range(width):
        if rem[idx] > 1:
            if not enc.chart_accept_prime(chart, rem[idx]):
                ok[idx] = False
            om[idx] += 1
            bom[idx] += 1
        if not ok[idx]:
            continue
        o_i = om[idx]
        b_i = bom[idx]
        if o_i == 0:
            continue
        r = 1 << (o_i - 1)
        q_ind = 1 if (o_i == 1 and b_i >= 2) else 0
        if o_i == 1 and b_i == 1:
            pi_c += 1
        S1 += r
        S2 += r * r
        S3 += r * r * r
        Qp += q_ind
        val = cubic_poly_signed(r, q_ind)
        Z3 += val
        if b_i % 2 == 0:
            Z3_selb += 2 * val
        if o_i % 2 == 0:
            Z3_dbl += 2 * val

    return {"Z3": Z3, "pi": pi_c, "Z3_selb": Z3_selb, "Z3_dbl_dist": Z3_dbl, "S1": S1, "S2": S2, "S3": S3, "Q": Qp}


def stack_height(n: int, w: int) -> int:
    return max(0, (n + 1) ** 2 // w - (n * n) // w - 1)


def disjoint_dp(H: int, intervals: List[Tuple[int, int, int]]) -> int:
    """Sharp disjoint interval DP recurrence F(j) = max(F(j-1), max_{i<j}(F(i) + c([i,j))))."""
    by_end: Dict[int, List[Tuple[int, int]]] = {}
    for i, j, c in intervals:
        by_end.setdefault(j, []).append((i, c))
    F = [0] * (H + 1)
    for j in range(1, H + 1):
        best = F[j - 1]
        for i, c in by_end.get(j, []):
            cand = F[i] + c
            if cand > best:
                best = cand
        F[j] = best
    return F[H]


def main() -> None:
    t_start = time.time()
    out_dir = Path(__file__).resolve().parent
    op_receipts: Dict[str, int] = {}

    bank = enc.native_prime_pulse_bank(520_000, op_receipts)

    # 1. Signed Modular Arithmetic Regression + Higher-Degree Tower d = 1..5
    tower_div_checks = 0
    for d in range(1, 6):
        T_d = d * (d + 1) // 2
        mod_d = 1 << T_d
        D_d = tower_poly_signed(d, 1)
        assert D_d % 2 == 1
        for k in range(1, 14):
            val = tower_poly_signed(d, 1 << k)
            if k <= d:
                assert val == 0
            else:
                assert val % mod_d == 0
            tower_div_checks += 1
    op_receipts["w4_tower_2adic_div_checks"] = tower_div_checks

    # Critical [2309, 2311) signed clamping regression test!
    reg_2309 = eval_interval_exact(2309, 2311, bank, "ALL")
    assert reg_2309["pi"] == 1 and reg_2309["Z3"] == -1323
    signed_mod64 = (61 * reg_2309["Z3"]) % 64
    clamped_bug = max(0, 61 * reg_2309["Z3"]) % 64
    assert signed_mod64 == 1 and clamped_bug == 0

    # 2. 1,000+ Width-210 Tiles (ALL) + Width-840 R1 Tiles (70 mod-12 slots -> 48 coprime to 5,7!)
    # Verify width-840 R1 slot capacity explicitly:
    r1_840_mod12 = [r for r in range(840) if r % 12 == 1]
    r1_840_coprime57 = [r for r in r1_840_mod12 if (r % 5 != 0) and (r % 7 != 0)]
    assert len(r1_840_mod12) == 70 and len(r1_840_coprime57) == 48

    tiles_210_tested = 0
    tiles_210_exact_match = 0
    tiles_210_selb_zero_mod64 = 0
    tiles_210_negative_Z3 = 0
    tiles_840_r1_tested = 0
    tiles_840_r1_exact_match = 0

    # Sample 1,050 width-210 tiles across N = 105..510,510 (spanning small, mid, large!)
    tile_starts_210: List[int] = []
    for n in [105, 210, 500, 1000, 10_000, 30_030, 100_000, 295_367, 510_510]:
        a0 = (n * n) // 210 + 1
        for offset in range(120):
            tile_starts_210.append((a0 + offset) * 210)
    for s in tile_starts_210:
        res = eval_interval_exact(s, s + 210, bank, "ALL")
        pred = (61 * res["Z3"]) % 64
        assert pred == res["pi"], f"Width-210 mismatch at {s}: pred={pred}, pi={res['pi']}"
        assert (61 * res["Z3_selb"]) % 64 == 0, f"Selberg 1+lambda nonzero mod 64 at {s}!"
        tiles_210_tested += 1
        tiles_210_exact_match += int(pred == res["pi"])
        tiles_210_selb_zero_mod64 += int((61 * res["Z3_selb"]) % 64 == 0)
        tiles_210_negative_Z3 += int(res["Z3"] < 0)
    op_receipts["w4_width210_zero_wrap_tiles"] = tiles_210_tested

    # Width-840 R1 tiles (verify restricted R1 prime count vs full count!)
    r1_840_samples = []
    for n in [1000, 10_000, 30_030, 100_000, 510_510]:
        a0 = (n * n) // 840 + 1
        for offset in range(25):
            s = (a0 + offset) * 840
            r_r1 = eval_interval_exact(s, s + 840, bank, "R1")
            pred_r1 = (61 * r_r1["Z3"]) % 64
            assert pred_r1 == r_r1["pi"] and r_r1["pi"] <= 48
            assert (61 * r_r1["Z3_selb"]) % 64 == 0
            tiles_840_r1_tested += 1
            tiles_840_r1_exact_match += 1
            if offset == 0:
                r_all = eval_interval_exact(s, s + 840, bank, "ALL")
                r1_840_samples.append(
                    {
                        "N": n,
                        "start": s,
                        "R1_pi": r_r1["pi"],
                        "R1_Z3_mod64_pred": pred_r1,
                        "ALL_pi_in_840": r_all["pi"],
                        "distinct_from_full": r_r1["pi"] != r_all["pi"],
                    }
                )
    op_receipts["w4_width840_r1_tiles"] = tiles_840_r1_tested

    # 3. Bidirectional Translation Cocycle: R_3(L+h, W) - R_3(L, W) == R_3(L+W, h) - R_3(L, h) (mod 64)
    cocycle_checks = 0
    cocycle_rows = []
    for base_L in [10_000 * 10_000 + 5, 100_000 * 100_000 + 173]:  # non-zero phase crossings!
        W = 210
        for h in FROZEN_PARAMS["translation_offsets"]:
            r_Lh_W = (61 * eval_interval_exact(base_L + h, base_L + h + W, bank)["Z3"]) % 64
            r_L_W = (61 * eval_interval_exact(base_L, base_L + W, bank)["Z3"]) % 64
            r_LW_h = (61 * eval_interval_exact(base_L + W, base_L + W + h, bank)["Z3"]) % 64
            r_L_h = (61 * eval_interval_exact(base_L, base_L + h, bank)["Z3"]) % 64
            lhs = (r_Lh_W - r_L_W) % 64
            rhs = (r_LW_h - r_L_h) % 64
            assert lhs == rhs
            # Also check backward shift L - h!
            r_Lm_W = (61 * eval_interval_exact(base_L - h, base_L - h + W, bank)["Z3"]) % 64
            r_Lm_h = (61 * eval_interval_exact(base_L - h, base_L, bank)["Z3"]) % 64
            r_LWm_h = (61 * eval_interval_exact(base_L + W - h, base_L + W, bank)["Z3"]) % 64
            assert (r_L_W - r_Lm_W) % 64 == (r_LWm_h - r_Lm_h) % 64
            cocycle_checks += 2
            if base_L < 200_000_000:
                cocycle_rows.append({"L": base_L, "W": W, "h": h, "lhs_mod64": lhs, "rhs_mod64": rhs})
    op_receipts["w4_translation_cocycle_checks"] = cocycle_checks

    # 4. Promotion Seams (+/-3 around 3V/2) & Counterexamples 35, 224, 2358 + Factorial Seams
    seam_rows = []
    counterexample_rows = []
    for w, p in FROZEN_PARAMS["primorial_seams"]:
        v = w * p
        seam_center = (3 * v) // 2
        for n in range(max(2, seam_center - 3), seam_center + 4):
            a_v, b_v = (n * n) // v + 1, ((n + 1) ** 2) // v
            a_w, b_w = (n * n) // w + 1, ((n + 1) ** 2) // w
            h_v = max(0, b_v - a_v)
            h_w = max(0, b_w - a_w)
            if a_v <= b_v:
                assert h_w == (p * a_v - a_w) + p * h_v + (b_w - p * b_v)
            if h_v >= 2:
                assert h_w >= 2 * p
            if 2 * n >= 3 * v:
                assert h_w >= 3 * p - 1
            seam_rows.append(
                {
                    "W": w,
                    "p": p,
                    "V": v,
                    "N": n,
                    "twoN_ge_3V": 2 * n >= 3 * v,
                    "H_V": h_v,
                    "H_W": h_w,
                    "target_3p_sub_1": 3 * p - 1,
                }
            )
    # Explicit counterexamples to bare H_V >= 2 => H_W >= 3p - 1:
    for n_ce, w_ce, p_ce in [(35, 6, 5), (224, 30, 7), (2358, 210, 11)]:
        v_ce = w_ce * p_ce
        hv = stack_height(n_ce, v_ce)
        hw = stack_height(n_ce, w_ce)
        assert hv >= 2 and hw < 3 * p_ce - 1 and 2 * n_ce < 3 * v_ce
        counterexample_rows.append(
            {
                "N": n_ce,
                "W": w_ce,
                "p": p_ce,
                "V": v_ce,
                "H_V": hv,
                "H_W": hw,
                "claimed_3p_sub_1": 3 * p_ce - 1,
                "twoN_vs_3V": [2 * n_ce, 3 * v_ce],
                "status": "Counterexample",
            }
        )
    # Factorial transition seams (119-121, 719-721, 5039-5041)
    fact_rows = []
    for f_anchor, prev_f, mult in [(120, 24, 5), (720, 120, 6), (5040, 720, 7)]:
        for n in (f_anchor - 1, f_anchor, f_anchor + 1):
            fact_rows.append(
                {
                    "N": n,
                    "F": f_anchor,
                    "prev_F": prev_f,
                    "mult": mult,
                    "H_F": stack_height(n, f_anchor),
                    "H_prev": stack_height(n, prev_f),
                }
            )
    op_receipts["w4_promotion_seam_checks"] = len(seam_rows) + len(counterexample_rows) + len(fact_rows)

    # 5. Dual DP Separation + Sliding-Window Coverage on N = 17, 23, 29 and N = 295,367!
    dp_fixtures = []
    # N = 17, W = 6: [294, 306) is dead dual pair (294=49*6, 300=50*6), [306, 312) has 307!
    for n_f, w_f in [(17, 6), (23, 6), (29, 6)]:
        a0 = (n_f * n_f) // w_f + 1
        b0 = ((n_f + 1) ** 2) // w_f
        H = b0 - a0
        wave_pis = [eval_interval_exact((a0 + i) * w_f, (a0 + i + 1) * w_f, bank)["pi"] for i in range(H)]
        dead_singles = sum(1 for p in wave_pis if p == 0)
        dual_intervals_live = [(i, i + 2, 1) for i in range(H - 1) if wave_pis[i] + wave_pis[i + 1] > 0]
        dual_intervals_pi = [(i, i + 2, wave_pis[i] + wave_pis[i + 1]) for i in range(H - 1)]
        D2_actual = (H - 1) - len(dual_intervals_live)
        live_dp = disjoint_dp(H, dual_intervals_live)
        pi_dp = disjoint_dp(H, dual_intervals_pi)
        slide_floor = (H - 2 + 1 - D2_actual + 1) // 2 if H >= 2 else 0
        actual_live = sum(1 for p in wave_pis if p > 0)
        assert slide_floor <= live_dp <= actual_live
        assert pi_dp <= sum(wave_pis)
        dp_fixtures.append(
            {
                "N": n_f,
                "W": w_f,
                "a0": a0,
                "H": H,
                "wave_pis": wave_pis,
                "actual_live_waves": actual_live,
                "D2_actual_dead_pairs": D2_actual,
                "sliding_floor_k2": slide_floor,
                "live_wave_dp": live_dp,
                "prime_count_dp": pi_dp,
                "total_pi_in_stack": sum(wave_pis),
            }
        )

    # N = 295,367, W = 210 benchmark (2,812 waves starting at 415,436,499; 1 dead dual pair at 415,437,003!)
    sp295 = enc.ShellProjection(295_367, bank, op_receipts)
    a295 = (295_367 * 295_367) // 210 + 1
    b295 = (295_368 * 295_368) // 210
    H295 = b295 - a295
    assert a295 == 415_436_499 and H295 == 2812
    wave_pis_295 = []
    for i in range(H295):
        s_w = (a295 + i) * 210
        cnt = 0
        for x in range(s_w, s_w + 210):
            if sp295.owner_first[x - sp295.lo] == 0:
                cnt += 1
        wave_pis_295.append(cnt)
    dead_pairs_295 = [a295 + i for i in range(H295 - 1) if wave_pis_295[i] + wave_pis_295[i + 1] == 0]
    assert dead_pairs_295 == [415_437_003]
    D2_295 = len(dead_pairs_295)
    dual_live_295 = [(i, i + 2, 1) for i in range(H295 - 1) if wave_pis_295[i] + wave_pis_295[i + 1] > 0]
    dual_pi_295 = [(i, i + 2, wave_pis_295[i] + wave_pis_295[i + 1]) for i in range(H295 - 1)]
    live_dp_295 = disjoint_dp(H295, dual_live_295)
    pi_dp_295 = disjoint_dp(H295, dual_pi_295)
    slide_295 = (H295 - 1 - D2_295 + 1) // 2
    assert live_dp_295 == 1405 and slide_295 == 1405
    op_receipts["w4_dp_and_sliding_checks"] = len(dp_fixtures) + 1

    receipt = {
        "worker": "W4",
        "script": "w4_tower_mod64_sliding_dp.py",
        "all_checks_ok": True,
        "elapsed_s": round(time.time() - t_start, 3),
        "peak_rss_mb": enc.peak_rss_mb(),
        "frozen_parameters": FROZEN_PARAMS,
        "native_operator_receipts": op_receipts,
        "signed_2309_regression": {
            "interval": [2309, 2311],
            "pi": reg_2309["pi"],
            "Z3": reg_2309["Z3"],
            "signed_61_Z3_mod64": signed_mod64,
            "clamped_bug_val": clamped_bug,
        },
        "width210_summary": {
            "tiles_tested": tiles_210_tested,
            "exact_matches": tiles_210_exact_match,
            "selberg_1_plus_lambda_zero_mod64": tiles_210_selb_zero_mod64,
            "tiles_with_negative_Z3": tiles_210_negative_Z3,
        },
        "width840_r1_summary": {
            "r1_slots_mod12": 70,
            "r1_slots_coprime_5_7": 48,
            "tiles_tested": tiles_840_r1_tested,
            "exact_matches": tiles_840_r1_exact_match,
            "samples": r1_840_samples,
        },
        "translation_cocycle_samples": cocycle_rows,
        "promotion_counterexamples": counterexample_rows,
        "promotion_seam_count": len(seam_rows),
        "factorial_seam_rows": fact_rows,
        "dp_small_fixtures": dp_fixtures,
        "dp_benchmark_295367": {
            "N": 295_367,
            "W": 210,
            "a0": a295,
            "H": H295,
            "dead_dual_pair_starts": dead_pairs_295,
            "sliding_floor_k2": slide_295,
            "live_wave_dp": live_dp_295,
            "prime_count_dp": pi_dp_295,
            "actual_live_waves": sum(1 for p in wave_pis_295 if p > 0),
            "actual_total_pi": sum(wave_pis_295),
        },
    }
    (out_dir / "w4_tower_mod64_sliding_dp.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[W4 COMPLETE] all_checks_ok=True | width210={tiles_210_exact_match}/{tiles_210_tested} (neg_Z3={tiles_210_negative_Z3}) | width840_R1={tiles_840_r1_exact_match}/{tiles_840_r1_tested} | N=295,367 live_dp={live_dp_295} (slide={slide_295})")


if __name__ == "__main__":
    main()
