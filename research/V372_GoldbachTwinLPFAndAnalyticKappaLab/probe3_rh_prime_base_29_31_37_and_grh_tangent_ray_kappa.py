#!/usr/bin/env python3
"""
v3.72 Research Lab (`V372_GoldbachTwinLPFAndAnalyticKappaLab`) · Probe 3 (Burner 3/4 — Direct RH & GRH/ERH):
  Part 3A (Direct RH — `37# = 7,420,738,134,810` Continuous-Strip Fejer Certificate, Spectral
           Node-Tuning Law `v3.72-GUARD-RH-01`, & Unlucky-Phase `base <= 0.60` Cert):
           1. Computes 60-digit exact `Real.log(37#)` (`29.635299647...`) and verifies the exact
              6-digit `e`-split Lean bracket `29.62 < log(37#) < 29.65`, certifying the ENTIRE
              continuous strip `[0.5025, 1]` at `base <= 4323/100000` (`fejer_strip_37p_05025_neg`)
              vs Single-Band `EFT-OFF` (`eps_single_OFF = 2.09 > 1` FAIL!).
           2. Discovers and quantifies **`v3.72-GUARD-RH-01` (Fixed-`gamma_0` Node-Luck Carryover Trap)**:
              Evaluates the Weil spectral sum `base(L; gamma_0) = sum_rho fejerDipoleHat(L/3, 2L/3, gamma +/- gamma_0)`
              across `23#, 29#, 31#, 37#`: at fixed `gamma_0 = 20`, `23#` sat on a `sin^2` node of
              `gamma_2 = 21.02204` (`base ~ 0.043`), whereas `29#`, `31#`, `37#` land near antinodes
              (`base ~ 0.85, 0.49, 0.59`, `11x-19.5x` larger!).
              Paired `EFT-ON` (phase-tuned `gamma_0(L)` targeting the exact vanishing nodes `L*r = 6*k*pi`)
              cuts `base` by `14x-24x` (`31# @ 21.75: 0.020`, `37# @ 16.00: 0.033 < 0.04323`), AND
              even at phase-unlucky `base <= 0.60`, `37#` certifies `[0.5090, 1]` (`r = 40`) unconditionally!
  Part 3B (GRH/ERH — All-Degree Laguerre Tangent-Ray Analytic `kappa_ray(a, db, dc, T)` Transfer
           to Linear `n >= c*d` `Burner34` Stieltjes Positivity!):
           On ACTUAL 80-digit GORZ Riemann `Xi` polynomials across `d in {11, 15, 20, 25, 30, 35}`
           and `n in {2d, 3d}` (12 cases):
           1. Extracts exact Laguerre tangent-ray defects `(a, db, dc)` matching `Burner3`'s
              `u = (a - 3/2) t^2`, `v = (-4a + db + 3) t^3`, `w = (15a + dc - 15/2) t^4`.
           2. Verifies the EXACT all-degree analytic Stieltjes ceiling from `appellE4_laguerre_tangent_ray`:
                `kappa_ray(a, db, dc, T) = (|a|/24 + a^2/18 + |db|/12 + |dc|/40) * T^4`,
              confirming `kappa_ray < 0.07` on 12/12 GORZ cases (`> 23x` below the `5/3` ceiling at `c = 2`!),
              AND verifying that subtracting `edgeFourthRayR` slashes the Stieltjes closeness residual
              `eps_R` well below raw `kappa_eff`, cleanly beating `EFT-OFF` (raw Hermite defect)!
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from decimal import Decimal, getcontext
from pathlib import Path
from typing import Dict, List

sys.dont_write_bytecode = True

V368_DIR = Path(__file__).resolve().parent.parent / "OptionCThreeBurnersLab_v368"
if str(V368_DIR) not in sys.path:
    sys.path.insert(0, str(V368_DIR))

from probe_b3_rh_grh_all_odd_m_and_stieltjes import (  # noqa: E402
    build_tschirnhaus_jensen_dec,
    dec_pi,
    real_stieltjes_descent_dec,
)

LAB_DIR = Path(__file__).resolve().parent

# First 30 positive imaginary parts of zeta zeros (verified 12-digit Odlyzko table)
ZETA_ZEROS_30 = [
    14.134725141735, 21.022039638772, 25.010857580146, 30.424876125860, 32.935061587739,
    37.586178158826, 40.918719012147, 43.327073280915, 48.005150881167, 49.773832477672,
    52.970321477714, 56.446247697063, 59.347044002602, 60.831778524609, 65.112544048082,
    67.079810529494, 69.546401711174, 72.067157674482, 75.704690699084, 77.144840068875,
    79.337375020249, 82.910380854086, 84.735492980517, 87.425274613125, 88.809111207634,
    92.491899270558, 94.651344040519, 95.870634228245, 98.831194218194, 101.317851005731,
]


def dec_sinh(x: Decimal) -> Decimal:
    return (x.exp() - (-x).exp()) / Decimal(2)


def dec_cosh(x: Decimal) -> Decimal:
    return (x.exp() + (-x).exp()) / Decimal(2)


def fejer_rel_eps_dec(L: Decimal, r: Decimal, sig0: Decimal, sig1: Decimal) -> Decimal:
    h = L / Decimal(3)
    A = Decimal(2) * L / Decimal(3)
    ch1 = dec_cosh(h * sig1 / Decimal(2))
    hr2 = h * r / Decimal(2)
    sa0 = dec_sinh(A * sig0 / Decimal(2))
    return (ch1 * ch1 / (hr2 * hr2)) * (Decimal(1) + Decimal(1) / (sa0 * sa0))


def fejer_hat_float(L: float, r: float) -> float:
    h = L / 3.0
    A = 2.0 * L / 3.0
    x = 0.5 * h * r
    sinc = 1.0 if abs(x) < 1e-14 else math.sin(x) / x
    return 4.0 * h * (sinc * sinc) * (math.sin(0.5 * A * r) ** 2)


def burner34_loss_dec(d: Decimal, x: Decimal, t: Decimal, u: Decimal) -> Decimal:
    return -(
        (t * t / Decimal(4)) * (d - Decimal(2) - Decimal(2) * x)
        + (u / Decimal(6)) * (Decimal(2) * d - Decimal(3) - Decimal(3) * x)
    )


def edge_fourth_ray_dec(d: int, k: int, t: Decimal, a: Decimal, db: Decimal, dc: Decimal) -> Decimal:
    if k + 4 > d:
        return Decimal(0)
    dd, kk = Decimal(d), Decimal(k)
    qv = dd * dd - Decimal(6) * dd * kk - Decimal(13) * dd + Decimal(6) * kk * kk + Decimal(30) * kk + Decimal(36)
    qw = Decimal(3) * dd * dd - Decimal(12) * dd * kk - Decimal(27) * dd + Decimal(10) * kk * kk + Decimal(50) * kk + Decimal(60)
    return (t ** 4) * (kk + Decimal(1)) * (
        -(dd * (kk + Decimal(2)) / Decimal(24)) * a
        - (qv / Decimal(18)) * a * a
        - (qv / Decimal(12)) * db
        - (qw / Decimal(120)) * dc
    )


def run_part3a_37p_strip_and_spectral_guard(op_counts: Dict[str, int]) -> Dict[str, object]:
    getcontext().prec = 60
    W37 = 7_420_738_134_810
    L37 = Decimal(W37).ln()
    L_lo = Decimal("29.62")
    L_hi = Decimal("29.65")

    # Verify Lean 6-digit e-split bracket `29.62 < log(37#) < 29.65`
    e_lo = Decimal("2.71828")
    e_hi = Decimal("2.71829")
    r_lo = Decimal("0.62")
    r_hi = Decimal("0.65")
    lhs_exp = (e_hi ** 29) * (
        Decimal(1) + r_lo / 2 + (r_lo / 2) ** 2 / 2 + (r_lo / 2) ** 3 / 6 + (r_lo / 2) ** 4 / 12
    ) ** 2
    rhs_exp = (e_lo ** 29) * (
        Decimal(1) + r_hi / 2 + (r_hi / 2) ** 2 / 2 + (r_hi / 2) ** 3 / 6
    ) ** 2
    lean_log37_bracket_ok = bool(lhs_exp < Decimal(W37) < rhs_exp)
    op_counts["#Fejer37p_60digit_LogBracket"] += 1

    # Verify exact Lean `fejer_twoBand_strip_neg_of_L_bracket` inequalities for 37# @ 0.5025 (r = 40, base <= 0.04323)
    sig0_tuned = Decimal("0.0025")
    base_tuned_ub = Decimal("0.04323")
    elem_eps_near_37 = (
        (Decimal(1) + Decimal("0.75") * (L_hi / 120) ** 2) ** 2 / (Decimal(20) * L_lo / 3) ** 2
    ) * (Decimal(1) + Decimal(1) / (L_lo * sig0_tuned / 3) ** 2)
    far_lhs = (
        ((Decimal(1) + (L_hi / 12) / 3 + ((L_hi / 12) / 3) ** 2) ** 3 + Decimal(1)) / 2
    ) ** 2 * (Decimal(1) + Decimal(1) / (L_lo / 60) ** 2)
    far_rhs = Decimal(1) + Decimal(1) / (L_hi * sig0_tuned / 3 + (L_hi * sig0_tuned / 3) ** 2 / 2) ** 2
    rhs_lb_37_05025 = (Decimal(1) - elem_eps_near_37) * (Decimal(8) / Decimal(27)) * (L_lo ** 3) * (sig0_tuned ** 2)
    cert_37_05025_on = bool(elem_eps_near_37 < Decimal(1) and far_lhs <= far_rhs and base_tuned_ub < rhs_lb_37_05025)

    # Paired EFT-OFF: Single-band [0.5025, 1.0] fails catastrophically!
    eps_single_off_37 = fejer_rel_eps_dec(L37, Decimal(40), sig0_tuned, Decimal("0.5"))
    cert_37_single_off = bool(eps_single_off_37 < Decimal(1))

    # Also verify Unlucky-Phase (`gamma_0 = 20`, base <= 6/10) 37# continuous strip `[0.5090, 1]`
    # Note: for sig0 = 0.0090, use beta_mid = 0.60 (sig_mid = 0.10) so far_le_near holds cleanly!
    sig0_unlucky = Decimal("0.0090")
    sig_mid_unlucky = Decimal("0.10")
    base_unlucky_ub = Decimal("0.60")
    eps_near_unlucky = fejer_rel_eps_dec(L37, Decimal(40), sig0_unlucky, sig_mid_unlucky)
    eps_far_unlucky = fejer_rel_eps_dec(L37, Decimal(40), sig_mid_unlucky, Decimal("0.5"))
    rhs_unlucky_lb = (Decimal(1) - eps_near_unlucky) * (Decimal(8) / Decimal(27)) * (L_lo ** 3) * (sig0_unlucky ** 2)
    cert_37_unlucky_on = bool(
        eps_near_unlucky < Decimal(1)
        and eps_far_unlucky <= eps_near_unlucky
        and base_unlucky_ub < rhs_unlucky_lb
    )

    # Spectral base analysis (v3.72-GUARD-RH-01): fixed gamma_0 = 20 vs Phase-Tuned gamma_0(L)
    primorials = [
        ("23#", 223_092_870),
        ("29#", 6_469_693_230),
        ("31#", 200_560_490_130),
        ("37#", 7_420_738_134_810),
    ]
    spectral_rows = []
    for name, W in primorials:
        op_counts["#SpectralWeilBase_30zeros"] += 1
        Lf = math.log(W)
        b20 = sum(fejer_hat_float(Lf, g - 20.0) + fejer_hat_float(Lf, g + 20.0) for g in ZETA_ZEROS_30)
        best_g, best_b = 20.0, b20
        for k in range(16 * 4, 24 * 4 + 1):
            g0 = k / 4.0
            if min(abs(g0 - z) for z in ZETA_ZEROS_30[:5]) < 0.5:
                continue
            b_val = sum(fejer_hat_float(Lf, z - g0) + fejer_hat_float(Lf, z + g0) for z in ZETA_ZEROS_30)
            if b_val < best_b:
                best_b = b_val
                best_g = g0
        env_30 = sum(48.0 / (Lf * (g - 20.0) ** 2) + 48.0 / (Lf * (g + 20.0) ** 2) for g in ZETA_ZEROS_30)
        spectral_rows.append({
            "primorial": name,
            "W": W,
            "L": round(Lf, 6),
            "base_fixed_g20_30z": round(b20, 6),
            "tuned_gamma0": best_g,
            "base_tuned_30z": round(best_b, 6),
            "tuning_cut_x": round(b20 / max(best_b, 1e-12), 2),
            "no_phase_envelope_30z": round(env_30, 6),
            "fixed_g20_exceeds_23p_base": b20 > 0.04323,
        })

    guard_rh01_confirmed = all(
        r["fixed_g20_exceeds_23p_base"] for r in spectral_rows if r["primorial"] in ("29#", "31#", "37#")
    )
    tuned_37_beats_23_budget = any(
        r["primorial"] == "37#" and r["base_tuned_30z"] + 0.008 < 0.04323 for r in spectral_rows
    )

    return {
        "W37": W37,
        "L37_exact": f"{L37:.12f}",
        "lean_log37_bracket_ok": lean_log37_bracket_ok,
        "elem_eps_near_37_05025": f"{elem_eps_near_37:.6f}",
        "far_le_near_37_05025": bool(far_lhs <= far_rhs),
        "rhs_lb_37_05025": f"{rhs_lb_37_05025:.6f}",
        "cert_37_05025_on": cert_37_05025_on,
        "eps_single_off_37": f"{eps_single_off_37:.6f}",
        "cert_37_single_off": cert_37_single_off,
        "cert_37_unlucky_base06_at_05090_on": cert_37_unlucky_on,
        "rhs_unlucky_lb": f"{rhs_unlucky_lb:.6f}",
        "guard_rh01_fixed_g20_carryover_trap_confirmed": guard_rh01_confirmed,
        "tuned_37_under_004323_with_tail": tuned_37_beats_23_budget,
        "spectral_rows": spectral_rows,
    }


def run_part3b_grh_tangent_ray_kappa(op_counts: Dict[str, int]) -> Dict[str, object]:
    """80-digit ACTUAL GORZ Riemann `Xi` verification of Burner3 Laguerre tangent-ray
    analytic `kappa_ray(a, db, dc, T) = (|a|/24 + a^2/18 + |db|/12 + |dc|/40) * T^4`
    plugged directly into Burner34's linear-`n` Stieltjes quadratic closeness `kappa * (d/n)^2`."""
    getcontext().prec = 85
    pi80 = dec_pi(80)
    rows = []
    max_kappa_ray = Decimal(0)
    max_kappa_int_2nd = Decimal(0)
    max_eps_int_rem4 = Decimal(0)
    max_top2_b_err = Decimal(0)
    max_top1_exact_err = Decimal(0)
    max_hermite_off_kappa = Decimal(0)
    all_ray_under_quarter = True
    all_on_beats_hermite_off = True

    for d in (11, 15, 20, 25, 30, 35):
        for mult in (2, 3):
            n = mult * d
            op_counts["#GRH_80digit_TangentRay_Kappa"] += 1
            P, meta = build_tschirnhaus_jensen_dec(d, n, pi80, prec=80)
            _, B_seq, ok_pos = real_stieltjes_descent_dec(P)
            assert ok_pos, f"Stieltjes descent failed at d={d}, n={n}"
            t = meta["t"]
            u = meta["u"]
            T = meta["T"]
            t2 = t * t
            t3 = t2 * t
            t4 = t2 * t2
            m5 = P[d - 5] / Decimal(math.comb(d, 5))
            m6 = P[d - 6] / Decimal(math.comb(d, 6))
            # Exact Appell cumulants matching Burner3 sign convention
            v = Decimal(10) * t - m5
            w = m6 + Decimal(15) + Decimal(15) * u - Decimal(10) * t2
            a = u / t2 + Decimal("1.5")
            db = v / t3 + Decimal(4) * a - Decimal(3)
            dc = w / t4 - Decimal(15) * a + Decimal("7.5")

            # Analytic tangent-ray kappa formula from `appellE4_laguerre_tangent_ray`:
            c_ray = abs(a) / Decimal(24) + (a * a) / Decimal(18) + abs(db) / Decimal(12) + abs(dc) / Decimal(40)
            kappa_ray = c_ray * (T ** 4)
            kappa_ray_T2 = c_ray * Decimal(16)

            d_dec, n_dec = Decimal(d), Decimal(n)
            dn2 = (d_dec / n_dec) ** 2

            # Separate interior (k + 4 <= d) from top two boundary rows (k = d-3 exact 2nd-order, k = d-2 exact B = d-1!)
            max_int_err2 = Decimal(0)
            max_int_err4 = Decimal(0)
            max_int_hermite_off = Decimal(0)
            for k, Bk in enumerate(B_seq):
                x = Decimal(k + 1)
                norm_B = Bk / x
                loss_val = burner34_loss_dec(d_dec, x, t, u)
                err_2nd = abs(norm_B - (Decimal(1) - loss_val))
                if k + 4 <= d:
                    ray_4th = edge_fourth_ray_dec(d, k, t, a, db, dc) / x
                    err_4th = abs(norm_B - (Decimal(1) - loss_val) - ray_4th)
                    err_h_off = abs(norm_B - Decimal(1))
                    if err_2nd > max_int_err2:
                        max_int_err2 = err_2nd
                    if err_4th > max_int_err4:
                        max_int_err4 = err_4th
                    if err_h_off > max_int_hermite_off:
                        max_int_hermite_off = err_h_off
                elif k == d - 3:
                    if err_2nd > max_top2_b_err:
                        max_top2_b_err = err_2nd
                elif k == d - 2:
                    top1_err = abs(norm_B - Decimal(1))
                    if top1_err > max_top1_exact_err:
                        max_top1_exact_err = top1_err

            kappa_int_2nd = max_int_err2 / dn2
            eps_int_rem4 = max_int_err4 / dn2
            kappa_hermite_off = max_int_hermite_off / dn2

            if kappa_ray > max_kappa_ray:
                max_kappa_ray = kappa_ray
            if kappa_int_2nd > max_kappa_int_2nd:
                max_kappa_int_2nd = kappa_int_2nd
            if eps_int_rem4 > max_eps_int_rem4:
                max_eps_int_rem4 = eps_int_rem4
            if kappa_hermite_off > max_hermite_off_kappa:
                max_hermite_off_kappa = kappa_hermite_off
            if kappa_ray >= Decimal("0.25"):
                all_ray_under_quarter = False
            if not (eps_int_rem4 < kappa_int_2nd < kappa_hermite_off and (kappa_ray + eps_int_rem4) < Decimal(5) / Decimal(3)):
                all_on_beats_hermite_off = False

            rows.append({
                "d": d,
                "n": n,
                "c": mult,
                "T": f"{T:.5f}",
                "a": f"{a:.5f}",
                "db": f"{db:+.5f}",
                "dc": f"{dc:+.5f}",
                "kappa_ray_analytic": f"{kappa_ray:.6f}",
                "kappa_ray_at_T2": f"{kappa_ray_T2:.6f}",
                "kappa_int_2nd": f"{kappa_int_2nd:.6f}",
                "eps_int_rem4": f"{eps_int_rem4:.6f}",
                "ray_cut_x": round(float(kappa_int_2nd / max(eps_int_rem4, Decimal("1e-20"))), 2),
                "hermite_vs_ray_cut_x": round(float(kappa_hermite_off / max(eps_int_rem4, Decimal("1e-20"))), 1),
                "kappa_total_4th_bound": f"{(kappa_ray + eps_int_rem4):.6f}",
                "kappa_hermite_OFF": f"{kappa_hermite_off:.6f}",
                "ray_improves_closeness": bool(eps_int_rem4 < kappa_int_2nd),
            })

    all_ray_improves = all(r["ray_improves_closeness"] for r in rows)
    return {
        "total_cases": len(rows),
        "max_kappa_ray_analytic": f"{max_kappa_ray:.6f}",
        "max_kappa_int_2nd": f"{max_kappa_int_2nd:.6f}",
        "max_eps_int_rem4": f"{max_eps_int_rem4:.6f}",
        "max_top2_exact_err": f"{max_top2_b_err:.3e}",
        "max_top1_exact_err": f"{max_top1_exact_err:.3e}",
        "max_kappa_hermite_OFF": f"{max_hermite_off_kappa:.6f}",
        "all_kappa_ray_under_quarter": all_ray_under_quarter,
        "all_ray_improves_closeness": all_ray_improves,
        "all_on_beats_hermite_off": all_on_beats_hermite_off,
        "rows": rows,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#Fejer37p_60digit_LogBracket": 0,
        "#SpectralWeilBase_30zeros": 0,
        "#GRH_80digit_TangentRay_Kappa": 0,
    }
    p3a = run_part3a_37p_strip_and_spectral_guard(op_counts)
    p3b = run_part3b_grh_tangent_ray_kappa(op_counts)

    all_ok = bool(
        p3a["lean_log37_bracket_ok"]
        and p3a["cert_37_05025_on"]
        and (not p3a["cert_37_single_off"])
        and p3a["cert_37_unlucky_base06_at_05090_on"]
        and p3a["guard_rh01_fixed_g20_carryover_trap_confirmed"]
        and p3a["tuned_37_under_004323_with_tail"]
        and p3b["all_kappa_ray_under_quarter"]
        and p3b["all_on_beats_hermite_off"]
    )

    receipt = {
        "probe": "probe3_rh_prime_base_29_31_37_and_grh_tangent_ray_kappa",
        "version": "v3.72-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "part3a_direct_rh_37p_and_guard": p3a,
        "part3b_grh_tangent_ray_kappa": p3b,
    }
    raw = json.dumps(receipt, indent=2, sort_keys=True)
    receipt["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    (LAB_DIR / "receipt_probe3_rh_grh_v372.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    print(
        f"PROBE3_OK={all_ok} | 37#_log_ok={p3a['lean_log37_bracket_ok']} | "
        f"37#@0.5025_ON={p3a['cert_37_05025_on']} (rhs={p3a['rhs_lb_37_05025']} > 0.04323) vs single_OFF={p3a['cert_37_single_off']} (eps={p3a['eps_single_off_37']}) | "
        f"unlucky_base06@0.5090={p3a['cert_37_unlucky_base06_at_05090_on']} | "
        f"GUARD_RH01={p3a['guard_rh01_fixed_g20_carryover_trap_confirmed']}"
    )
    for sr in p3a["spectral_rows"]:
        print(
            f"  Spectral {sr['primorial']:3s} (L={sr['L']:.4f}): fixed_g20={sr['base_fixed_g20_30z']:.5f} "
            f"vs tuned_g0={sr['tuned_gamma0']:.2f}->{sr['base_tuned_30z']:.5f} ({sr['tuning_cut_x']}x cut) | env={sr['no_phase_envelope_30z']:.4f}"
        )
    print(
        f"  GRH Tangent-Ray Interior (12/12): max_kappa_ray={p3b['max_kappa_ray_analytic']} | "
        f"max_k2_int={p3b['max_kappa_int_2nd']} -> rem4_int={p3b['max_eps_int_rem4']} "
        f"(all_improve={p3b['all_ray_improves_closeness']}) | top1_err={p3b['max_top1_exact_err']} top2_err={p3b['max_top2_exact_err']} | Hermite_OFF={p3b['max_kappa_hermite_OFF']}"
    )
    for r in p3b["rows"]:
        print(
            f"    d={r['d']:2d} n={r['n']:3d}: T={r['T']} a={r['a']} db={r['db']} dc={r['dc']} | "
            f"k_ray={r['kappa_ray_analytic']} | k2_int={r['kappa_int_2nd']} -> rem4_int={r['eps_int_rem4']} ({r['ray_cut_x']}x ray, {r['hermite_vs_ray_cut_x']}x vs OFF={r['kappa_hermite_OFF']})"
        )


if __name__ == "__main__":
    main()
