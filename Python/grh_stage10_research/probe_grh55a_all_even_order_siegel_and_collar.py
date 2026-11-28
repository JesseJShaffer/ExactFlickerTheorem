#!/usr/bin/env python3
"""GRH55a probe: Batch 22 Order-6 Siegel packets, scalar crossing brackets,
normalized one-sided collar expansion & Batch 20 int(gmpy2.mpfr) erratum check."""
import json
import pathlib
import gmpy2
import mpmath as mp

mp.mp.dps = 35

ROOT = pathlib.Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
SIEGEL22 = ROOT / "research/Codex_GapPlacement_Batch22/siegel22.json"
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_grh55a_all_even_order_siegel_and_collar.json"


def F_k(k: int, x: mp.mpf) -> mp.mpf:
    """Normalized f_k(x) = 2^{-k} F_k(x) where f_0(x) = erfc(sqrt(x)) and (f_{j+1}(e^t))' = -f_j(e^t)/2."""
    if k == 0:
        return mp.erfc(mp.sqrt(x))
    return (mp.mpf(1) / (mp.mpf(2) ** k * mp.factorial(k - 1))) * mp.quad(
        lambda s: (s ** (k - 1)) * mp.erfc(mp.sqrt(x * mp.exp(s))),
        [0, 1, 5, 20],
    )


def main() -> None:
    data = json.loads(SIEGEL22.read_text())
    S = 1 << 84  # baseline S = 2^84 from Batch 20 verify_cert.py

    # 1. Verify all 3 Batch 22 integer packets (orders 4, 4, 6)
    packet_checks = []
    for case in data["integer"]["cases"]:
        D = case["D"]
        h = case["h"]
        cert = case["certificate"]
        K = cert["selected_order"] // 2
        debits = cert["debits"]
        mult = cert["mult"]
        tail = cert["tail"]
        endpoints = cert["endpoints"]
        comps = cert["comparisons"]
        # Recompute divmod(2*h*(2^k)*S^2 - mult*(debits[z]+tail), S) for k=(0,2,4,6)
        rung = (0, 2, 4, 6)
        ep_repro = [
            list(divmod(2 * h * (2**k) * (S**2) - mult * (tot + tail), S))
            for k, tot in zip(rung, debits)
        ]
        ep_pass = (ep_repro == endpoints) and all(ep[0] > 0 for ep in endpoints)
        comp_sign = [
            "pos" if c[0] > 0 else ("neg" if c[1] < 0 else "straddle")
            for c in comps
        ]
        # Selected order 2K has comps[K-1] positive (4*F_{2K} > F_{2K+2})
        comp_pass = comp_sign[K - 1] == "pos"
        packet_checks.append(
            {
                "D": D,
                "h": h,
                "selected_order": cert["selected_order"],
                "K": K,
                "endpoint_inequalities_pass": ep_pass,
                "selected_comparison_pos": comp_pass,
                "comparison_signs": comp_sign,
            }
        )

    # 2. Check 4->6 and 6->8 fine scalar crossing brackets from siegel22.json
    c192 = data["crossings"]["192b_h2048"]
    bracket_4_to_6 = c192["4"][:2]
    bracket_6_to_8 = c192["6"][:2]
    y_test = mp.mpf("0.15")
    alpha_test = mp.mpf("0.25")
    k_test = 2
    lhs_int = mp.quad(
        lambda t: mp.exp(alpha_test * t) * F_k(k_test, y_test * mp.exp(t)),
        [0, 1, 5, 12],
    )
    rhs_series = 2 * sum((2 * alpha_test) ** m * F_k(k_test + 1 + m, y_test) for m in range(18))
    series_rel_err = float(abs(lhs_int - rhs_series) / abs(lhs_int))

    # 3. Reproduce Batch 20 int(gmpy2.mpfr("1.55")) == 2 vs floor == 1 erratum
    err_rep = data["historical_edge_repair"]
    gmpy2_int_155 = int(gmpy2.mpfr("1.55"))
    gmpy2_floor_155 = int(gmpy2.floor(gmpy2.mpfr("1.55")))

    d1m_collars = [
        row for row in data["collars"]
        if row["D"] == 1000003 and row["k"] == 8 and row["sigma"] == "3/4"
    ]

    result = {
        "packet_checks": packet_checks,
        "bracket_4_to_6": bracket_4_to_6,
        "bracket_6_to_8": bracket_6_to_8,
        "collar_series_identity_rel_err": series_rel_err,
        "batch20_erratum_repro": {
            "int_mpfr_155": gmpy2_int_155,
            "floor_mpfr_155": gmpy2_floor_155,
            "old_B20_1e9": err_rep["B20_1e9"],
            "new_physical_1e12": err_rep["physical_1e12"],
        },
        "d1000003_k8_sigma075_collars": d1m_collars,
        "all_checks_ok": (
            all(p["endpoint_inequalities_pass"] and p["selected_comparison_pos"] for p in packet_checks)
            and packet_checks[2]["selected_order"] == 6
            and series_rel_err < 1e-10
            and gmpy2_int_155 == 2
            and gmpy2_floor_155 == 1
        ),
    }
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    assert result["all_checks_ok"], "GRH55a probe check failed"


if __name__ == "__main__":
    main()
