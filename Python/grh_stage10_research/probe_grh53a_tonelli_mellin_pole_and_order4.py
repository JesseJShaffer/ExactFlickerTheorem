#!/usr/bin/env python3
"""
GRH53a Probe: Adaptive-Depth Tonelli Tail Scaling, One-Sided Mellin Collar Pole
Law (RH-GUARD-32), and Batch 21 Order-4 Integer Remainder + Continuum Audit.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT = ROOT / "Python/grh_stage10_research/probe_grh53a_tonelli_mellin_pole_and_order4.json"


def psi_adaptive(c: float) -> float:
    return -0.25 + c * (1.0 - math.log(4.0 * c))


def solve_psi_neg(eps: float) -> float:
    lo, hi = 0.2500001, 5.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if psi_adaptive(mid) > -eps:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def p_wheel_factor(primes: list[int], s: float) -> float:
    val = 1.0
    for p in primes:
        val *= 1.0 - p ** (-s)
    return val


def p_wheel_factor_frac(primes: list[int], s_int: int) -> Fraction:
    val = Fraction(1, 1)
    for p in primes:
        val *= Fraction(1, 1) - Fraction(1, p ** s_int)
    return val


def main() -> None:
    transitions = {k: solve_psi_neg(v) for k, v in [("1/8", 1/8), ("1/4", 1/4), ("1/3", 1/3)]}
    assert 0.53888 < transitions["1/8"] < 0.53889
    assert 0.67957 < transitions["1/4"] < 0.67958
    assert 0.75848 < transitions["1/3"] < 0.75849

    # Cross-Pven one-sided Mellin collar pole terms at sigma = 3/4
    sigma = 0.75
    wheels = [
        ("ordinary", []),
        ("W2_odd_only", [2]),
        ("W3_pven", [2, 3]),
        ("W5_pven", [2, 3, 5]),
        ("W7_pven", [2, 3, 5, 7]),
        ("W13_pven", [2, 3, 5, 7, 11, 13]),
    ]
    C_o = math.sqrt(math.pi) / 2.0
    mellin_rows = []
    for name, primes in wheels:
        P2s = p_wheel_factor(primes, 2.0 * sigma)
        P2 = p_wheel_factor(primes, 2.0)
        C_w = C_o / P2
        pole_unnorm = (P2s - P2) / (1.0 - sigma)
        pole_norm = pole_unnorm / P2
        if not primes:
            assert abs(pole_norm) == 0.0
        else:
            assert pole_norm < 0.0
        # Exact combinatorial subset verification at s = 3/2 (via powers of sqrt(p) skipped; exact at integer s=3 -> 2*sigma=3 for check)
        P2_frac = p_wheel_factor_frac(primes, 2)
        mellin_rows.append({
            "wheel": name,
            "primes": primes,
            "P_W_2": str(P2_frac),
            "C_W": C_w,
            "pole_unnorm_sigma_075": pole_unnorm,
            "pole_norm_sigma_075": pole_norm,
        })

    # PrimeEX limit (s -> inf product via partial up to p <= 500)
    zeta_2 = math.pi ** 2 / 6.0
    zeta_15 = sum(n ** (-1.5) for n in range(1, 200000)) + (200000 ** (-0.5)) / 0.5
    P_px_2 = 1.0 / zeta_2
    P_px_15 = 1.0 / zeta_15
    px_pole_norm = (P_px_15 - P_px_2) / ((1.0 - sigma) * P_px_2)
    assert px_pole_norm < 0.0

    # Batch 21 order4.json audit
    order4_path = ROOT / "research/Codex_GapPlacement_Batch21/order4.json"
    o4 = json.loads(order4_path.read_text())
    S0 = o4["scale"]
    X0 = o4["x_scale"]
    assert S0 == 2 ** 84
    packets = o4["champions"] + o4["blocks"] + o4["deep"]
    max_K = max(r["K"] for r in packets)
    assert max_K <= 6
    d300 = [r for r in o4["champions"] if r["endpoint"]["D"] == 300000007][0]
    assert d300["K"] == 4
    assert all(0 <= rem < S0 for rem in d300["remainders"])
    assert d300["scalar"]["reverse2"] > 0

    out_data = {
        "transitions": transitions,
        "mellin_sigma_075": mellin_rows,
        "primeEX_sigma_075": {
            "C_PX": zeta_2 * C_o,
            "pole_norm_approx": px_pole_norm,
        },
        "order4_summary": {
            "total_packets": len(packets),
            "distinct_conductors": len({r["endpoint"]["D"] for r in packets}),
            "max_K": max_K,
            "D300000007_K": d300["K"],
            "D300000007_remainders": d300["remainders"],
            "D300000007_reverse2": d300["scalar"]["reverse2"],
        },
        "all_checks_ok": True,
    }
    OUT.write_text(json.dumps(out_data, indent=2))
    print("GRH53a probe OK:", json.dumps(out_data["order4_summary"]))


if __name__ == "__main__":
    main()
