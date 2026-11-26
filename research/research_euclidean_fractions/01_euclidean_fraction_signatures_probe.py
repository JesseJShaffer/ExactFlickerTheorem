#!/usr/bin/env python3
"""
01_euclidean_fraction_signatures_probe.py

Pure-discrete (zero-float) verification probe for a unified
Euclidean (Q, r) + Generalized Mixed-Radix Lighthouse fraction system
extending ExactFlickerTheorem's Topologies.ModularSignatures and
Topologies.SignedModularSignatures under LAW-2, LAW-4, and LAW-5.

Usage:
    python3 01_euclidean_fraction_signatures_probe.py --v-max 36 --u-range 40
"""

from __future__ import annotations

import argparse
import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# 1. Core Exact Euclidean (Q, r) Primitive (mirrors Lean Int.ediv / Int.emod)
# ---------------------------------------------------------------------------

def qr_sig(u: int, v: int) -> Tuple[int, int]:
    """
    Exact Euclidean (Q, r) signature for v > 0:
        u = q * v + r,   0 <= r < v.
    In Python, divmod(u, v) for v > 0 satisfies exact Euclidean division
    for both positive and negative u (matching Lean Int.ediv / Int.emod).
    """
    if v <= 0:
        raise ValueError(f"Denominator/modulus v must be > 0, got {v}")
    q, r = divmod(u, v)
    assert u == q * v + r, f"LAW-2 division identity failed: {u} != {q}*{v} + {r}"
    assert 0 <= r < v, f"Remainder out of bounds: 0 <= {r} < {v}"
    return q, r


# ---------------------------------------------------------------------------
# 2. Iterated Euclidean (Q, r) Chain & Unimodular Convergents
# ---------------------------------------------------------------------------

def euclidean_qr_chain(u: int, v: int) -> Dict[str, Any]:
    """
    Iterated Euclidean (Q, r) chain retaining full unreduced scale g = gcd(|u|, v).
    Computes exact 2x2 unimodular convergent matrices:
        M_k = [[p_k, p_{k-1}], [s_k, s_{k-1}]],  det(M_k) = (-1)^(k+1).
    """
    if v <= 0:
        raise ValueError(f"v must be > 0, got {v}")

    steps: List[Tuple[int, int]] = []
    a, b = u, v
    while True:
        q, r = qr_sig(a, b)
        steps.append((q, r))
        if r == 0:
            g = b
            break
        a, b = b, r

    p_prev2, p_prev1 = 0, 1
    s_prev2, s_prev1 = 1, 0
    convergents: List[Tuple[int, int, int]] = []
    for k, (q, _r) in enumerate(steps):
        p_k = q * p_prev1 + p_prev2
        s_k = q * s_prev1 + s_prev2
        det = p_k * s_prev1 - p_prev1 * s_k
        expected_det = -1 if (k % 2 == 0) else 1  # (-1)^(k+1)
        assert det == expected_det, f"Unimodular det failed at k={k}: {det} != {expected_det}"
        convergents.append((p_k, s_k, det))
        p_prev2, p_prev1 = p_prev1, p_k
        s_prev2, s_prev1 = s_prev1, s_k

    # Verify terminal scale preservation
    p_last, s_last, _ = convergents[-1]
    assert g == math.gcd(abs(u), v)
    assert g * p_last == u and g * s_last == v

    return {
        "u": u,
        "v": v,
        "gcd": g,
        "steps": steps,
        "convergents": convergents,
    }


def reconstruct_from_euclidean_chain(steps: List[Tuple[int, int]], g: int) -> Tuple[int, int]:
    """Lossless backward reconstruction of unreduced (u, v) from (Q, r) chain + g."""
    if not steps or g <= 0:
        raise ValueError("Non-empty steps and positive g required")
    q_last, r_last = steps[-1]
    assert r_last == 0, "Terminal remainder must be 0"

    u_k = q_last * g
    v_k = g
    for q, r in reversed(steps[:-1]):
        assert v_k == r, f"Remainder continuity broken: {v_k} != {r}"
        u_prev = q * u_k + v_k
        v_prev = u_k
        u_k, v_k = u_prev, v_prev
    return u_k, v_k


# ---------------------------------------------------------------------------
# 3. Generalized Mixed-Radix Lighthouse Fraction Carrier (FD-1..FD-3)
# ---------------------------------------------------------------------------

def first_n_primes(count: int) -> List[int]:
    primes: List[int] = []
    n = 2
    while len(primes) < count:
        is_p = True
        for p in primes:
            if p * p > n:
                break
            if n % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(n)
        n += 1
    return primes


def mixed_radix_signature(
    u: int,
    v: int,
    anchor_factors: List[int],
    stop_on_zero: bool = True,
) -> Dict[str, Any]:
    """
    Generalized mixed-radix fraction signature for u/v along anchor sequence F_1, F_2, ...
    Sets P_0 = 1, P_m = P_{m-1} * F_m.
    Verifies exact integer invariants at every step m:
      FD-1: r_m == (P_m * u) % v
      FD-2: P_m * u == N_m * v + r_m
      FD-3: (N_m, r_m) == qr_sig(P_m * u, v)
    """
    q0, r0 = qr_sig(u, v)
    P_m = 1
    N_m = q0
    r_prev = r0

    digits: List[int] = []
    remainders: List[int] = [r0]
    partial_nums: List[int] = [N_m]
    products: List[int] = [P_m]
    terminated_at: Optional[int] = 0 if r0 == 0 else None

    for m, F_m in enumerate(anchor_factors, start=1):
        if stop_on_zero and r_prev == 0:
            break
        if F_m < 1:
            raise ValueError(f"Anchor factor F_{m} must be >= 1, got {F_m}")

        d_m, r_m = qr_sig(F_m * r_prev, v)
        assert 0 <= d_m < F_m, f"Digit bound failed at m={m}: {d_m} not in [0, {F_m})"

        P_m *= F_m
        N_m = F_m * N_m + d_m

        # Unconditional FD-1, FD-2, FD-3 checks
        q_direct, r_direct = qr_sig(P_m * u, v)
        assert r_m == r_direct, f"FD-1 failed at m={m}"
        assert P_m * u == N_m * v + r_m, f"FD-2 failed at m={m}"
        assert (N_m, r_m) == (q_direct, r_direct), f"FD-3 failed at m={m}"

        digits.append(d_m)
        remainders.append(r_m)
        partial_nums.append(N_m)
        products.append(P_m)
        r_prev = r_m

        if r_m == 0 and terminated_at is None:
            terminated_at = m
            if stop_on_zero:
                break

    return {
        "u": u,
        "v": v,
        "q0": q0,
        "r0": r0,
        "digits": digits,
        "remainders": remainders,
        "partial_nums": partial_nums,
        "products": products,
        "terminated_at": terminated_at,
    }


def kempner_factorial_depth(v_red: int) -> int:
    """Least m >= 0 such that v_red | m! (0 if v_red == 1)."""
    if v_red == 1:
        return 0
    m = 1
    fact = 1
    while fact % v_red != 0:
        m += 1
        fact *= m
    return m


def max_prime_exponent(n: int) -> int:
    if n <= 1:
        return 0
    mx = 0
    d = 2
    tmp = n
    while d * d <= tmp:
        e = 0
        while tmp % d == 0:
            tmp //= d
            e += 1
        if e > mx:
            mx = e
        d += 1
    if tmp > 1:
        mx = max(mx, 1)
    return mx


# ---------------------------------------------------------------------------
# 4. Discrete-to-Continuous Exact Rational Pincers (Zero Float)
# ---------------------------------------------------------------------------

def run_discrete_continuous_pincers(depth: int = 8) -> Dict[str, List[Dict[str, Any]]]:
    """
    Demonstrates exact rational bracketing of irrational/transcendental targets
    purely via integer recurrences and integer residuals.
    """
    results: Dict[str, List[Dict[str, Any]]] = {"phi": [], "sqrt2": [], "e_factorial": []}

    # Golden ratio phi: [1; 1, 1, ...], exact residual (p^2 - p*s - s^2) / s^2
    p0, p1, s0, s1 = 0, 1, 1, 0
    for k in range(1, depth + 1):
        pk, sk = p1 + p0, s1 + s0
        p0, p1, s0, s1 = p1, pk, s1, sk
        res_num = pk * pk - pk * sk - sk * sk
        assert res_num == (-1 if k % 2 == 1 else 1)
        results["phi"].append({
            "k": k,
            "convergent": f"{pk}/{sk}",
            "side": "BELOW" if res_num < 0 else "ABOVE",
            "exact_quadratic_residual": f"{res_num}/{sk * sk}",
        })

    # sqrt(2): [1; 2, 2, ...], exact Pell residual (p^2 - 2*s^2) / s^2
    p0, p1, s0, s1 = 0, 1, 1, 0
    for k, q in enumerate([1] + [2] * (depth - 1)):
        pk, sk = q * p1 + p0, q * s1 + s0
        p0, p1, s0, s1 = p1, pk, s1, sk
        res_num = pk * pk - 2 * sk * sk
        assert res_num == (-1 if k % 2 == 0 else 1)
        results["sqrt2"].append({
            "k": k,
            "convergent": f"{pk}/{sk}",
            "side": "BELOW" if res_num < 0 else "ABOVE",
            "exact_pell_residual": f"{res_num}/{sk * sk}",
        })

    # Euler's e via Factorial Lighthouse: q0 = 2, d_1 = 0, d_m = 1 (m >= 2)
    # Exact tail bound: 0 < e - N_m/m! < 1/(m * m!)
    N_m, P_m = 2, 1
    for m in range(1, depth + 1):
        d_m = 0 if m == 1 else 1
        P_m *= m
        N_m = m * N_m + d_m
        lo = Fraction(N_m, P_m)
        hi = Fraction(m * N_m + 1, m * P_m)
        width = hi - lo
        assert width == Fraction(1, m * P_m)
        results["e_factorial"].append({
            "m": m,
            "digit": d_m,
            "lower": f"{lo.numerator}/{lo.denominator}",
            "upper": f"{hi.numerator}/{hi.denominator}",
            "exact_width": f"{width.numerator}/{width.denominator}",
        })

    return results


# ---------------------------------------------------------------------------
# 5. Main Exhaustive Audit Runner & Substantive Logger
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Euclidean & Mixed-Radix Fraction Signatures Probe")
    parser.add_argument("--v-max", type=int, default=36, help="Max denominator v (default: 36)")
    parser.add_argument("--u-range", type=int, default=40, help="Signed numerator range [-U, U] (default: 40)")
    parser.add_argument("--recip-max", type=int, default=20, help="Max a,b for reciprocal pairs (default: 20)")
    parser.add_argument("--out-dir", type=str, default="research_euclidean_fractions", help="Output directory")
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    log_path = out_dir / "probe_audit.log"
    json_path = out_dir / "probe_summary.json"

    fact_anchors = list(range(1, max(args.v_max + 5, 45)))
    # Ensure prime anchors cover all primes up to v_max
    prime_anchors = [p for p in first_n_primes(max(args.v_max, 25)) if p <= max(args.v_max, 50)]
    sq_prime_anchors = [p * p for p in prime_anchors]

    total_pairs = 0
    counts = {
        "euclidean_chain_pass": 0,
        "factorial_fd_pass": 0,
        "bridge_identity_pass": 0,
        "primorial_squarefree_pass": 0,
        "squareorial_vp2_pass": 0,
        "reciprocal_pair_pass": 0,
        "reciprocal_depth_ceiling_pass": 0,
    }

    for v in range(1, args.v_max + 1):
        for u in range(-args.u_range, args.u_range + 1):
            total_pairs += 1

            # A. Euclidean (Q, r) chain + unreduced round-trip
            ec = euclidean_qr_chain(u, v)
            u_rec, v_rec = reconstruct_from_euclidean_chain(ec["steps"], ec["gcd"])
            assert (u_rec, v_rec) == (u, v)
            p_K, s_K, _ = ec["convergents"][-1]
            g = ec["gcd"]
            counts["euclidean_chain_pass"] += 1

            # B. Factorial Lighthouse (FD-1..FD-3 + exact Kempner depth)
            fm = mixed_radix_signature(u, v, fact_anchors, stop_on_zero=True)
            expected_K = kempner_factorial_depth(s_K)
            assert fm["terminated_at"] == expected_K
            assert Fraction(fm["partial_nums"][-1], fm["products"][-1]) == Fraction(u, v)
            counts["factorial_fd_pass"] += 1

            # C. Exact Bridge Theorem: Euclidean <-> Mixed-Radix
            for P_m, N_m, r_m in zip(fm["products"], fm["partial_nums"], fm["remainders"]):
                assert P_m * (g * p_K) == N_m * (g * s_K) + r_m
                assert r_m % g == 0
                assert (r_m // g) == (P_m * p_K) % s_K
            counts["bridge_identity_pass"] += 1

            # D. Primorial vs Squareorial prime-exponent termination laws
            v_exp = max_prime_exponent(s_K)
            pm = mixed_radix_signature(u, v, prime_anchors, stop_on_zero=True)
            assert (pm["terminated_at"] is not None) == (v_exp <= 1)
            counts["primorial_squarefree_pass"] += 1

            sm = mixed_radix_signature(u, v, sq_prime_anchors, stop_on_zero=True)
            assert (sm["terminated_at"] is not None) == (v_exp <= 2)
            counts["squareorial_vp2_pass"] += 1

    # E. Reciprocal pair readout: (a+b)/(ab) = 1/a + 1/b and K(sum) <= max(K(a), K(b))
    recip_fact_anchors = list(range(1, max(args.recip_max * args.recip_max + 2, 120)))
    recip_total = 0
    for a in range(1, args.recip_max + 1):
        for b in range(a, args.recip_max + 1):
            recip_total += 1
            f_sum = mixed_radix_signature(a + b, a * b, recip_fact_anchors, stop_on_zero=True)
            f_a = mixed_radix_signature(1, a, recip_fact_anchors, stop_on_zero=True)
            f_b = mixed_radix_signature(1, b, recip_fact_anchors, stop_on_zero=True)
            assert Fraction(f_sum["partial_nums"][-1], f_sum["products"][-1]) == (
                Fraction(f_a["partial_nums"][-1], f_a["products"][-1])
                + Fraction(f_b["partial_nums"][-1], f_b["products"][-1])
            )
            counts["reciprocal_pair_pass"] += 1
            assert f_sum["terminated_at"] <= max(f_a["terminated_at"], f_b["terminated_at"])
            counts["reciprocal_depth_ceiling_pass"] += 1

    # F. Showcase spot checks (including 355/113 at full K(113) = 113)
    showcase_pairs = [(22, 7), (355, 113), (-7, 12), (10, 15), (1, 12), (5, 36)]
    long_fact = list(range(1, 120))
    showcase = []
    for u, v in showcase_pairs:
        ec = euclidean_qr_chain(u, v)
        fm = mixed_radix_signature(u, v, long_fact, stop_on_zero=True)
        pm = mixed_radix_signature(u, v, prime_anchors[:10], stop_on_zero=True)
        showcase.append({
            "fraction": f"{u}/{v}",
            "gcd": ec["gcd"],
            "euclidean_q_chain": [q for q, _ in ec["steps"]],
            "factorial_q0": fm["q0"],
            "factorial_depth_K": fm["terminated_at"],
            "factorial_digits_preview": fm["digits"][:12],
            "primorial_terminated_at": pm["terminated_at"],
            "primorial_digits_preview": pm["digits"][:8],
        })

    pincers = run_discrete_continuous_pincers(depth=8)

    summary = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "parameters": vars(args),
        "total_rational_pairs": total_pairs,
        "total_reciprocal_pairs": recip_total,
        "verification_counts": counts,
        "all_invariants_passed": (
            all(counts[k] == total_pairs for k in [
                "euclidean_chain_pass",
                "factorial_fd_pass",
                "bridge_identity_pass",
                "primorial_squarefree_pass",
                "squareorial_vp2_pass",
            ])
            and counts["reciprocal_pair_pass"] == recip_total
            and counts["reciprocal_depth_ceiling_pass"] == recip_total
        ),
        "showcase": showcase,
        "discrete_to_continuous_pincers": pincers,
    }

    json_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    lines = [
        "=== Euclidean & Mixed-Radix Fraction Signatures Probe Audit ===",
        f"UTC Timestamp: {summary['timestamp_utc']}",
        f"Range: v in [1..{args.v_max}], u in [{-args.u_range}..{args.u_range}] ({total_pairs} pairs)",
        f"Euclidean (Q, r) + unimodular det + unreduced round-trip: {counts['euclidean_chain_pass']}/{total_pairs}",
        f"Factorial FD-1..FD-3 + exact Kempner depth:              {counts['factorial_fd_pass']}/{total_pairs}",
        f"Exact Euclidean <-> Mixed-Radix Bridge identity:         {counts['bridge_identity_pass']}/{total_pairs}",
        f"Primorial terminates iff v_red squarefree (v_p <= 1):    {counts['primorial_squarefree_pass']}/{total_pairs}",
        f"Squareorial terminates iff max v_p(v_red) <= 2:          {counts['squareorial_vp2_pass']}/{total_pairs}",
        f"Reciprocal readout (a+b)/(ab) = 1/a + 1/b:               {counts['reciprocal_pair_pass']}/{recip_total}",
        f"Reciprocal depth ceiling K(sum) <= max(K(a), K(b)):      {counts['reciprocal_depth_ceiling_pass']}/{recip_total}",
        "",
        "--- Showcase ---",
    ]
    for item in showcase:
        lines.append(
            f"  {item['fraction']:>7} (gcd={item['gcd']}): "
            f"CF={item['euclidean_q_chain']}, "
            f"Fact_K={item['factorial_depth_K']}, "
            f"Prim_term={item['primorial_terminated_at']}"
        )
    lines.append("")
    lines.append(f"ALL INVARIANTS PASSED: {summary['all_invariants_passed']}")
    log_text = "\n".join(lines) + "\n"
    log_path.write_text(log_text, encoding="utf-8")
    print(log_text)
    print(f"Logs written to: {log_path} and {json_path}")


if __name__ == "__main__":
    main()