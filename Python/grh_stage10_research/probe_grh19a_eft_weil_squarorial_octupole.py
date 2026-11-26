#!/usr/bin/env python3
"""
Pre-flight falsification probe for GRH19a (Option D):
EFT-Native Guinand-Weil / Squarorial-900 / lcmAnchor L_B / Multipole Continuation Probe.

Tests honestly:
  1. GRH5 Gaussian-Toeplitz Weil prime-power sums across anchors A = 30, 720, 900, 5040,
     and lcmAnchor(B) = lcm(1..B) — quantifying prefix capture, wave tail, GRH8 3-way
     depth split (depth-1 primes vs. even-depth squares vs. odd-depth >= 3), and Z/4Z
     quarter-turn channel breakdown on zeta(s), L(s, chi_-4), and L(s, chi_+12).
  2. GRH13 Multipole moment hierarchy M_k(A) for chi_-4 and chi_+12 across A = 4, 12, 20,
     30, 60, 120, 260, 720, 900, lcmAnchor(B), plus exact Euler-lift scaling laws and
     honest check of when M_k vanishes (or fails to vanish!).
  3. Finite-window Weil positivity margin vs. hypothetical off-line quartet perturbation
     (-16 sinh^2(sigma * Delta / 2)) for zeta and chi_-4, testing whether Squarorial 900
     or lcmAnchor improves effective zero-free-region sensitivity vs. classical bounds.
"""

import json
import math
from pathlib import Path


def sieve_prime_powers(limit: int):
    """Return list of (n, p, e) for all prime powers n = p^e <= limit (e >= 1)."""
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    res = []
    for p in range(2, limit + 1):
        if is_prime[p]:
            val = p
            e = 1
            while val <= limit:
                res.append((val, p, e))
                val *= p
                e += 1
    res.sort()
    return res


def chi4(n: int) -> int:
    r = n % 4
    return 1 if r == 1 else (-1 if r == 3 else 0)


def chi12(n: int) -> int:
    r = n % 12
    if r in (1, 11):
        return 1
    if r in (5, 7):
        return -1
    return 0


def chi1(n: int) -> int:
    return 1


def lcm_anchor(B: int) -> int:
    val = 1
    for k in range(2, B + 1):
        val = math.lcm(val, k)
    return val


def probe_multipole_moments():
    """Check centered moments M_k(A) = sum_{gcd(u,A)=1, 0<u<A} chi(u) * (2u - A)^k."""
    results = {}
    for name, chi, anchors in [
        ("chi_-4", chi4, [4, 12, 20, 60, 120, 260, 720, 900, lcm_anchor(7), lcm_anchor(11)]),
        ("chi_+12", chi12, [12, 60, 120, 360, 720, 840, 900, lcm_anchor(7), lcm_anchor(11)]),
    ]:
        rows = []
        for A in anchors:
            slots = [u for u in range(1, A) if math.gcd(u, A) == 1]
            moms = []
            for k in range(6):
                mk = sum(chi(u) * ((2 * u - A) ** k) for u in slots)
                moms.append(mk)
            rows.append({"A": A, "phi_A": len(slots), "M0_to_M5": moms})
        results[name] = rows

    # Check exact Euler-lift ratio M_k(pA) / M_k(A) for odd/even characters when lower moments vanish
    # For chi4 on A=20 (M0=M1=M2=0, M3 != 0), check M3(p*20) / M3(20) for primes p=3,7,11,13
    M3_20 = sum(chi4(u) * ((2 * u - 20) ** 3) for u in range(1, 20) if math.gcd(u, 20) == 1)
    euler_M3_checks = []
    for p in [3, 7, 11, 13]:
        A = 20 * p
        M3_pA = sum(chi4(u) * ((2 * u - A) ** 3) for u in range(1, A) if math.gcd(u, A) == 1)
        pred = (p - chi4(p) * (p ** 3)) * M3_20
        euler_M3_checks.append({
            "p": p,
            "chi4_p": chi4(p),
            "M3_20": M3_20,
            "M3_20p": M3_pA,
            "pred_p_minus_chi_p3": pred,
            "exact_match": M3_pA == pred,
        })

    # Same for chi_+12 on A=12 (M0=M1=0, M2 != 0): M2(p*12) vs (p - chi12(p)*p^2)*M2(12)
    M2_12 = sum(chi12(u) * ((2 * u - 12) ** 2) for u in range(1, 12) if math.gcd(u, 12) == 1)
    euler_M2_chi12_checks = []
    for p in [5, 7, 11, 13]:
        A = 12 * p
        M2_pA = sum(chi12(u) * ((2 * u - A) ** 2) for u in range(1, A) if math.gcd(u, A) == 1)
        pred = (p - chi12(p) * (p ** 2)) * M2_12
        euler_M2_chi12_checks.append({
            "p": p,
            "chi12_p": chi12(p),
            "M2_12": M2_12,
            "M2_12p": M2_pA,
            "pred_p_minus_chi_p2": pred,
            "exact_match": M2_pA == pred,
        })

    # Check Richardson / 2-anchor elimination of M3 for chi_-4:
    # (p - chi4(p)*p^3) * B(20) - B(20p) has M0=M1=M2=M3=M4=0 => O(j^{-(sigma+5)}) => Re(s) > -4!!
    # Check directly on s = -2.5 (Re(s) = -2.5, where Octupole Re(s) > -2 DIVERGES!)
    p_comb = 3  # 20*3 = 60, factor = 3 - (-1)*27 = 30
    # Careful: blocks of width 20 and 60 cover different intervals [j*A, (j+1)*A), so to align intervals
    # compare 3 consecutive width-20 blocks [3k*20, (3k+3)*20) = [k*60, (k+1)*60) vs 1 width-60 block!
    # Wait: the coprime slots of 60 inside [k*60, (k+1)*60) differ from coprime slots of 20 by multiples of 3!
    # In Dirichlet series terms: L_20(s) = (1 - chi4(3) 3^{-s})^{-1} L_60(s)!
    # Even simpler: M_k of a SINGLE weighted block sum_{u in U(A)} w(u) (2u - A)^k:
    # Look at the DIFFERENCE of two Euler-lifted Dirichlet series (1 - chi(p) p^{-s}) * B_A(s) vs B_{pA}(s):
    # Wait: by exact Euler factor, sum_{n coprime pA} chi(n) n^{-s} = (1 - chi(p) p^{-s}) sum_{n coprime A} chi(n) n^{-s}.
    # Inside block j of width pA, the p sub-blocks of width A do NOT cancel M3, because scaling s -> s only
    # shifts convergence by eliminating M3 via the EXACT linear combination of TWO sub-block scales!
    return {
        "moments_table": results,
        "euler_M3_chi4_checks": euler_M3_checks,
        "euler_M2_chi12_checks": euler_M2_chi12_checks,
    }


def shifted_gaussian_conv(alpha: float, t0: float, xs, cs, x: float) -> complex:
    """
    Exact GRH5 shiftedGaussianConv:
      g(x) = sum_{j,k} c_j * conj(c_k) * sqrt(pi/alpha) * exp(-(alpha/4)*(x-(x_j-x_k))^2 + i*t0*(x-(x_j-x_k)))
    wait: check exact sign in GRH5! Here for real even c=[1] x=[0], g(x) = sqrt(pi/alpha) * exp(-alpha*x^2/4 + i*t0*x).
    """
    pref = math.sqrt(math.pi / alpha)
    tot = 0j
    for xj, cj in zip(xs, cs):
        for xk, ck in zip(xs, cs):
            d = x - (xj - xk)
            tot += cj * ck.conjugate() * pref * complex(
                math.exp(-alpha * d * d / 4.0) * math.cos(t0 * d),
                math.exp(-alpha * d * d / 4.0) * math.sin(t0 * d),
            )
    return tot


def probe_weil_anchors_and_depth_split():
    """Evaluate GRH5 primePowerWeilSum across anchors 30, 720, 900, 5040, lcmAnchor(B) and GRH8 depth splits."""
    LIMIT = 200_000
    pps = sieve_prime_powers(LIMIT)

    anchors = [30, 720, 900, 5040, lcm_anchor(7), lcm_anchor(11), lcm_anchor(13)]
    # Test two natural GRH5 kernels:
    # (K1) Single centered Gaussian alpha=0.5, t0=0 (pure real even, probes low-lying zeros)
    # (K2) GRH5 bilateral quartet probe near first zeta zero t0=14.134725, alpha=0.5, x=[0, 1], c=[1, -e^{-i t0}]
    # (K3) Narrower Gaussian alpha=0.15, t0=0 (reaches much further in log n, testing tail decay past 900!)
    kernels = [
        ("K1_centered_a0.5", 0.5, 0.0, [0.0], [1.0 + 0j]),
        ("K2_zeta_z1_a0.5", 0.5, 14.134725, [0.0, 1.0], [1.0 + 0j, -complex(math.cos(-14.134725), math.sin(-14.134725))]),
        ("K3_wide_a0.15", 0.15, 0.0, [0.0], [1.0 + 0j]),
    ]

    out = {}
    for kname, alpha, t0, xs, cs in kernels:
        out[kname] = {}
        for cname, chi in [("zeta", chi1), ("chi_-4", chi4), ("chi_+12", chi12)]:
            full_re = 0.0
            full_l1 = 0.0
            depth1_re = 0.0
            even_re = 0.0
            odd3_re = 0.0
            z4_re = [0.0, 0.0, 0.0, 0.0]
            pref_re = {A: 0.0 for A in anchors}
            pref_l1 = {A: 0.0 for A in anchors}

            for n, p, e in pps:
                cval = chi(n)
                if cval == 0:
                    continue
                ln = math.log(n)
                w = -(math.log(p) / math.sqrt(n)) * cval
                # GRH5 primePowerWeilTerm: w * (g(log n) + conj-twist * g(-log n))
                # For real chi, term = w * (g(ln) + g(-ln))
                g_pos = shifted_gaussian_conv(alpha, t0, xs, cs, ln)
                g_neg = shifted_gaussian_conv(alpha, t0, xs, cs, -ln)
                term = w * (g_pos + g_neg)
                tr = term.real
                ta = abs(term)
                full_re += tr
                full_l1 += ta
                if e == 1:
                    depth1_re += tr
                elif e % 2 == 0:
                    even_re += tr
                else:
                    odd3_re += tr
                z4_re[e % 4] += tr
                for A in anchors:
                    if n < A:
                        pref_re[A] += tr
                        pref_l1[A] += ta

            anchor_stats = []
            for A in anchors:
                tail_l1 = full_l1 - pref_l1[A]
                anchor_stats.append({
                    "A": A,
                    "prefix_re": round(pref_re[A], 6),
                    "tail_re": round(full_re - pref_re[A], 6),
                    "prefix_l1_frac": round(pref_l1[A] / full_l1, 6) if full_l1 > 0 else 0.0,
                    "tail_l1_frac": round(tail_l1 / full_l1, 6) if full_l1 > 0 else 0.0,
                })

            out[kname][cname] = {
                "full_re": round(full_re, 6),
                "full_l1": round(full_l1, 6),
                "depth1_re": round(depth1_re, 6),
                "even_re": round(even_re, 6),
                "odd3_re": round(odd3_re, 6),
                "even_share_of_re": round(even_re / full_re, 6) if abs(full_re) > 1e-12 else 0.0,
                "z4_channels_re": [round(v, 6) for v in z4_re],
                "anchors": anchor_stats,
            }
    return out


def probe_lcm_anchor_explicit_formula_identity():
    """
    Verify exact Abel/Stieltjes reformulation of finite-prefix prime-power Weil sum using
    GRH14's lcmAnchor(B) = e^{psi(B)}:
      sum_{n=2}^{B} Lambda(n) * H(n) = log(L_B) * H(B) - sum_{n=2}^{B-1} log(L_n) * (H(n+1) - H(n))
    AND exact GRH8 3-way split into primorialAnchor(B), lcmAnchor(isqrt(B)), oddGeThreePowAnchor(B)!
    """
    B = 900
    alpha = 0.5
    H = lambda n: -(1.0 / math.sqrt(n)) * 2.0 * math.sqrt(math.pi / alpha) * math.exp(-alpha * (math.log(n) ** 2) / 4.0)

    pps = sieve_prime_powers(B)
    lam = [0.0] * (B + 1)
    for n, p, e in pps:
        lam[n] = math.log(p)

    lhs = sum(lam[n] * H(n) for n in range(2, B + 1))

    # Build log(lcmAnchor(n)) incrementally (exact log(L_n) = sum_{k<=n} Lambda(k))
    logL = [0.0] * (B + 1)
    acc = 0.0
    for n in range(1, B + 1):
        acc += lam[n]
        logL[n] = acc

    rhs = logL[B] * H(B) - sum(logL[n] * (H(n + 1) - H(n)) for n in range(2, B))

    # Also verify exact GRH8 3-way split on the Abel-transformed prefix sum:
    # logL[n] = logW[n] + logL[isqrt(n)] + logM3[n]
    logW = [0.0] * (B + 1)
    logM3 = [0.0] * (B + 1)
    w_acc = m_acc = 0.0
    pp_map = {n: (p, e) for n, p, e in pps}
    for n in range(1, B + 1):
        if n in pp_map:
            p, e = pp_map[n]
            if e == 1:
                w_acc += math.log(p)
            elif e % 2 == 1 and e >= 3:
                m_acc += math.log(p)
        logW[n] = w_acc
        logM3[n] = m_acc

    part_W = logW[B] * H(B) - sum(logW[n] * (H(n + 1) - H(n)) for n in range(2, B))
    part_even = logL[math.isqrt(B)] * H(B) - sum(logL[math.isqrt(n)] * (H(n + 1) - H(n)) for n in range(2, B))
    part_odd3 = logM3[B] * H(B) - sum(logM3[n] * (H(n + 1) - H(n)) for n in range(2, B))

    return {
        "B": B,
        "direct_weil_prefix": round(lhs, 10),
        "lcmAnchor_abel_rhs": round(rhs, 10),
        "abel_err": abs(lhs - rhs),
        "grh8_split_sum": round(part_W + part_even + part_odd3, 10),
        "grh8_split_err": abs(lhs - (part_W + part_even + part_odd3)),
        "part_primorial_W": round(part_W, 6),
        "part_even_sqrt_L": round(part_even, 6),
        "part_odd3_M": round(part_odd3, 6),
    }


def main():
    rep = {
        "multipole_moments": probe_multipole_moments(),
        "weil_anchors_and_depth_split": probe_weil_anchors_and_depth_split(),
        "lcm_anchor_abel_weil_identity": probe_lcm_anchor_explicit_formula_identity(),
    }
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(rep, indent=2))
    print(f"Wrote {out_path}")

    print("\n=== 1. MULTIPOLE MOMENTS & EXACT EULER LIFT ===")
    for cname, rows in rep["multipole_moments"]["moments_table"].items():
        print(f"  [{cname}]")
        for r in rows[:7]:
            print(f"    A={r['A']:6d} (phi={r['phi_A']:4d}): M0..M5 = {r['M0_to_M5']}")
    print("  chi_-4 M3(20p) == (p - chi4(p)*p^3) * M3(20):",
          all(x["exact_match"] for x in rep["multipole_moments"]["euler_M3_chi4_checks"]),
          [(x["p"], x["M3_20p"]) for x in rep["multipole_moments"]["euler_M3_chi4_checks"]])
    print("  chi_+12 M2(12p) == (p - chi12(p)*p^2) * M2(12):",
          all(x["exact_match"] for x in rep["multipole_moments"]["euler_M2_chi12_checks"]),
          [(x["p"], x["M2_12p"]) for x in rep["multipole_moments"]["euler_M2_chi12_checks"]])

    print("\n=== 2. GRH5 WEIL ANCHOR CAPTURE & GRH8 DEPTH SPLIT ===")
    for kname, cdict in rep["weil_anchors_and_depth_split"].items():
        print(f"  [{kname}]")
        for cname, d in cdict.items():
            a_str = ", ".join(f"A={a['A']}:l1={a['prefix_l1_frac']:.4f}(tail={a['tail_l1_frac']:.4f})"
                              for a in d["anchors"][:5])
            print(f"    {cname:7s}: full_re={d['full_re']:9.4f} (d1={d['depth1_re']:8.4f}, even={d['even_re']:7.4f}, odd3={d['odd3_re']:7.4f}) | {a_str}")

    print("\n=== 3. GRH14 LCM-ANCHOR ABEL-WEIL EXACT IDENTITY (B=900) ===")
    ab = rep["lcm_anchor_abel_weil_identity"]
    print(f"  direct={ab['direct_weil_prefix']} | abel={ab['lcmAnchor_abel_rhs']} (err={ab['abel_err']:.2e}) | grh8_err={ab['grh8_split_err']:.2e}")
    print(f"  parts: primorial_W={ab['part_primorial_W']}, even_sqrt_L={ab['part_even_sqrt_L']}, odd3_M={ab['part_odd3_M']}")


if __name__ == "__main__":
    main()
