#!/usr/bin/env python3
"""
Track NSC-12: Euclidean (Platonic) Solids, 3D Cubic Shell Clocks, Centered-Hexagonal
C-A Onset Factorization, G0.5 Simplicial Topology & Cut-and-Project Quasicrystal Audit.

Investigates:
  1. Exact 3D Euclidean Solid Figurate Identities (Delta^3 = const, Delta^4 = 0) &
     NEW Exact 6k +- 1 Cubic-Onset (C-A) Centered-Hexagonal & Dodecahedral Laws:
       - (6k - 1)^3 + 1 == 18 * k * H_{2k}   and   (6k + 1)^3 - 1 == 18 * k * H_{2k+1},
         where H_n = 3n(n-1) + 1 is the Centered Hexagonal ({6, 3}) number!
       - Dodecahedral-Pentagonal Product Law: Dod_k = P_5(k) * (3k - 2),
         48 * Dod_k = ((6k - 1)^2 - 1) * (6k - 4)!
       - Exact 3D Cubic Spawning Law: C(x) = (x^3 - x)/24 = x * P(x) = Tet_{x-1}/4 obeys
         C(p^e m) = p^{3e} C(m) + p^e m P(p^e) for all 6-rough m, prime p >= 5!
  2. 3D Cubic Legendre Shells (C^3, (C+1)^3) — Fourth-Root & Cube-Root Bipartite Audit:
     - On cubic shells (width 3C^2 + 3C), sieve ratio at cube-root z_3 = C is ALREADY u = 2.0,
       and at fourth-root z_4 = floor(C^{3/4}) is u = 8/3 = 2.667!
     - Checks exact zero-slack / residual slack of our static Bipartite split on cubic shells
       (C = 10..200) and consecutive-shell CV & Laguerre-Samuelson floor!
  3. Simplicial Topology & Platonic Curvature Sign of G0.5 2D Collision Complex:
     - Computes exact V, E, F, Euler characteristic chi = V - E + F, components beta_0,
       cycle rank beta_1 = E - V + beta_0 (for 1-skeleton), average face degree / vertex
       degree q_bar, and Platonic curvature sign (1/3 + 1/q_bar - 1/2) on Goldbach (8!, 9!, 10!)
       and Legendre (S = 100..50,000), comparing full complex vs. our static bipartite subgraph!
  4. Cut-and-Project Quasicrystal Spectral Comparison:
     - Compares log-space Fourier Bragg-peak concentration (top-10 energy & IPR) of
       5-smooth prime-power ladders against a genuine 1D Fibonacci golden-ratio cut-and-project
       quasicrystal floor((n+1)/phi) - floor(n/phi)!
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from pathlib import Path
import numpy as np


def sieve(n: int) -> np.ndarray:
    a = np.ones(n + 1, dtype=bool)
    a[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if a[p]:
            a[p * p :: p] = False
    return a


def icbrt(n: int) -> int:
    c = int(round(n ** (1.0 / 3.0)))
    while (c + 1) ** 3 <= n:
        c += 1
    while c ** 3 > n:
        c -= 1
    return c


def verify_euclidean_solids_and_cubic_ca_laws() -> dict:
    """Exact verification of all 5 Platonic figurate Delta^3 laws + 6k+-1 C-A Centered-Hexagonal law."""
    def d3(fn, n_max=50):
        vals = [fn(n) for n in range(1, n_max + 1)]
        for _ in range(3):
            vals = [vals[i + 1] - vals[i] for i in range(len(vals) - 1)]
        assert len(set(vals)) == 1
        return vals[0]

    platonic_d3 = {
        "Tetrahedron_{3,3}": d3(lambda n: n * (n + 1) * (n + 2) // 6),
        "Cube_{4,3}": d3(lambda n: n ** 3),
        "Octahedron_{3,4}": d3(lambda n: n * (2 * n * n + 1) // 3),
        "Dodecahedron_{5,3}": d3(lambda n: n * (3 * n - 1) * (3 * n - 2) // 2),
        "Icosahedron_{3,5}": d3(lambda n: n * (5 * n * n - 5 * n + 2) // 2),
    }
    assert platonic_d3 == {
        "Tetrahedron_{3,3}": 1,
        "Cube_{4,3}": 6,
        "Octahedron_{3,4}": 4,
        "Dodecahedron_{5,3}": 27,
        "Icosahedron_{3,5}": 15,
    }

    # Verify Centered-Hexagonal C-A factorization & Dodecahedral-Pentagonal law for k = 1..1000
    H = lambda n: 3 * n * (n - 1) + 1
    P5 = lambda n: n * (3 * n - 1) // 2
    Dod = lambda n: n * (3 * n - 1) * (3 * n - 2) // 2
    Tet = lambda n: n * (n + 1) * (n + 2) // 6

    ca_checks = 0
    for k in range(1, 1001):
        assert (6 * k - 1) ** 3 + 1 == 18 * k * H(2 * k)
        assert (6 * k + 1) ** 3 - 1 == 18 * k * H(2 * k + 1)
        assert Dod(k) == P5(k) * (3 * k - 2)
        assert 48 * Dod(k) == ((6 * k - 1) ** 2 - 1) * (6 * k - 4)
        # Centered hexagonal sum = exact cube
        if k <= 100:
            assert sum(H(j) for j in range(1, k + 1)) == k ** 3
        ca_checks += 1

    # Verify 3D Cubic Spawning Law C(x) = (x^3 - x)/24 = x*P(x) = Tet(x-1)/4
    spawn3_checks = 0
    P = lambda x: (x * x - 1) // 24
    C3 = lambda x: (x ** 3 - x) // 24
    for p in (5, 7, 11, 13, 17, 19):
        for e in (1, 2, 3):
            pe = p ** e
            for m in range(1, 100):
                if math.gcd(m, 6) != 1:
                    continue
                x = pe * m
                assert C3(x) == x * P(x)
                assert 4 * C3(x) == Tet(x - 1)
                assert C3(x) == (pe ** 3) * C3(m) + pe * m * P(pe)
                spawn3_checks += 1

    return {
        "platonic_Delta3_exact": platonic_d3,
        "cubic_CA_centered_hex_and_dod_checks": ca_checks,
        "cubic_spawning_checks": spawn3_checks,
        "all_100pct_exact": True,
    }


def analyze_3d_cubic_shells(all_primes: list[int]) -> dict:
    """
    Test our static Bipartite identity on 3D Cubic Shells I_C^{(3)} = (C^3, (C+1)^3)
    at BOTH cube-root z_3 = C (u = 2.0!) and fourth-root z_4 = floor(B^{1/4}) (u = 8/3 = 2.667!).
    """
    ladder = []
    for C in (10, 20, 40, 60, 100, 150, 200):
        A = C ** 3 + 1
        B = (C + 1) ** 3 - 1
        W = B - A + 1
        sqB = math.isqrt(B)
        # 1. Cube-root cutoff z3 = C (every composite in T_{z3} has Omega <= 2 -> semiprimes pq!)
        # Wait: can two primes p, q in (C, sqrt(B)] multiply into (C^3, (C+1)^3)?
        # YES! sqrt(B) ~ C^{1.5}, so p*q can reach C^3! Wait: p <= sqrt(B), q <= sqrt(B) => p*q <= B!
        # Let's check exact max_k inside T_{z3} AND T_{z4}!
        z3 = C
        rough3 = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z3:
                break
            rough3[(-A) % p :: p] = False
        hits3 = np.zeros(W, dtype=np.int16)
        for p in all_primes:
            if p <= z3:
                continue
            if p > sqB:
                break
            hits3[(-A) % p :: p] += 1
        k3 = hits3[rough3]
        pi_C = int(np.count_nonzero(k3 == 0))
        T_z3 = len(k3)
        S1_z3 = int(k3.sum())
        max_k3 = int(k3.max()) if len(k3) else 0
        # Notice: on (C^3, (C+1)^3), z3 = C => p*q*r > C^3, wait: (C+1)^3 > B! So Omega <= 2 in T_{z3}!
        # So hits3 in {0, 1, 2}! Every composite in T_{z3} is a semiprime p*q with p <= sqB < q (k=1) OR p,q <= sqB (k=2 -> ONLY if p=q=sqB? No, p*q <= sqB^2 <= B!)
        k3_eq2 = int(np.count_nonzero(k3 == 2))

        # 2. Fourth-root cutoff z4 = floor(B^{1/4}), split at c = floor(B^{1/3}) = C
        z4 = math.isqrt(sqB)
        c = icbrt(B)
        rough4 = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z4:
                break
            rough4[(-A) % p :: p] = False
        nA = np.zeros(W, dtype=np.int16)
        nB = np.zeros(W, dtype=np.int16)
        for p in all_primes:
            if p <= z4:
                continue
            if p > sqB:
                break
            if p <= c:
                nA[(-A) % p :: p] += 1
            else:
                nB[(-A) % p :: p] += 1
        rA = nA[rough4].astype(np.int64)
        rB = nB[rough4].astype(np.int64)
        T_z4 = len(rA)
        S1_z4 = int((rA + rB).sum())
        bip_z4 = int((rA * rB).sum())
        bip_lb_z4 = T_z4 - S1_z4 + bip_z4
        # Count slack components: pure A-edges/triangles (rA>=2, rB=0) and pure B-edges (rB>=2, rA=0)
        slack = pi_C - bip_lb_z4
        ladder.append({
            "C": C, "W": W, "pi_C": pi_C,
            "z3": z3, "u_z3": round(math.log(W) / math.log(z3), 3),
            "T_z3": T_z3, "z3_raw_lb": T_z3 - S1_z3, "z3_k2_semiprimes": k3_eq2,
            "z4": z4, "u_z4": round(math.log(W) / math.log(z4), 3),
            "T_z4": T_z4, "S1_z4": S1_z4, "bip_E_z4": bip_z4,
            "bip_lb_z4": bip_lb_z4, "slack_z4": slack,
            "bip_recovery_pct": round(100.0 * bip_lb_z4 / pi_C, 2),
        })

    # Consecutive 40-shell scan C = 100..139 (width-normalized density pi_C / (W_C / ln(C^3)) so quadratic width drift is removed!)
    pi_norm, tz_norm, bip_norm = [], [], []
    for C in range(100, 140):
        A = C ** 3 + 1
        B = (C + 1) ** 3 - 1
        W = B - A + 1
        sqB = math.isqrt(B)
        z4 = math.isqrt(sqB)
        c = icbrt(B)
        rough4 = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z4:
                break
            rough4[(-A) % p :: p] = False
        nA = np.zeros(W, dtype=np.int16)
        nB = np.zeros(W, dtype=np.int16)
        for p in all_primes:
            if p <= z4:
                continue
            if p > sqB:
                break
            if p <= c:
                nA[(-A) % p :: p] += 1
            else:
                nB[(-A) % p :: p] += 1
        rA = nA[rough4].astype(np.int64)
        rB = nB[rough4].astype(np.int64)
        scale = W / math.log(A)
        pi_c = int(np.count_nonzero((rA + rB) == 0))
        tz_c = len(rA)
        bip_c = tz_c - int((rA + rB).sum()) + int((rA * rB).sum())
        pi_norm.append(pi_c / scale)
        tz_norm.append(tz_c / scale)
        bip_norm.append(bip_c / scale)

    def norm_stats(arr):
        a = np.array(arr, dtype=np.float64)
        mu, sd = float(a.mean()), float(a.std())
        L = len(a)
        ls2_ratio = mu - math.sqrt(L - 1) * sd
        return {"min": round(float(a.min()), 4), "mu": round(mu, 4), "sd": round(sd, 4), "cv_pct": round(100 * sd / mu, 3), "ls2_norm": round(ls2_ratio, 4)}

    return {
        "cubic_shell_ladder": ladder,
        "scan_C_100_139_normalized": {
            "pi_over_W_lnA": norm_stats(pi_norm),
            "T_z4_over_W_lnA": norm_stats(tz_norm),
            "bip_lb_over_W_lnA": norm_stats(bip_norm),
        },
    }


def analyze_simplicial_topology(all_primes: list[int]) -> list[dict]:
    """Compute exact 2D simplicial complex topology (V, E, F, chi, beta_0, beta_1, q_bar, curvature)."""
    results = []
    # 1. Legendre shells (up to S=100,000 to capture exact Spherical -> Flat {3,6} -> Hyperbolic transition!)
    for S in (100, 1000, 10561, 50000, 100000):
        A = S * S + 1
        B = (S + 1) * (S + 1) - 1
        W = B - A + 1
        z = math.isqrt(S)
        c = icbrt(B)
        rough = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z:
                break
            rough[(-A) % p :: p] = False
        late_ps = [p for p in all_primes if z < p <= S]
        hit_map = defaultdict(list)
        for p in late_ps:
            start = (-A) % p
            for idx in range(start, W, p):
                if rough[idx]:
                    hit_map[idx].append(p)

        edges = set()
        bip_edges = set()
        triangles = set()
        active_verts = set()
        for idx, ps in hit_map.items():
            if len(ps) == 2:
                u, v = ps[0], ps[1]
                edges.add((u, v))
                active_verts.update((u, v))
                if (u <= c) != (v <= c):
                    bip_edges.add((u, v))
            elif len(ps) == 3:
                u, v, w = ps[0], ps[1], ps[2]
                triangles.add((u, v, w))
                active_verts.update((u, v, w))
                for e_pair in ((u, v), (u, w), (v, w)):
                    edges.add(e_pair)
                    if (e_pair[0] <= c) != (e_pair[1] <= c):
                        bip_edges.add(e_pair)

        # Connected components beta_0 on active vertices
        adj = defaultdict(list)
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        seen = set()
        comps = 0
        for v in active_verts:
            if v not in seen:
                comps += 1
                stack = [v]
                seen.add(v)
                while stack:
                    cur = stack.pop()
                    for nxt in adj[cur]:
                        if nxt not in seen:
                            seen.add(nxt)
                            stack.append(nxt)

        V = len(active_verts)
        E_cnt = len(edges)
        F_cnt = len(triangles)
        chi = V - E_cnt + F_cnt
        beta1_1skel = E_cnt - V + comps
        q_bar = (2.0 * E_cnt / V) if V > 0 else 0.0
        # Platonic curvature defect 1/3 + 1/q_bar - 1/2 (positive=spherical, 0=flat, negative=hyperbolic)
        curv = (1.0 / 3.0 + 1.0 / q_bar - 0.5) if q_bar > 0 else 0.0
        results.append({
            "carrier": f"LEG_S={S}",
            "V_late_total": len(late_ps), "V_active": V,
            "E_full": E_cnt, "E_bipartite": len(bip_edges), "F_triangles": F_cnt,
            "chi_V_minus_E_plus_F": chi,
            "components_beta0": comps,
            "cycle_rank_1skel": beta1_1skel,
            "E_over_F": round(E_cnt / F_cnt, 3) if F_cnt else None,
            "avg_vertex_deg_qbar": round(q_bar, 3),
            "platonic_curvature_sign": "spherical (>0)" if curv > 0.01 else ("flat (~0)" if abs(curv) <= 0.01 else "hyperbolic (<0)"),
            "curv_val": round(curv, 4),
        })
    return results


def analyze_quasicrystal_bragg_comparison() -> dict:
    """
    Compare log-space Fourier Bragg-peak concentration of 5-smooth prime-power ladder
    (projected onto uniform log-grid) vs. 1D Fibonacci golden-ratio cut-and-project quasicrystal!
    """
    N_grid = 2048
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    # 1. Genuine 1D Fibonacci cut-and-project quasicrystal indicator (length 2048)
    n = np.arange(N_grid, dtype=np.int64)
    fib_qc = (np.floor((n + 2) / phi) - np.floor((n + 1) / phi)).astype(np.float64)

    # 2. 5-smooth prime-power lattice in log-space u = ln(n) binned onto 2048 uniform log bins in [0, ln(10^6)]
    sm5 = [1]
    for p in (2, 3, 5):
        new_v = []
        for v in sm5:
            x = v * p
            while x <= 1_000_000:
                new_v.append(x)
                x *= p
        sm5.extend(new_v)
    u_vals = np.log(np.array(sm5, dtype=np.float64))
    u_max = math.log(1_000_000)
    log_hist, _ = np.histogram(u_vals, bins=N_grid, range=(0.0, u_max))
    log_sig = log_hist.astype(np.float64)

    # 3. Control: pure periodic square wave (exact rational crystal) and random Poisson binary vector
    rng = np.random.default_rng(42)
    rand_sig = rng.binomial(1, float(fib_qc.mean()), size=N_grid).astype(np.float64)

    def spectral_metrics(sig: np.ndarray) -> dict:
        x = sig - sig.mean()
        p = np.abs(np.fft.rfft(x)[1:]) ** 2
        p_norm = p / p.sum()
        p_sorted = np.sort(p_norm)[::-1]
        ipr = float(np.sum(p_norm ** 2))  # Inverse Participation Ratio (1 = single peak, 1/M = white noise)
        return {
            "top_5_peak_pct": round(100.0 * float(p_sorted[:5].sum()), 2),
            "top_20_peak_pct": round(100.0 * float(p_sorted[:20].sum()), 2),
            "IPR_bragg_sharpness": round(ipr, 5),
            "IPR_over_whitenoise": round(ipr * len(p_norm), 2),
        }

    return {
        "Fibonacci_1D_Quasicrystal": spectral_metrics(fib_qc),
        "Smooth_5limit_LogSpace_Lattice": spectral_metrics(log_sig),
        "Random_Poisson_Control": spectral_metrics(rand_sig),
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    p_mask = sieve(100000)
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]

    print("=== Part 1: 5 Euclidean Solids Delta^3 + Exact 6k+-1 Cubic C-A Centered-Hexagonal Laws ===", flush=True)
    sol = verify_euclidean_solids_and_cubic_ca_laws()
    print(f"VERIFIED 100% EXACT: {sol}", flush=True)

    print("\n=== Part 2: 3D Cubic Shells (C^3, (C+1)^3) — Cube-Root & Fourth-Root Bipartite Audit ===", flush=True)
    cub = analyze_3d_cubic_shells(all_primes)
    for r in cub["cubic_shell_ladder"]:
        print(
            f"  C={r['C']:3d} (W={r['W']:6d}) | pi={r['pi_C']:5d} | "
            f"z3={r['z3']:3d}(u={r['u_z3']:.2f}) k2={r['z3_k2_semiprimes']:3d} raw={r['z3_raw_lb']:5d} | "
            f"z4={r['z4']:2d}(u={r['u_z4']:.2f}) bip_lb={r['bip_lb_z4']:5d} ({r['bip_recovery_pct']:6.2f}%, slack={r['slack_z4']})",
            flush=True,
        )
    print(f"  Consecutive 40 Cubic Shells C=100..139 (width-normalized): {cub['scan_C_100_139_normalized']}", flush=True)

    print("\n=== Part 3: G0.5 2D Simplicial Complex Topology & Platonic Curvature Sign ===", flush=True)
    topo = analyze_simplicial_topology(all_primes)
    for r in topo:
        print(
            f"  {r['carrier']:12s} | V={r['V_active']:4d} E={r['E_full']:4d} (Bip={r['E_bipartite']:4d}) F={r['F_triangles']:4d} | "
            f"chi={r['chi_V_minus_E_plus_F']:5d} beta0={r['components_beta0']:3d} E/F={r['E_over_F']} "
            f"q_bar={r['avg_vertex_deg_qbar']:.2f} => {r['platonic_curvature_sign']}",
            flush=True,
        )

    print("\n=== Part 4: Cut-and-Project Quasicrystal vs. 5-Smooth Log-Space Bragg Spectrum ===", flush=True)
    qc = analyze_quasicrystal_bragg_comparison()
    for name, m in qc.items():
        print(f"  {name:32s} | top5={m['top_5_peak_pct']:5.2f}% top20={m['top_20_peak_pct']:5.2f}% | IPR={m['IPR_bragg_sharpness']:.5f} ({m['IPR_over_whitenoise']:.1f}x WN)", flush=True)

    out_path = out_dir / "nsc12_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "euclidean_solids_and_cubic_ca": sol,
        "cubic_shells_3d": cub,
        "simplicial_topology": topo,
        "quasicrystal_bragg": qc,
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
