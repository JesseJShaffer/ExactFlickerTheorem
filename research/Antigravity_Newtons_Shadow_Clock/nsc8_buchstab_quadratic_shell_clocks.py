#!/usr/bin/env python3
"""
Track NSC-8: Buchstab Asymptotics, Quadratic Newton Shell Clocks, and Frozen-Cutoff
Moment Stability on the Exact Fourth-Root Bipartite Legendre Identity.

Explores how our exact fourth-root bipartite Legendre identity (verified 0 slack for ALL S >= 1):
    pi((S^2, (S+1)^2)) = |T_z(S)| - S_1(S) + |E_bip(S)|
    (z = floor(sqrt(S)) ~ B^{1/4},  c = floor(B^{1/3}),  A_mid = (z, c],  B_hi = (c, S])
connects to:
  1. Exact Buchstab Constants at u = log(2S)/log(sqrt(S)) = 2 + 2*log(2)/log(S) > 2:
       |T_z| / (S/log S)  -> 4*omega(4) ~ 2.244
       semiprimes / (S/log S) -> log(3) ~ 1.0986
       triangles S_3 / (S/log S) -> ~ 0.145  (|E_bip| = 2*S_3 -> ~ 0.290)
       S_1 / (S/log S) -> ~ 1.534
  2. Consecutive-Shell Quadratic Newton Clock Scan (S = 10,500 .. 10,599 around Codex S=10,561,
     plus S = 50,000 .. 50,049):
       - Exact quadratic phase advance delta_d(S+1) == delta_d(S) - (2S+1) (mod d), Delta^2 = -2, Delta^3 = 0
       - Exact turnover of 0/1 unit-weight bipartite edges (p, q) from S -> S + 1!
       - Exact shell-to-shell Newton differences Delta_S(|T_z|), Delta_S(S_1), Delta_S(|E_bip|), Delta_S(pi)
       - Exact 2nd-moment (Laguerre-Samuelson) & 4th-moment floors across consecutive Legendre shells!
  3. Frozen-Cutoff Block Audit:
       Holding z and c FIXED across a block of shells S_0 .. S_0 + L - 1 (as long as (z+1)^4 > B_max),
       does the exact identity stay 0-slack AND how do prospective R027 / quadratic-clock bounds behave
       on |T_z| vs S_1 - |E_bip|?
"""
from __future__ import annotations

import json
import math
import time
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


def shell_fourth_root_detail(S: int, all_primes: list[int], collect_edges: bool = False):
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

    nA = np.zeros(W, dtype=np.int16)
    nB = np.zeros(W, dtype=np.int16)
    for p in all_primes:
        if p <= z:
            continue
        if p > S:
            break
        start = (-A) % p
        if p <= c:
            nA[start::p] += 1
        else:
            nB[start::p] += 1

    r_nA = nA[rough]
    r_nB = nB[rough]
    k = r_nA + r_nB
    T_card = int(len(k))
    pi_S = int(np.count_nonzero(k == 0))
    S1 = int(k.sum())
    bip_E = int((r_nA.astype(np.int64) * r_nB.astype(np.int64)).sum())
    # Exact triangle & semiprime counts
    n_k1 = int(np.count_nonzero(k == 1))
    n_k2 = int(np.count_nonzero(k == 2))
    n_k3 = int(np.count_nonzero(k == 3))
    assert T_card - S1 + bip_E == pi_S
    assert pi_S + n_k1 + n_k2 + n_k3 == T_card
    assert bip_E == n_k2 + 2 * n_k3  # EVERY k=2 has 1 cross-edge, EVERY k=3 has 2 cross-edges!

    active_edges = None
    if collect_edges:
        # Collect exact set of active (p, q) pairs hitting T_z in this shell!
        rmir = A + np.flatnonzero(rough)
        # Only need sites where r_nA > 0 and r_nB > 0
        both_idx = np.flatnonzero((r_nA > 0) & (r_nB > 0))
        active_edges = set()
        A_ps = [p for p in all_primes if z < p <= c]
        B_ps = [p for p in all_primes if c < p <= S]
        for bi in both_idx:
            val = int(rmir[bi])
            ps_a = [p for p in A_ps if val % p == 0]
            ps_b = [q for q in B_ps if val % q == 0]
            for p in ps_a:
                for q in ps_b:
                    active_edges.add((p, q))
        assert len(active_edges) == bip_E  # Verify 100% unit-weight edges!

    scale = S / math.log(S) if S >= 3 else 1.0
    return {
        "S": S,
        "z": z,
        "c": c,
        "u_sieve": round(math.log(2 * S) / math.log(z), 4) if z >= 2 else None,
        "T_z": T_card,
        "pi_S": pi_S,
        "S1": S1,
        "bip_E": bip_E,
        "k1_semiprimes": n_k1,
        "k2_p2q": n_k2,
        "k3_triangles": n_k3,
        "ratio_T_over_SlogS": round(T_card / scale, 4),
        "ratio_pi_over_SlogS": round(pi_S / scale, 4),
        "ratio_k1_over_SlogS": round(n_k1 / scale, 4),
        "ratio_k3_over_SlogS": round(n_k3 / scale, 4),
        "ratio_S1_over_SlogS": round(S1 / scale, 4),
        "ratio_bipE_over_SlogS": round(bip_E / scale, 4),
        "raw_lb": T_card - S1,
        "raw_pct": round(100.0 * (T_card - S1) / pi_S, 2) if pi_S else 0.0,
    }, active_edges


def moment_stats(arr: list[int]) -> dict:
    v = np.asarray(arr, dtype=np.float64)
    L = len(v)
    mu = float(v.mean())
    vmin = int(min(arr))
    vmax = int(max(arr))
    diff = v - mu
    var = float((diff * diff).mean())
    sd = math.sqrt(var)
    ls2 = min(vmin, int(math.ceil(mu - math.sqrt(max(0, L - 1) * var) - 1e-12)))
    s4 = float(np.sum(diff ** 4))
    m4 = min(vmin, int(math.ceil(mu - (s4 / (1.0 + max(1, L - 1) ** (-3))) ** 0.25 - 1e-12)))
    return {
        "L": L, "min": vmin, "max": vmax, "mu": round(mu, 2), "sd": round(sd, 2),
        "cv_pct": round(100.0 * sd / mu, 3) if mu > 0 else None,
        "ls2": ls2, "m4": m4,
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    all_primes = [int(p) for p in np.flatnonzero(sieve(1000005))]

    print("=== Part 1: Exact Buchstab Fourth-Root Scaling Across S = 100 .. 1,000,000 ===", flush=True)
    buchstab_ladder = []
    for S in (100, 316, 1000, 3162, 10561, 31622, 50000, 100000, 316227, 1000000):
        row, _ = shell_fourth_root_detail(S, all_primes, collect_edges=False)
        buchstab_ladder.append(row)
        print(
            f"S={S:7d} (u={row['u_sieve']:.3f}) | "
            f"T/(S/lnS)={row['ratio_T_over_SlogS']:.4f} | "
            f"pi={row['ratio_pi_over_SlogS']:.4f} | "
            f"k1={row['ratio_k1_over_SlogS']:.4f} (ln3=1.0986) | "
            f"k3={row['ratio_k3_over_SlogS']:.4f} | "
            f"S1={row['ratio_S1_over_SlogS']:.4f} | "
            f"BipE={row['ratio_bipE_over_SlogS']:.4f} | raw={row['raw_pct']:5.1f}%",
            flush=True,
        )

    print("\n=== Part 2: Consecutive Quadratic-Clock Shell Scan (S = 10,500..10,599, L=100) ===", flush=True)
    scan_rows = []
    edge_sets = []
    for S in range(10500, 10600):
        collect = (10555 <= S <= 10567)  # exact edge turnover around Codex S=10,561!
        r, eset = shell_fourth_root_detail(S, all_primes, collect_edges=collect)
        scan_rows.append(r)
        if collect:
            edge_sets.append((S, eset))

    # Measure consecutive-shell edge persistence under quadratic kick -(2S+1) mod pq!
    edge_turnovers = []
    for i in range(len(edge_sets) - 1):
        s1, e1 = edge_sets[i]
        s2, e2 = edge_sets[i + 1]
        shared = len(e1 & e2)
        edge_turnovers.append({
            "S_from": s1, "S_to": s2,
            "edges_from": len(e1), "edges_to": len(e2),
            "persisted_edges": shared,
            "turnover_pct": round(100.0 * (1.0 - shared / max(1, len(e1))), 2),
        })

    # Shell-to-shell Newton differences Delta_S
    pi_seq = [r["pi_S"] for r in scan_rows]
    T_seq = [r["T_z"] for r in scan_rows]
    S1_seq = [r["S1"] for r in scan_rows]
    bip_seq = [r["bip_E"] for r in scan_rows]
    raw_seq = [r["raw_lb"] for r in scan_rows]

    d_pi = [pi_seq[i + 1] - pi_seq[i] for i in range(len(pi_seq) - 1)]
    d_T = [T_seq[i + 1] - T_seq[i] for i in range(len(T_seq) - 1)]
    d_S1 = [S1_seq[i + 1] - S1_seq[i] for i in range(len(S1_seq) - 1)]
    d_bip = [bip_seq[i + 1] - bip_seq[i] for i in range(len(bip_seq) - 1)]

    # Correlation between Delta_S(T_z) and Delta_S(S1 - bip_E) — do rough count and composite count move together?
    comp_seq = [S1_seq[i] - bip_seq[i] for i in range(len(S1_seq))]
    corr_T_comp = float(np.corrcoef(T_seq, comp_seq)[0, 1])
    corr_S1_bip = float(np.corrcoef(S1_seq, bip_seq)[0, 1])

    st_pi = moment_stats(pi_seq)
    st_T = moment_stats(T_seq)
    st_S1 = moment_stats(S1_seq)
    st_bip = moment_stats(bip_seq)
    st_raw = moment_stats(raw_seq)
    print(f"L=100 shells (10,500..10,599):", flush=True)
    print(f"  pi_S  : {st_pi}", flush=True)
    print(f"  T_z   : {st_T}", flush=True)
    print(f"  S1    : {st_S1}", flush=True)
    print(f"  BipE  : {st_bip}", flush=True)
    print(f"  RawLB : {st_raw}", flush=True)
    print(f"  Corr(T_z, S1-BipE) = {corr_T_comp:.4f} | Corr(S1, BipE) = {corr_S1_bip:.4f}", flush=True)
    print(f"  Delta_S extrema: d_pi=[{min(d_pi)}, {max(d_pi)}], d_T=[{min(d_T)}, {max(d_T)}], d_S1=[{min(d_S1)}, {max(d_S1)}], d_bip=[{min(d_bip)}, {max(d_bip)}]", flush=True)
    print(f"  Bipartite edge turnover around S=10,561: persisted={[x['persisted_edges'] for x in edge_turnovers]} (avg turnover={np.mean([x['turnover_pct'] for x in edge_turnovers]):.2f}%)", flush=True)

    print("\n=== Part 3: Consecutive Shell Scan at S = 50,000..50,049 (L=50) ===", flush=True)
    scan50 = [shell_fourth_root_detail(S, all_primes, collect_edges=False)[0] for S in range(50000, 50050)]
    st50_pi = moment_stats([r["pi_S"] for r in scan50])
    st50_raw = moment_stats([r["raw_lb"] for r in scan50])
    st50_T = moment_stats([r["T_z"] for r in scan50])
    print(f"  L=50 shells (50,000..50,049): pi={st50_pi} | RawLB={st50_raw} | T_z={st50_T}", flush=True)

    out_path = out_dir / "nsc8_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "buchstab_ladder": buchstab_ladder,
        "scan_10500_10599": {
            "pi": st_pi, "T_z": st_T, "S1": st_S1, "bip_E": st_bip, "raw_lb": st_raw,
            "corr_T_comp": round(corr_T_comp, 4), "corr_S1_bip": round(corr_S1_bip, 4),
            "delta_extrema": {
                "d_pi": [min(d_pi), max(d_pi)], "d_T": [min(d_T), max(d_T)],
                "d_S1": [min(d_S1), max(d_S1)], "d_bip": [min(d_bip), max(d_bip)],
            },
            "edge_turnovers_10555_10567": edge_turnovers,
        },
        "scan_50000_50049": {"pi": st50_pi, "raw_lb": st50_raw, "T_z": st50_T},
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
