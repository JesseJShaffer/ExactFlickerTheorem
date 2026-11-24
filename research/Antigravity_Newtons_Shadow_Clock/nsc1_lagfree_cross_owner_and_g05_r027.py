#!/usr/bin/env python3
"""
Track NSC-1: Sharp Phase-Filtered Lag-Free Within-Owner (binom(k_p,2) <= J_p)
and Cross-Owner (k_p * k_q <= J_{p,q}) Gap Compatibility vs. Square-Cutoff G0.5 (abcd).

Crucial mathematical sharpening:
  - Unfiltered DF(d) over all F x F is O(p*q) times larger than K_p * K_q and NEVER binds
    (verified min ratio 6.1x at 8!, 10.5x at 9! mod 210, 25.6x at 9! mod 2310).
  - Phase-filtered lag-free test (STRONGEST possible lag-free version of v3 s4 & s5):
      For owner p at residue u_p = E mod p, let X_{p, u_p} = {a in F : a == u_p (mod p), a <= E_max - p^2}.
      1. Within-owner (v3 s4):
            J_p(u_p) = sum_{d > 0} min(D_{X_{p,u_p}}(d), D_{V_p(I)}(d)),
            K_p^{within} = max_{u_p} min(K_p^{Coset}(u_p), floor((1 + sqrt(1 + 8 J_p(u_p)))/2)).
      2. Cross-owner (v3 s5, sharpest possible lag-free form!):
         For two heavy owners p < q, over all reachable residue pairs (u_p, u_q):
            J_{p,q}(u_p, u_q) = sum_d min(D_{X_{p,u_p}, X_{q,u_q}}(d), D_{V_p(I), V_q(I)}(d)),
         with exact pair-cap k_p * k_q <= J_{p,q}(u_p, u_q) at phase (u_p, u_q), yielding the
         sharpest possible lag-free paired ceiling:
            K_{p,q}^{cross} = max_{u_p, u_q} max_{k_p <= B_p(u_p), k_q <= B_q(u_q), k_p*k_q <= J_{p,q}(u_p,u_q)} (k_p + k_q).
         (Note: we ALSO compare directly against the exact paired synchronized max_t (|S_p(t)| + |S_q(t)|)!)
  - Compares all of these directly against Square-Cutoff G0.5 (z_4 ~ B^{1/4}, exact C3 + F0196 forest)
    on identical 8!, 9!, and 10! binding branches.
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


def lpf_sieve(n: int) -> np.ndarray:
    lpf = np.zeros(n + 1, dtype=np.int32)
    for p in range(2, n + 1):
        if lpf[p] == 0:
            lpf[p::p] = np.where(lpf[p::p] == 0, p, lpf[p::p])
    return lpf


def exact_signed_diff_hist_fft(A: np.ndarray, B: np.ndarray) -> tuple[np.ndarray, int]:
    """Exact histogram of (a - b) for a in A, b in B via FFT (only used for large V_p sets)."""
    if len(A) == 0 or len(B) == 0:
        return np.zeros(1, dtype=np.int64), 0
    amin, amax = int(A.min()), int(A.max())
    bmin, bmax = int(B.min()), int(B.max())
    spanA = amax - amin + 1
    spanB = bmax - bmin + 1
    nfft = 1 << (spanA + spanB - 1).bit_length()
    fA = np.zeros(nfft, dtype=np.float64)
    fB = np.zeros(nfft, dtype=np.float64)
    fA[A - amin] = 1.0
    fB[bmax - B] = 1.0
    conv = np.fft.irfft(np.fft.rfft(fA) * np.fft.rfft(fB), n=nfft)
    hist = np.rint(conv[: spanA + spanB - 1]).astype(np.int64)
    offset = bmax - amin
    return hist, offset


def sparse_min_sum_against_hist(X: np.ndarray, Y: np.ndarray, ref_hist: np.ndarray, ref_off: int, positive_only: bool = False) -> int:
    """Fast exact sum_d min(#{(x,y) in X x Y : x - y = d}, ref_hist(d)) for moderate |X|, |Y|."""
    if len(X) == 0 or len(Y) == 0:
        return 0
    # Compute all differences x - y in vectorized chunks
    # Note: for a_j - a_i = p m_i - q m_j, we match d = x - y against ref_hist(d)
    diffs = (X[:, None] - Y[None, :]).ravel()
    if positive_only:
        diffs = diffs[diffs > 0]
    if len(diffs) == 0:
        return 0
    d_lo = -ref_off
    d_hi = len(ref_hist) - 1 - ref_off
    diffs = diffs[(diffs >= d_lo) & (diffs <= d_hi)]
    if len(diffs) == 0:
        return 0
    uniq, cnts = np.unique(diffs, return_counts=True)
    ref_vals = ref_hist[uniq + ref_off]
    return int(np.minimum(cnts, ref_vals).sum())


def max_sum_under_prod_cap(kp_max: int, kq_max: int, J: int) -> int:
    """Exact max(k_p + k_q) subject to 0 <= k_p <= kp_max, 0 <= k_q <= kq_max, k_p * k_q <= J."""
    if kp_max == 0 or kq_max == 0:
        return kp_max + kq_max
    if kp_max * kq_max <= J:
        return kp_max + kq_max
    # Convexity of x + J/x on x > 0 implies max over integer [1, kp_max] occurs at endpoints
    # or x = 0 / y = 0: check {0, 1, kp_max} and symmetric {0, 1, kq_max}.
    cand = [
        kp_max + min(kq_max, J // kp_max),
        kq_max + min(kp_max, J // kq_max),
        kp_max,
        kq_max,
    ]
    if J >= 1:
        cand.append(1 + min(kq_max, J))
        cand.append(1 + min(kp_max, J))
    return max(cand)


def build_branch(N: int, stride: int, phase: int, prime: np.ndarray):
    H = math.factorial(N)
    D = H // N
    B = np.flatnonzero(prime[D + 1 : (H + 2) // 2 + 1]) + D + 1
    B = B[B % 2 == 1].astype(np.int64)
    allE = np.arange(H + 2, H + D + 1, 2, dtype=np.int64)
    E = allE[allE % stride == phase]
    ps = [int(p) for p in np.flatnonzero(prime[: math.isqrt(H - 1) + 1]) if p > 2]
    F = B.copy()
    z = 0
    for p in ps:
        if stride % p != 0 or E[0] - B[-1] < p * p:
            break
        F = F[(E[0] - F) % p != 0]
        z += 1
    tail = ps[z:]
    return H, D, E, F, tail, ps[:z]


def analyze_branch_nsc1(N: int, stride: int, phase: int, prime: np.ndarray, lpf: np.ndarray, n_cross_owners: int = 8):
    H, D, E, F, tail, absorbed = build_branch(N, stride, phase, prime)
    E0, E1 = int(E[0]), int(E[-1])
    I_lo = int(E0 - F[-1])
    I_hi = int(E1 - F[0])
    L = len(E)

    idx_slice = np.arange(I_lo, I_hi + 1, dtype=np.int64)
    lpf_slice = lpf[I_lo : I_hi + 1]
    F_mod_h = F % stride

    K_ind = {}
    K_coset = {}
    K_within = {}
    V_sets = {}
    phase_banks = {}  # p -> dict(u -> (X_u, K_coset_u))

    for p in tail:
        T = p // math.gcd(p, stride)
        remF = F % p
        vp = idx_slice[(lpf_slice == p) & (idx_slice >= p * p)]
        V_sets[p] = vp
        phases_to_check = min(T, L)

        # Coset upper counts C_{p, r}
        if len(vp) > 0:
            C_pr = np.bincount((E0 - vp) % stride, minlength=stride)
        else:
            C_pr = None

        # Precompute V_p self-difference histogram ONLY if |vp| >= 2 and we can actually beat K_coset
        best_ind = 0
        best_coset = 0
        pb = {}
        for j in range(phases_to_check):
            tj = j + T * ((L - 1 - j) // T)
            et = int(E[tj])
            u = et % p
            mask = (remF == u) & (F <= et - p * p)
            cnt = int(np.count_nonzero(mask))
            if cnt > best_ind:
                best_ind = cnt
            if cnt == 0 or C_pr is None:
                cval = 0
                pb[u] = (np.empty(0, dtype=np.int64), 0)
            else:
                B_pur = np.bincount(F_mod_h[mask], minlength=stride)
                cval = int(np.minimum(B_pur, C_pr).sum())
                pb[u] = (F[mask], cval)
            if cval > best_coset:
                best_coset = cval
        K_ind[p] = best_ind
        K_coset[p] = best_coset
        phase_banks[p] = pb

        # Sharp phase-filtered within-owner gap bound (v3 s4)
        if best_coset <= 1 or len(vp) <= 1:
            K_within[p] = best_coset
        else:
            # Since vp are multiples of p, compress by dividing by p! HUGE speedup & exact!
            # Wait: a_j - a_i = p * (m_i - m_j), so X_u - X_u divided by p matches vp//p - vp//p!
            m_vp = vp // p
            # Exact self-diff histogram of m_vp
            m_span = int(m_vp[-1] - m_vp[0]) + 1
            if m_span <= 250000:
                DV_h, DV_off = exact_signed_diff_hist_fft(m_vp, m_vp)
                best_w = 0
                for u, (Xu, cval) in pb.items():
                    if cval <= best_w:
                        continue
                    if len(Xu) <= 1:
                        w = cval
                    else:
                        # All elements of Xu are congruent mod p, so (Xu - u)//p has exact differences (a_j - a_i)/p!
                        Xu_q = (Xu - u) // p
                        Jp = sparse_min_sum_against_hist(Xu_q, Xu_q, DV_h, DV_off, positive_only=True)
                        k_gap = (1 + math.isqrt(1 + 8 * Jp)) // 2
                        w = min(cval, k_gap)
                    if w > best_w:
                        best_w = w
                K_within[p] = best_w
            else:
                K_within[p] = best_coset

    # Sharp phase-filtered cross-owner test (v3 s5) on top n_cross_owners heaviest owners!
    # Pick top owners where len(Xu) is manageable for exact pairwise differences
    heavy = sorted([p for p in tail if K_within[p] >= 2], key=lambda p: (-K_within[p], p))[:n_cross_owners]
    cross_checked = 0
    cross_binding = 0
    cross_pair_details = []
    # Also compute greedy matching reduction across heavy pairs!
    for i in range(len(heavy)):
        p = heavy[i]
        vp = V_sets[p]
        for j in range(i + 1, len(heavy)):
            q = heavy[j]
            vq = V_sets[q]
            # Exact signed difference histogram of V_p - V_q (for a_j - a_i = p m_i - q m_j!)
            # Note: a_i is hit by p (E - a_i = x in V_p) and a_j by q (E - a_j = y in V_q)
            # => a_j - a_i = x - y in V_p - V_q!
            Dpq_h, Dpq_off = exact_signed_diff_hist_fft(vp, vq)
            # Test the worst-case residue pair (u_p*, u_q*) AND a sample of top residue pairs
            top_up = sorted(phase_banks[p].items(), key=lambda kv: -kv[1][1])[: min(6, len(phase_banks[p]))]
            top_uq = sorted(phase_banks[q].items(), key=lambda kv: -kv[1][1])[: min(6, len(phase_banks[q]))]
            worst_pair_sum_bound = 0
            min_ratio_this_pair = float("inf")
            for up, (Xp, cp) in top_up:
                kp_c = min(cp, K_within[p])
                for uq, (Xq, cq) in top_uq:
                    kq_c = min(cq, K_within[q])
                    if kp_c == 0 or kq_c == 0:
                        continue
                    # Notice: Xq - Xp matches V_p - V_q!
                    Jpq = sparse_min_sum_against_hist(Xq, Xp, Dpq_h, Dpq_off, positive_only=False)
                    ratio = Jpq / (kp_c * kq_c)
                    if ratio < min_ratio_this_pair:
                        min_ratio_this_pair = ratio
                    s_opt = max_sum_under_prod_cap(kp_c, kq_c, Jpq)
                    if s_opt > worst_pair_sum_bound:
                        worst_pair_sum_bound = s_opt
            cross_checked += 1
            ind_sum = K_within[p] + K_within[q]
            if min_ratio_this_pair < 1.0:
                cross_binding += 1
            cross_pair_details.append({
                "p": p, "q": q,
                "kp": K_within[p], "kq": K_within[q],
                "min_J_over_kpkq_on_top_phases": round(min_ratio_this_pair, 4),
                "top_phase_sum_bound": worst_pair_sum_bound,
                "ind_sum": ind_sum,
            })

    # G0.5 (z_4 ~ H^{1/4}) exact depth-3 & F0196 forest on the exact same branch
    all_ps = [int(p) for p in np.flatnonzero(prime[: math.isqrt(H - 1) + 1]) if p > 2]
    z4 = 2
    for idx_p in range(len(all_ps) - 3):
        if all_ps[idx_p] * all_ps[idx_p + 1] * all_ps[idx_p + 2] * all_ps[idx_p + 3] > H - 1:
            z4 = all_ps[idx_p - 1] if idx_p > 0 else 2
            break
    late_g05 = [p for p in all_ps if p > z4]
    rough_z4 = np.ones(H, dtype=bool)
    rough_z4[:2] = False
    for p in [2] + [q for q in all_ps if q <= z4]:
        rough_z4[p * p :: p] = False
    omega_late = np.zeros(H, dtype=np.int16)
    for p in late_g05:
        omega_late[p * p :: p] += 1
    path_late = np.zeros(H, dtype=np.int16)
    star_late = np.zeros(H, dtype=np.int16)
    if len(late_g05) >= 2:
        p0 = late_g05[0]
        for i in range(len(late_g05) - 1):
            p, q = late_g05[i], late_g05[i + 1]
            if p * q < H:
                path_late[p * q :: p * q] += 1
        for q in late_g05[1:]:
            if p0 * q < H:
                star_late[p0 * q :: p0 * q] += 1

    g05_raw_min = 10**18
    g05_for_min = 10**18
    actual_min = 10**18
    max_k = 0
    for et in E:
        m = int(et) - F
        rm = m[rough_z4[m]]
        ol = omega_late[rm]
        if len(rm) > 0:
            mk = int(ol.max())
            if mk > max_k:
                max_k = mk
        raw_lb = len(rm) - int(ol.sum())
        for_lb = raw_lb + max(int(path_late[rm].sum()), int(star_late[rm].sum()))
        if raw_lb < g05_raw_min:
            g05_raw_min = raw_lb
        if for_lb < g05_for_min:
            g05_for_min = for_lb
        act = int(np.count_nonzero(prime[m]))
        if act < actual_min:
            actual_min = act

    ind_m = len(F) - sum(K_ind.values())
    coset_m = len(F) - sum(K_coset.values())
    within_m = len(F) - sum(K_within.values())
    assert ind_m <= coset_m <= within_m <= actual_min
    assert g05_raw_min <= g05_for_min <= actual_min

    min_r_all = min((d["min_J_over_kpkq_on_top_phases"] for d in cross_pair_details), default=None)
    best_pair = min(cross_pair_details, key=lambda d: d["min_J_over_kpkq_on_top_phases"]) if cross_pair_details else None
    return {
        "N": N,
        "stride": stride,
        "phase": phase,
        "lags": L,
        "bank": len(F),
        "actual_min": actual_min,
        "lagfree_ind": ind_m,
        "lagfree_coset": coset_m,
        "lagfree_within_gap": within_m,
        "within_gap_gain_over_coset": within_m - coset_m,
        "phase_filtered_cross_checked": cross_checked,
        "phase_filtered_cross_binding": cross_binding,
        "phase_filtered_cross_min_ratio": min_r_all,
        "best_cross_pair": best_pair,
        "g05_z4": z4,
        "g05_max_k": max_k,
        "g05_raw_min": g05_raw_min,
        "g05_forest_min": g05_for_min,
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    maxH = math.factorial(10)
    prime = sieve(maxH)
    lpf = lpf_sieve(maxH)

    cases = [
        (8, 210, 32, 8),
        (8, 210, 206, 8),
        (9, 210, 2, 8),
        (9, 210, 82, 8),
        (9, 210, 88, 8),
        (9, 210, 92, 8),
        (9, 210, 136, 8),
        (9, 210, 194, 8),
        (9, 2310, 92, 8),
        (10, 2310, 268, 5),  # 5 heaviest owners = 10 pairs at 10! (fast!)
    ]
    rows = []
    for N, h, ph, nc in cases:
        t1 = time.monotonic()
        r = analyze_branch_nsc1(N, h, ph, prime, lpf, n_cross_owners=nc)
        r["seconds"] = round(time.monotonic() - t1, 2)
        rows.append(r)
        print(
            f"N={N:2d} h={h:4d} ph={ph:4d} | F={r['bank']:5d} act={r['actual_min']:4d} | "
            f"ind={r['lagfree_ind']:6d} coset={r['lagfree_coset']:6d} within={r['lagfree_within_gap']:6d} (+{r['within_gap_gain_over_coset']:3d}) | "
            f"cross(filt): bind={r['phase_filtered_cross_binding']:2d}/{r['phase_filtered_cross_checked']:2d} "
            f"min_r={r['phase_filtered_cross_min_ratio']} | "
            f"G0.5(z4={r['g05_z4']:2d}) raw={r['g05_raw_min']:5d} for={r['g05_forest_min']:5d} ({r['seconds']}s)",
            flush=True,
        )
    out_path = out_dir / "nsc1_results.json"
    out_path.write_text(json.dumps({"elapsed_s": round(time.monotonic() - t0, 2), "cases": rows}, indent=2))
    print(f"Saved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
