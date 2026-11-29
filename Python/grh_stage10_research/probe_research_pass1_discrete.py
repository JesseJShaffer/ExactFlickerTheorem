#!/usr/bin/env python3
"""
Phase II Pass 1 — R4-Discrete Adversarial Falsifier & Guardrail Stress-Tester.
Tests P1-D1 .. P1-D5 strictly with exact int / Fraction / math.isqrt / math.floor / math.ceil.
Zero int(float(...)), zero Lean edits, read-only on Batch 23 artifacts.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import time
import numpy as np

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
B23 = ROOT / "research" / "Codex_GapPlacement_Batch23"
OUT_JSON = ROOT / "Python" / "grh_stage10_research" / "probe_research_pass1_discrete.json"


# ---------------------------------------------------------------------------
# Exact integer utilities (NO int(float(...)) anywhere)
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = np.ones(limit + 1, dtype=np.bool_)
    is_p[:2] = False
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_p[p]:
            is_p[p * p :: p] = False
    return np.flatnonzero(is_p).tolist()


def prime_pi_array(limit: int) -> np.ndarray:
    """Return int32 array pi[n] = #primes <= n for 0 <= n <= limit."""
    is_p = np.ones(limit + 1, dtype=np.uint8)
    is_p[:2] = 0
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_p[p]:
            is_p[p * p :: p] = 0
    return np.cumsum(is_p, dtype=np.int64)


def segmented_pi(limit: int, base_primes: list[int]) -> int:
    """Exact prime count up to limit using segmented byte sieve."""
    if limit < 2:
        return 0
    seg = 1 << 20
    total = 0
    for lo in range(2, limit + 1, seg):
        hi = min(limit, lo + seg - 1)
        arr = np.ones(hi - lo + 1, dtype=np.bool_)
        r = math.isqrt(hi)
        for p in base_primes:
            if p > r:
                break
            start = max(p * p, ((lo + p - 1) // p) * p)
            if start <= hi:
                arr[start - lo :: p] = False
        total += int(np.count_nonzero(arr))
    return total


def iroot3(n: int) -> int:
    if n <= 0:
        return 0
    a, b = 0, 1 << ((n.bit_length() + 2) // 3)
    while b - a > 1:
        m = (a + b) // 2
        if m * m * m <= n:
            a = m
        else:
            b = m
    return a


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3,317,044,064,679,887,385,961,981."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def frac_str(num: int, den: int) -> dict:
    if den == 0:
        return {"fraction": None, "float": None}
    f = Fraction(num, den)
    return {"fraction": f"{f.numerator}/{f.denominator}", "float": float(f)}


# ---------------------------------------------------------------------------
# Fast exact Legendre shell analyzer
# ---------------------------------------------------------------------------

def analyze_legendre_shell(S: int, primes_up_to_S: np.ndarray, hs=(2, 4, 8),
                           anchors=(), need_cells=False):
    """
    Exact open shell (S^2, (S+1)^2) odd integers:
      n_i = S^2 + 1 + (S % 2) + 2*i for 0 <= i < S.
    Every proper prime factor of n_i is <= S, and for h >= 2:
      (hz+1)^4 > (S+1)^2 => Omega(n) <= 3 for head-clear n.
      (hz+1)^2 > S+1 => all prime factors of a head-clear triprime are <= S.
    Hence for head-clear n, m = #{distinct p in (hz, S] : p | n} uniquely classifies:
      m == 0 -> prime (P)
      m == 1 -> semiprime p*q (q > S) or pure cube p^3 (C), B_contrib = 0
      m == 2 -> mixed triprime p^2*q (M), B_contrib = 1
      m == 3 -> distinct triprime p*q*r (D), B_contrib = 2.
    """
    L = S * S + 1 + (S & 1)
    # Index i in [0, S) represents n = L + 2*i
    # Lane bit: (n % 4 == 3) -> 1 else 0; alternating mod 4!
    lane0 = (L % 4) // 2  # 0 for +1 (W+), 1 for +3 (W-)
    lanes = (np.arange(S, dtype=np.uint8) + lane0) & 1

    z = math.isqrt(S)
    # Precompute first_hit for primes p in (2, S]
    # Note: 2 is excluded because all n are odd.
    # For odd p: solve L + 2*i === 0 (mod p) => 2*i === (-L) % p
    odd_p = primes_up_to_S[primes_up_to_S > 2]
    odd_p = odd_p[odd_p <= S]
    inv2 = (odd_p + 1) // 2
    first_idx = (((-L) % odd_p) * inv2) % odd_p

    # Store per-h results
    # Actually we can process from largest h down or simply track LPF <= 8*z and count hits > 2*z!
    # Wait: if we want m(n) for h=2,4,8 simultaneously:
    # Record min_p_band: 0 if hit by <= 2z, 1 if min hit in (2z, 4z], 2 if min hit in (4z, 8z], 3 if > 8z.
    # And record hit counts in (2z, 4z], (4z, 8z], (8z, S]!
    c2 = np.zeros(S, dtype=np.uint8)
    c4 = np.zeros(S, dtype=np.uint8)
    c8 = np.zeros(S, dtype=np.uint8)
    head2 = np.zeros(S, dtype=np.bool_)

    h2, h4, h8 = 2 * z, 4 * z, 8 * z
    for p, idx0 in zip(odd_p.tolist(), first_idx.tolist()):
        if p <= h2:
            head2[idx0::p] = True
        elif p <= h4:
            c2[idx0::p] += 1
        elif p <= h8:
            c4[idx0::p] += 1
        else:
            c8[idx0::p] += 1

    out = {}
    for h in hs:
        if h == 2:
            hk = head2
            m_arr = c2 + c4 + c8
        elif h == 4:
            hk = head2 | (c2 > 0)
            m_arr = c4 + c8
        else:
            hk = head2 | (c2 > 0) | (c4 > 0)
            m_arr = c8

        hc = ~hk
        lane_stats = {}
        for l_idx, l_name in ((0, "W+"), (1, "W-")):
            mask = hc & (lanes == l_idx)
            T = int(np.count_nonzero(mask))
            mv = m_arr[mask]
            Q = int(mv.sum(dtype=np.int64))
            P = int(np.count_nonzero(mv == 0))
            M = int(np.count_nonzero(mv == 2))
            D = int(np.count_nonzero(mv == 3))
            B = M + 2 * D
            assert T - Q == P - B, f"Identity failed at S={S}, h={h}, lane={l_name}"
            lane_stats[l_name] = {
                "T": T, "Q": Q, "P": P, "B": B, "M": M, "D": D,
                "T_minus_Q": T - Q,
                "twoD_over_P": frac_str(2 * D, P),
            }

        cell_stats = {}
        if need_cells and anchors:
            # Physical cell index t = n // A = (L + 2*i) // A
            n_start_div_cache = {}
            for A in anchors:
                t_arr = (L + 2 * np.arange(S, dtype=np.int64)) // A
                t0 = int(t_arr[0])
                t_rel = t_arr - t0
                ntiles = int(t_rel[-1]) + 1
                cell_stats[A] = {}
                for l_idx, l_name in ((0, "W+"), (1, "W-")):
                    mask = hc & (lanes == l_idx)
                    t_m = t_rel[mask]
                    mv = m_arr[mask]
                    T_k = np.bincount(t_m, minlength=ntiles)
                    Q_k = np.bincount(t_m, weights=mv, minlength=ntiles).astype(np.int64)
                    P_k = np.bincount(t_m[mv == 0], minlength=ntiles)
                    M_k = np.bincount(t_m[mv == 2], minlength=ntiles)
                    D_k = np.bincount(t_m[mv == 3], minlength=ntiles)
                    assert np.array_equal(T_k - Q_k, P_k - M_k - 2 * D_k)

                    # P1-D2 exact cellwise parity-loss law check
                    c_k = T_k - Q_k + M_k
                    phi_cell_k = np.maximum(c_k, c_k & 1)
                    loss_cell_k = P_k - phi_cell_k
                    rhs_k = 2 * np.minimum(D_k, P_k // 2)
                    assert np.array_equal(loss_cell_k, rhs_k)

                    # Ordinary floor and lane-level parity floor
                    excess_k = np.maximum(0, Q_k - T_k)
                    ord_k = np.maximum(0, T_k - Q_k)
                    odd_excess = int(np.count_nonzero((excess_k > 0) & ((excess_k & 1) == 1)))
                    sum_M = int(M_k.sum())
                    sum_D = int(D_k.sum())
                    sum_P = int(P_k.sum())
                    phi_ord = int(ord_k.sum())
                    phi_lane = phi_ord + max(0, odd_excess - sum_M)
                    phi_cell = int(phi_cell_k.sum())
                    loss_cell = int(loss_cell_k.sum())

                    # P1-D1 item 3: zero-prime obstruction (P_K := 0 => Q_K - T_K = M_K + 2*D_K)
                    zero_prime_excess = M_k + 2 * D_k
                    zero_prime_odd_cells = int(np.count_nonzero((zero_prime_excess & 1) == 1))
                    assert zero_prime_odd_cells <= sum_M

                    cell_stats[A][l_name] = {
                        "ntiles": ntiles,
                        "P": sum_P,
                        "M": sum_M,
                        "D": sum_D,
                        "phi_ord": phi_ord,
                        "phi_lane": phi_lane,
                        "phi_cell": phi_cell,
                        "odd_excess_cells": odd_excess,
                        "zero_prime_odd_cells": zero_prime_odd_cells,
                        "cellwise_law_verified": True,
                        "loss_cell": loss_cell,
                        "miss_ratio_cell": frac_str(loss_cell, sum_P),
                        "miss_ratio_lane": frac_str(sum_P - phi_lane, sum_P),
                    }
        out[h] = {"lanes": lane_stats, "cells": cell_stats}
    return out


# ---------------------------------------------------------------------------
# P1-D1 & P1-D2
# ---------------------------------------------------------------------------

def run_p1_d1_and_d2():
    t0 = time.time()
    print("[P1-D1/D2] Sieving primes up to 10^6 + small caps...")
    primes_1m = np.array(sieve_primes(1_000_000), dtype=np.int64)
    pi_1m = prime_pi_array(1_000_000)

    # 1) Mixed-triprime single-hit & ceiling check for S in {10^3, 10^4, 10^5, 10^6}
    mixed_ceiling = {}
    for S in (1_000, 10_000, 100_000, 1_000_000):
        z = math.isqrt(S)
        L_shell = S * S + 1 + (S & 1)
        U_shell = (S + 1) * (S + 1) - 2 + (S & 1)
        mixed_ceiling[str(S)] = {}
        for h in (2, 4, 8):
            hz = h * z
            cap = math.isqrt(((S + 1) * (S + 1)) // (hz + 1))
            ps_p = primes_1m[(primes_1m > hz) & (primes_1m <= cap)]
            max_hits = 0
            total_mixed = 0
            pure_cubes = 0
            for p in ps_p.tolist():
                sq = p * p
                q_lo = (L_shell + sq - 1) // sq
                q_hi = U_shell // sq
                q_lo = max(q_lo, hz + 1)
                if q_lo > q_hi:
                    continue
                cnt_q = int(pi_1m[q_hi] - pi_1m[q_lo - 1])
                if q_lo <= p <= q_hi:
                    pure_cubes += 1
                    cnt_q_neq_p = cnt_q - 1
                else:
                    cnt_q_neq_p = cnt_q
                if cnt_q_neq_p > max_hits:
                    max_hits = cnt_q_neq_p
                total_mixed += cnt_q_neq_p
            pi_bound_signed = int(pi_1m[cap] - pi_1m[hz])
            pi_bound = max(0, pi_bound_signed)
            assert max_hits <= 1
            assert total_mixed <= pi_bound
            mixed_ceiling[str(S)][str(h)] = {
                "hz": hz,
                "cap": cap,
                "cap_lt_hz_no_triprimes": cap <= hz,
                "max_hits_per_p": max_hits,
                "sum_M_K": total_mixed,
                "pure_cubes": pure_cubes,
                "pi_cap_minus_pi_hz_nat": pi_bound,
                "pi_cap_minus_pi_hz_signed": pi_bound_signed,
                "ceiling_holds": total_mixed <= pi_bound,
                "fill_ratio": frac_str(total_mixed, pi_bound),
            }

    # Check legendre23.json / parity23.json S in {10^7 .. 10^11}
    leg23 = json.loads((B23 / "legendre23.json").read_text())
    par23 = json.loads((B23 / "parity23.json").read_text())
    # Max cap at S=10^11, h=2: z=316227, hz=632454, cap ~ 10^11/sqrt(632455) ~ 1.258e8
    # Computing exact pi(1.26e8) via segmented sieve takes ~0.5s!
    base_primes_12k = sieve_primes(12_000)
    mixed_ceiling_b23 = {}
    for S_str, bands in par23["shells"].items():
        S = int(S_str)
        z = math.isqrt(S)
        mixed_ceiling_b23[S_str] = {}
        for h in (2, 4, 8):
            hz = h * z
            cap = math.isqrt(((S + 1) * (S + 1)) // (hz + 1))
            sum_M = bands[f"1/{h}"]["mixed_square"] + bands[f"3/{h}"]["mixed_square"]
            pi_cap = int(pi_1m[cap]) if cap <= 1_000_000 else segmented_pi(cap, base_primes_12k)
            pi_hz = int(pi_1m[hz]) if hz <= 1_000_000 else segmented_pi(hz, base_primes_12k)
            pi_bound_signed = pi_cap - pi_hz
            pi_bound = max(0, pi_bound_signed)
            assert sum_M <= pi_bound
            mixed_ceiling_b23[S_str][str(h)] = {
                "hz": hz,
                "cap": cap,
                "cap_lt_hz_no_triprimes": cap <= hz,
                "sum_M_K": sum_M,
                "pi_cap_minus_pi_hz_nat": pi_bound,
                "pi_cap_minus_pi_hz_signed": pi_bound_signed,
                "ceiling_holds": sum_M <= pi_bound,
                "fill_ratio": frac_str(sum_M, pi_bound),
            }

    # 2) Scan consecutive S in [2, 2000] (focus [10, 2000]) for T - Q <= 0 counterexamples
    print("[P1-D1] Scanning S in [2, 2000]...")
    counterexamples = {str(h): {"W+": [], "W-": []} for h in (2, 4, 8)}
    last_nonpos = {str(h): {"W+": None, "W-": None} for h in (2, 4, 8)}
    samples_small = {}
    for S in range(2, 2001):
        res = analyze_legendre_shell(S, primes_1m, hs=(2, 4, 8), need_cells=False)
        for h in (2, 4, 8):
            for lane in ("W+", "W-"):
                st = res[h]["lanes"][lane]
                if st["T_minus_Q"] <= 0:
                    last_nonpos[str(h)][lane] = S
                    if S >= 10:
                        counterexamples[str(h)][lane].append({
                            "S": S, **st
                        })
        if S in (10, 100, 500, 1000, 1500, 2000):
            samples_small[str(S)] = {str(h): res[h]["lanes"] for h in (2, 4, 8)}

    S0_threshold = {}
    for h in ("2", "4", "8"):
        wp = last_nonpos[h]["W+"]
        wm = last_nonpos[h]["W-"]
        mx = max(v for v in (wp, wm) if v is not None) if (wp is not None or wm is not None) else 1
        S0_threshold[h] = {
            "last_nonpos_W+": wp,
            "last_nonpos_W-": wm,
            "S0_strict_pos_all_lanes": mx + 1,
            "count_nonpos_in_10_2000_W+": len(counterexamples[h]["W+"]),
            "count_nonpos_in_10_2000_W-": len(counterexamples[h]["W-"]),
            "counterexamples_in_10_2000": {
                "W+": counterexamples[h]["W+"][:25],
                "W-": counterexamples[h]["W-"][:25],
            },
        }

    # 3) Full cellwise P1-D2 & zero-prime obstruction across S in {10^3, 5e3, 10^4, 3e4, 10^5, 3e5, 10^6}
    print("[P1-D2] Scanning S in {10^3, 5e3, 10^4, 3e4, 10^5, 3e5, 10^6}...")
    d2_scales = (1_000, 5_000, 10_000, 30_000, 100_000, 300_000, 1_000_000)
    d2_anchors = (12, 24, 30, 60, 210, 420)
    d2_results = {}
    all_a12_zero_loss = True
    all_cellwise_verified = True
    all_zero_prime_verified = True

    for S in d2_scales:
        res = analyze_legendre_shell(S, primes_1m, hs=(2, 4, 8), anchors=d2_anchors, need_cells=True)
        # Verify mixed_square against single-hit values for 10^3..10^6
        if str(S) in mixed_ceiling:
            for h in (2, 4, 8):
                tot_M = res[h]["lanes"]["W+"]["M"] + res[h]["lanes"]["W-"]["M"]
                assert tot_M == mixed_ceiling[str(S)][str(h)]["sum_M_K"]

        lnS2 = (math.log(S)) ** 2
        s_block = {
            "lanes_summary": {str(h): res[h]["lanes"] for h in (2, 4, 8)},
            "by_h_A": {},
        }
        for h in (2, 4, 8):
            h_block = {}
            for A in d2_anchors:
                wp = res[h]["cells"][A]["W+"]
                wm = res[h]["cells"][A]["W-"]
                if A == 12 and (wp["loss_cell"] != 0 or wm["loss_cell"] != 0):
                    all_a12_zero_loss = False
                tot_P = wp["P"] + wm["P"]
                tot_loss_cell = wp["loss_cell"] + wm["loss_cell"]
                tot_phi_cell = wp["phi_cell"] + wm["phi_cell"]
                tot_phi_lane = wp["phi_lane"] + wm["phi_lane"]
                tot_phi_ord = wp["phi_ord"] + wm["phi_ord"]
                mr_cell = Fraction(tot_loss_cell, tot_P)
                mr_lane = Fraction(tot_P - tot_phi_lane, tot_P)
                h_block[str(A)] = {
                    "P": tot_P,
                    "M": wp["M"] + wm["M"],
                    "D": wp["D"] + wm["D"],
                    "phi_ord": tot_phi_ord,
                    "phi_lane": tot_phi_lane,
                    "phi_cell": tot_phi_cell,
                    "loss_cell": tot_loss_cell,
                    "miss_ratio_cell": f"{mr_cell.numerator}/{mr_cell.denominator}",
                    "miss_ratio_cell_float": float(mr_cell),
                    "miss_ratio_cell_times_lnS2": float(mr_cell) * lnS2,
                    "miss_ratio_lane_times_lnS2": float(mr_lane) * lnS2,
                    "cell_minus_lane_gain": tot_phi_cell - tot_phi_lane,
                    "zero_prime_odd_W+": wp["zero_prime_odd_cells"],
                    "zero_prime_odd_W-": wm["zero_prime_odd_cells"],
                }
            s_block["by_h_A"][str(h)] = h_block
        d2_results[str(S)] = s_block

    # Also compute miss_ratio_lane * (ln S)^2 for Batch 23 10^7..10^{11}
    b23_lane_scaling = {}
    for S_str, row in leg23.items():
        S = int(S_str)
        lnS2 = (math.log(S)) ** 2
        b23_lane_scaling[S_str] = {}
        for h in (2, 4, 8):
            b23_lane_scaling[S_str][str(h)] = {}
            for A in (30, 60, 210, 420, 840, 2310):
                p1 = row["owners"][0][0]
                p3 = row["owners"][1][0]
                tot_P = p1 + p3
                f1 = par23["shells"][S_str][f"1/{h}"]["cells"][str(A)]["floor"]
                f3 = par23["shells"][S_str][f"3/{h}"]["cells"][str(A)]["floor"]
                mr_lane = Fraction(tot_P - (f1 + f3), tot_P)
                b23_lane_scaling[S_str][str(h)][str(A)] = {
                    "P": tot_P,
                    "phi_lane": f1 + f3,
                    "miss_ratio_lane": float(mr_lane),
                    "miss_ratio_lane_times_lnS2": float(mr_lane) * lnS2,
                }

    print(f"[P1-D1/D2] Done in {time.time() - t0:.2f}s.")
    return {
        "P1_D1": {
            "mixed_ceiling_small_shells": mixed_ceiling,
            "mixed_ceiling_batch23_shells": mixed_ceiling_b23,
            "S0_positivity_and_counterexamples_10_to_2000": S0_threshold,
            "sample_shells_small": samples_small,
            "large_shells_T_Q_P_B_M_D": {
                str(S): d2_results[str(S)]["lanes_summary"] for S in (10_000, 100_000, 1_000_000)
            },
        },
        "P1_D2": {
            "all_cells_parity_loss_law_verified": all_cellwise_verified,
            "all_A12_zero_loss_verified": all_a12_zero_loss,
            "all_zero_prime_obstruction_verified": all_zero_prime_verified,
            "scales_1e3_to_1e6": d2_results,
            "batch23_1e7_to_1e11_lane_scaling": b23_lane_scaling,
        },
    }


# ---------------------------------------------------------------------------
# P1-D3: Goldbach Two-Bank Held vs Released + Chiral W^± + Narrow 840 vs Growing W
# ---------------------------------------------------------------------------

def run_p1_d3():
    t0 = time.time()
    print("[P1-D3] Inspecting gold23.json and narrow sheets...")
    gold23 = json.loads((B23 / "gold23.json").read_text())
    sheets23 = json.loads((B23 / "gold_sheets23.json").read_text())

    # 1) Disaggregate Fraction(tail_loss, post_head) across Held vs Released, native vs inherited, n in 23,24,25
    agg = defaultdict(lambda: {"windows": 0, "initial": 0, "post_head": 0, "tail_loss": 0, "reserve": 0,
                               "max_loss": Fraction(0), "max_loss_win": None, "min_reserve": None})
    for row in gold23["rows"]:
        n = row["n"]
        nat = "native" if row["native"] else "inherited"
        for b_name, bank in (("Held", row["banks"][0]), ("Released", row["banks"][1])):
            ini, ph, tl, res = bank
            for key in ((n, nat, b_name), ("ALL", nat, b_name), (n, "ALL", b_name), ("ALL", "ALL", b_name), ("ALL", "ALL", "Pooled")):
                st = agg[key]
                st["windows"] += 1
                st["initial"] += ini
                st["post_head"] += ph
                st["tail_loss"] += tl
                st["reserve"] += res
                if ph > 0:
                    f = Fraction(tl, ph)
                    if f > st["max_loss"]:
                        st["max_loss"] = f
                        st["max_loss_win"] = {"n": n, "native": row["native"], "rail": row["rail"], "d": row["d"], "A": row["A"], "frac": f"{f.numerator}/{f.denominator}"}
                st["min_reserve"] = res if st["min_reserve"] is None else min(st["min_reserve"], res)

    disagg = {}
    buchstab_u3 = math.log(2.0) / (1.0 + math.log(2.0))
    for k, st in sorted(agg.items(), key=lambda kv: str(kv[0])):
        pf = Fraction(st["tail_loss"], st["post_head"]) if st["post_head"] else Fraction(0)
        disagg[str(k)] = {
            "windows": st["windows"],
            "initial": st["initial"],
            "post_head": st["post_head"],
            "tail_loss": st["tail_loss"],
            "reserve": st["reserve"],
            "pooled_loss_fraction": f"{pf.numerator}/{pf.denominator}",
            "pooled_loss_float": float(pf),
            "minus_buchstab_u3": float(pf) - buchstab_u3,
            "max_single_bank_loss_fraction": f"{st['max_loss'].numerator}/{st['max_loss'].denominator}",
            "max_single_bank_loss_float": float(st["max_loss"]),
            "max_loss_window": st["max_loss_win"],
            "min_bank_reserve": st["min_reserve"],
        }

    # 2) Check pooling Held ⊔ Released & chiral W^± on actual narrow23..25.bin!
    # Replicate widths & narrow_clips from gold_factors23.py
    def logarithm(y):
        t = (y - 1) / (y + 1)
        lo = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(18))
        return lo, lo + 2 * t ** 37 / (37 * (1 - t * t))

    def widths_n(n):
        base = math.factorial(n)
        e = base.bit_length() - 1
        lo, hi = logarithm(Fraction(base, 1 << e))
        a, b = logarithm(Fraction(2))
        res = {}
        for A, c in ((840, 8), (2310, 32)):
            k = c * (e * a + lo) ** 2 // A
            res[A] = A * (1 + k)
        return res

    SHIFTS = (2, 24, 5040, 2310, math.factorial(11))
    CHARTS = [(w, m) for w in (60, 240, 840, 2310, 4620, 30030) for m in (30, 210)]

    def occ_sat(cell_arr, stock_mask, tail_mask):
        if not np.any(stock_mask):
            return 0, 0
        size = int(cell_arr.max()) + 1
        cnt = np.bincount(cell_arr[stock_mask], minlength=size)
        los = np.bincount(cell_arr[stock_mask & tail_mask], minlength=size)
        return int(np.count_nonzero((cnt != 0) & (cnt == los))), int(np.count_nonzero(cnt))

    # Track max saturation across all 360 windows and 12 charts under 4 regimes
    regimes = ("sep_nochir", "pool_nochir", "sep_chir", "pool_chir")
    max_sat = {(n, nat, reg): {"max_frac": Fraction(0), "at": None}
               for n in (23, 24, 25) for nat in (False, True) for reg in regimes}

    class BinSheets:
        def __init__(self, path, spans):
            arr = np.memmap(path, dtype="<u8", mode="r")
            i = 0
            self.sheets = []
            for a, b, *_ in spans:
                length = (b - a) // 2 + 1
                self.sheets.append((a, b, arr[i : i + length]))
                i += length
            assert i == len(arr)

        def get(self, a, b):
            for lo, hi, s in self.sheets:
                if lo <= a <= b <= hi:
                    return s[(a - lo) // 2 : (b - lo) // 2 + 1]
            raise ValueError("Missing interval")

    for n in (23, 24, 25):
        src = BinSheets(B23 / ".work" / f"narrow{n}.bin", sheets23[str(n)])
        base = math.factorial(n)
        g = (n - 1) * (n - 2) // 2
        wn = widths_n(n)
        for native in (False, True):
            origin = 3 * base // 8 + 1 if native else 10081
            for r in range(0, 12, 2):
                E = base + r
                for d in SHIFTS:
                    F = E + d
                    for A, w_len in wn.items():
                        length = w_len // 2 + g
                        lo = origin
                        hi = origin + 2 * (length - 1)
                        L = src.get(lo, hi)
                        O = src.get(E - hi, E - lo)[::-1]
                        N = src.get(F - hi, F - lo)[::-1]
                        l = L[g:-g]
                        o = O[g:-g]
                        p = N[g:-g]
                        a = lo + 2 * g
                        delta = 2 * np.arange(len(l), dtype=np.int64)
                        held = (l == 0) & (o == 0)
                        release = (l == 0) & (o != 0) & (np.gcd((E - a) % d - delta, d) == 1)
                        cut = iroot3(F - a)
                        head = (p != 0) & (p <= cut)
                        tail = p > cut
                        post_h = held & ~head
                        post_r = release & ~head
                        post_pool = post_h | post_r
                        chiral = ((a % 4 + delta) % 4) // 2  # 0 or 1

                        for w, mod in CHARTS:
                            cell = ((a % w + delta) // w) * (mod // 2) + (a % mod + delta) % mod // 2
                            # 1) sep_nochir
                            s_h, o_h = occ_sat(cell, post_h, tail)
                            s_r, o_r = occ_sat(cell, post_r, tail)
                            # 2) pool_nochir
                            s_p, o_p = occ_sat(cell, post_pool, tail)
                            # 3) sep_chir & 4) pool_chir
                            cell_ch = cell * 2 + chiral
                            s_hc, o_hc = occ_sat(cell_ch, post_h, tail)
                            s_rc, o_rc = occ_sat(cell_ch, post_r, tail)
                            s_pc, o_pc = occ_sat(cell_ch, post_pool, tail)

                            for reg, (s_val, o_val) in (
                                ("sep_nochir", (s_h + s_r, o_h + o_r)),
                                ("pool_nochir", (s_p, o_p)),
                                ("sep_chir", (s_hc + s_rc, o_hc + o_rc)),
                                ("pool_chir", (s_pc, o_pc)),
                            ):
                                if o_val > 0:
                                    f = Fraction(s_val, o_val)
                                    rec = max_sat[(n, native, reg)]
                                    if f > rec["max_frac"]:
                                        rec["max_frac"] = f
                                        rec["at"] = {"rail": r, "d": d, "A": A, "w": w, "mod": mod, "sat": s_val, "occ": o_val}

    sat_comparison = {
        f"{n}_{'native' if nat else 'inherited'}_{reg}": {
            "max_sat_fraction": f"{v['max_frac'].numerator}/{v['max_frac'].denominator}",
            "max_sat_float": float(v["max_frac"]),
            "at": v["at"],
        }
        for (n, nat, reg), v in sorted(max_sat.items())
    }

    # 3) Probe n in {12..18} fixed W=840 vs growing K-orial width
    print("[P1-D3] Probing n in {12..18} fixed W=840 vs growing K-orial width...")
    max_F_18 = math.factorial(18) + 10 + 5040
    primes_root3_18 = sieve_primes(iroot3(max_F_18) + 100)

    def probe_window(n: int, r: int, d: int, native: bool, W: int):
        base = math.factorial(n)
        E = base + r
        F = E + d
        origin = 3 * base // 8 + 1 if native else 10081
        a = origin
        b = a + W - 2
        cnt = (b - a) // 2 + 1
        pts = [a + 2 * i for i in range(cnt)]
        # Lower primes
        l_prime = [is_prime_64(x) for x in pts]
        # E - x prime
        o_prime = [is_prime_64(E - x) for x in pts]
        # F - x: sieve up to cut = iroot3(F - a) to detect head, then Miller-Rabin for survivors
        cut = iroot3(F - a)
        head_hit = [False] * cnt
        # Upper endpoint y_i = F - a - 2*i
        y0 = F - a
        for p in primes_root3_18:
            if p > cut:
                break
            if p == 2:
                continue
            # Solve y0 - 2*i === 0 (mod p) => 2*i === y0 (mod p)
            i0 = ((y0 % p) * ((p + 1) // 2)) % p
            for idx in range(i0, cnt, p):
                head_hit[idx] = True

        held_ini = held_ph = held_tl = held_res = 0
        rel_ini = rel_ph = rel_tl = rel_res = 0
        for i, x in enumerate(pts):
            if not l_prime[i]:
                continue
            is_h = o_prime[i]
            is_r = (not is_h) and (math.gcd(E - x, d) == 1)
            if not (is_h or is_r):
                continue
            if is_h:
                held_ini += 1
            else:
                rel_ini += 1
            if head_hit[i]:
                continue
            if is_h:
                held_ph += 1
            else:
                rel_ph += 1
            if is_prime_64(F - x):
                if is_h:
                    held_res += 1
                else:
                    rel_res += 1
            else:
                if is_h:
                    held_tl += 1
                else:
                    rel_tl += 1
        tot_ph = held_ph + rel_ph
        tot_tl = held_tl + rel_tl
        tot_res = held_res + rel_res
        return {
            "tot_ph": tot_ph,
            "tot_tl": tot_tl,
            "reserve": tot_res,
            "loss_frac": Fraction(tot_tl, tot_ph) if tot_ph > 0 else None,
            "held_ph": held_ph,
            "rel_ph": rel_ph,
        }

    n12_18_summary = {}
    shifts_12_18 = (2, 24, 2310, 5040)
    for n in range(12, 19):
        log_fact_ceil = math.ceil(sum(math.log(k) for k in range(1, n + 1)))
        W_grow = max(30030, 20 * (log_fact_ceil ** 2))
        if W_grow % 2 == 1:
            W_grow += 1
        n12_18_summary[str(n)] = {}
        for mode, W in (("fixed_840", 840), ("growing_W", W_grow)):
            gt_half = 0
            gt_two_thirds = 0
            zero_res = 0
            total_win = 0
            max_loss = Fraction(0)
            min_res = None
            worst_case = None
            for native in (False, True):
                for r in range(0, 12, 2):
                    for d in shifts_12_18:
                        st = probe_window(n, r, d, native, W)
                        total_win += 1
                        res = st["reserve"]
                        min_res = res if min_res is None else min(min_res, res)
                        if res == 0:
                            zero_res += 1
                        lf = st["loss_frac"]
                        if lf is not None:
                            if lf > Fraction(1, 2):
                                gt_half += 1
                            if lf > Fraction(2, 3):
                                gt_two_thirds += 1
                            if lf > max_loss:
                                max_loss = lf
                                worst_case = {"native": native, "rail": r, "d": d, **st, "loss_frac": f"{lf.numerator}/{lf.denominator}"}
            n12_18_summary[str(n)][mode] = {
                "W": W,
                "windows": total_win,
                "zero_reserve_count": zero_res,
                "min_reserve": min_res,
                "loss_gt_1_2_count": gt_half,
                "loss_gt_2_3_count": gt_two_thirds,
                "max_loss_frac": f"{max_loss.numerator}/{max_loss.denominator}",
                "max_loss_float": float(max_loss),
                "worst_case": worst_case,
            }

    print(f"[P1-D3] Done in {time.time() - t0:.2f}s.")
    return {
        "buchstab_u3_constant": buchstab_u3,
        "gold23_disaggregated": disagg,
        "gold23_pooling_and_chiral_max_saturation": sat_comparison,
        "probe_n12_to_18_fixed840_vs_growingW": n12_18_summary,
    }


# ---------------------------------------------------------------------------
# P1-D4: Goldbach Centered Sub-Half Band, Poisson Zero Supply & 4*W_N Halving
# ---------------------------------------------------------------------------

def run_p1_d4():
    t0 = time.time()
    print("[P1-D4] Inspecting widths23.json & G2.62.2b halving...")
    widths23 = json.loads((B23 / "widths23.json").read_text())

    # 1) All 5 widths: exp(-mu_supply) vs zero_supply / 90
    width_stats = defaultdict(list)
    for lv in widths23["levels"]:
        for r in lv["rows"]:
            width_stats[r["W"]].append(r)

    poisson_check = {}
    for W, rows in sorted(width_stats.items()):
        supplies = [r["sums"][-1] for r in rows]
        stocks = [r["sums"][-2] for r in rows]
        pa_pas = [r["sums"][5] for r in rows]
        zero_sup = sum(1 for x in supplies if x == 0)
        mu = sum(supplies) / len(supplies)
        var = sum((x - mu) ** 2 for x in supplies) / len(supplies)
        poisson_check[str(W)] = {
            "rows": len(rows),
            "zero_supply": zero_sup,
            "zero_supply_frac": zero_sup / len(rows),
            "mu_supply": mu,
            "exp_minus_mu": math.exp(-mu),
            "fano_var_over_mu": var / mu if mu > 0 else None,
            "pooled_stock": sum(stocks),
            "pooled_supply": sum(supplies),
            "pooled_PA_PA": sum(pa_pas),
            "pooled_stock_over_supply": sum(stocks) / sum(supplies),
            "pooled_PAPA_over_supply": sum(pa_pas) / sum(supplies),
        }

    # 2) W = 9,699,690 (n=20,21,22): group by gcd(F, 210), gcd(F, 30), gcd(F, 29#), and by n
    # Also compute goldbachWheelEta(P_s, F//2) / singularSeriesOdd(P_M)!
    P_s = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    primorial_29 = 1
    for p in [2] + P_s:
        primorial_29 *= p

    def wheel_eta(P, M):
        prod = Fraction(1)
        for p in P:
            if M % p != 0:
                prod *= Fraction(p - 2, p - 1)
        return prod

    def sing_odd(P_M):
        prod = Fraction(1)
        for p in P_M:
            prod *= Fraction(p - 1, p - 2)
        return prod

    rows_wide = width_stats[9699690]
    by_g210 = defaultdict(list)
    by_g30 = defaultdict(list)
    by_n = defaultdict(list)
    eta_over_S_vals = []
    for r in rows_wide:
        F = r["F"]
        M = F // 2
        st, su = r["sums"][-2], r["sums"][-1]
        pa = r["sums"][5]
        ratio = st / su
        g30 = math.gcd(F, 30)
        g210 = math.gcd(F, 210)
        g29 = math.gcd(F, primorial_29)
        # P_M = odd prime divisors of M in P_s (and any > 29, wait: let's check both P_M ⊆ P_s and full)
        P_M_in_s = [p for p in P_s if M % p == 0]
        eta_over_S = wheel_eta(P_s, M) / sing_odd(P_M_in_s)
        row_info = {
            "n": r["n"], "rail": r["rail"], "d": r["d"],
            "gcd30": g30, "gcd210": g210, "gcd29hash": g29,
            "stock": st, "supply": su, "PA_PA": pa,
            "ratio": ratio, "above_14_5193": ratio > 14.51941,
            "eta_over_S_Ps": float(eta_over_S),
        }
        by_g210[g210].append(row_info)
        by_g30[g30].append(row_info)
        by_n[r["n"]].append(row_info)
        eta_over_S_vals.append(row_info)

    def summarize_group(grp):
        out = {}
        for k, lst in sorted(grp.items()):
            ratios = [x["ratio"] for x in lst]
            tot_st = sum(x["stock"] for x in lst)
            tot_su = sum(x["supply"] for x in lst)
            out[str(k)] = {
                "count": len(lst),
                "below_band": sum(1 for v in ratios if v < 14.51927),
                "inside_band": sum(1 for v in ratios if 14.51927 <= v <= 14.51941),
                "above_band": sum(1 for v in ratios if v > 14.51941),
                "min_ratio": min(ratios),
                "max_ratio": max(ratios),
                "pooled_ratio": tot_st / tot_su,
                "mean_eta_over_S_Ps": sum(x["eta_over_S_Ps"] for x in lst) / len(lst),
            }
        return out

    # Also test correlation of ratio with n, gcd(F, 210), eta_over_S_Ps
    # 3) Verify G2.62.2b exact 2^{-(|P|+2)} halving on 4 * 6 * prod(P) up to P_5 = 11 (and 13!)
    halving_check = {}
    P_candidates = [[], [5], [5, 7], [5, 7, 11], [5, 7, 11, 13]]
    for P_list in P_candidates:
        M_P = 4 * 6 * math.prod(P_list)
        # Count units x in [0, M_P) with x % 6 == 1 and gcd(x, M_P) == 1
        # Wait: for M_P = 120120, looping in numpy is instant!
        xs = np.arange(1, M_P, 6, dtype=np.int64)
        # Filter coprime to M_P
        mask = np.ones(len(xs), dtype=np.bool_)
        for p in P_list:
            mask &= (xs % p != 0)
        units = xs[mask]
        U_P = len(units)
        # A unit x mod M_P is a square mod M_P iff (x % 8 == 1) and (x is QR mod p for p in {3} + P_list)
        sq_mask = (units % 8 == 1) & (units % 3 == 1)
        for p in P_list:
            qrs = set((a * a) % p for a in range(1, p))
            sq_mask &= np.isin(units % p, list(qrs))
        SQ_P = int(np.count_nonzero(sq_mask))
        # Direct verification of IsSquare by squaring all units mod M_P for smaller M_P <= 9240
        if M_P <= 9240:
            all_u = np.arange(M_P, dtype=np.int64)
            all_u = all_u[np.gcd(all_u, M_P) == 1]
            sq_set = set(((all_u * all_u) % M_P).tolist())
            SQ_direct = sum(1 for u in units.tolist() if u in sq_set)
            assert SQ_direct == SQ_P
        f = Fraction(SQ_P, U_P)
        expected = Fraction(1, 2 ** (len(P_list) + 2))
        assert f == expected
        halving_check[str(P_list)] = {
            "M_P": M_P, "U_P": U_P, "SQ_P": SQ_P,
            "ratio": f"{f.numerator}/{f.denominator}",
            "matches_exact": True,
        }

    # 4) Growing-W_N vs fixed-W_{10} (or W_3=30, W_4=210, W_5=2310) on n in {10..16}
    # Here n in {10..16} has P_max(n) in {7, 11, 13}: W_N = P_max(n)#, M_N = 4 * W_N.
    # Wait: compare growing M_N = 4*W_N vs fixed M_fixed (e.g. M_{7} = 4*210 = 840 or W_10 = 29# residue density)
    # On E = n! + 2 (E02 rail), test actual odd residues in [1, M_N) or sample E!
    ladder_test = {}
    primes_le_16 = [p for p in (2, 3, 5, 7, 11, 13)]
    for n in range(10, 17):
        ps_n = [p for p in primes_le_16 if p <= n]
        W_N = math.prod(ps_n)
        M_N = 4 * W_N
        k_P = len([p for p in ps_n if p >= 5])
        sq_frac = Fraction(1, 2 ** (k_P + 2))
        # Also test actual E = n! + 2 (so E ≡ 2 mod 12) bilateral square-immune cosets in ZMod(M_N)
        # On E02: a ≡ 1 (mod 6) => E - a ≡ 1 (mod 6).
        # Fixed W_{10} = 29#? Wait: 29# > 16! for n<=12, let's compute exact analytic retention fraction!
        # Analytic bilateral square-immune survival factor on U_{M_N} (relative to U_{24}):
        # Wait: at M_N = 4 * W_N, square-capable fraction of U_{M_N} is 2^{-(|P|+2)}, so square-immune is 1 - 2^{-(|P|+2)}!
        ladder_test[str(n)] = {
            "primes_le_n": ps_n,
            "W_N": W_N,
            "M_N": M_N,
            "sq_capable_fraction_on_1mod6": f"{sq_frac.numerator}/{sq_frac.denominator}",
            "sq_immune_fraction_on_1mod6": float(1 - sq_frac),
            "n_fact_over_M_N": math.factorial(n) // M_N,
        }

    print(f"[P1-D4] Done in {time.time() - t0:.2f}s.")
    return {
        "poisson_zero_supply_across_5_widths": poisson_check,
        "W9699690_grouped_by_gcd30": summarize_group(by_g30),
        "W9699690_grouped_by_gcd210": summarize_group(by_g210),
        "W9699690_grouped_by_n": summarize_group(by_n),
        "G2_62_2b_halving_exact": halving_check,
        "growing_WN_ladder_n10_to_16": ladder_test,
    }


# ---------------------------------------------------------------------------
# P1-D5: Twin Primes D_3 Stride-Aligned B vs Origin Bias & Through13 1/21 Failure
# ---------------------------------------------------------------------------

def run_p1_d5():
    t0 = time.time()
    print("[P1-D5] Inspecting twins23 JSONs...")
    tw_meta = json.loads((B23 / "twins23.json").read_text())
    tw_ports = json.loads(gzip.decompress((B23 / "twins23_portfolios.json.gz").read_bytes()))
    tw_flows = json.loads(gzip.decompress((B23 / "twins23_flows.json.gz").read_bytes()))
    tw_thirds = json.loads(gzip.decompress((B23 / "twins23_thirds.json.gz").read_bytes()))

    # 1) Decompose exact Fraction values for ix=0 (p=13, [1080703, 2905123]) vs -3523 (ti=27) and -5707 (ti=28)
    # Build lookup (ti, h, q, j) -> stats [n, s, V, L, floor, sur]
    port_lookup = {}
    for ti, port in enumerate(tw_ports):
        p, ds, stride, scales = port
        for h, q, measured, tracked in scales:
            for j, st in enumerate(measured):
                port_lookup[(ti, h, q, j)] = (p, ds, stride, st, tracked[j])

    p0_rough_decomp = {"h4": [], "h8": []}
    for rec in tw_thirds:
        ix, h, q, j, old_sur, tested = rec
        if ix == 0 and j == 2:  # p=13, rough carrier
            _, ds_old, st_old, st_old_vec, _ = port_lookup[(0, h, q, 2)]
            n_old, N_x, V_x, L_x, fl_x, sur_x = st_old_vec
            assert sur_x == old_sur
            trials_out = {}
            for d, ti_new, N_z, V_z, cross, gain0, L_z, fl_gain, sur_new in tested:
                _, ds_new, st_new, st_new_vec, _ = port_lookup[(ti_new, h, q, 2)]
                n_new, N_new, V_new, L_new, fl_new, sur_new_chk = st_new_vec
                assert sur_new == sur_new_chk and N_new == N_x + N_z and L_new == L_x + L_z
                assert cross % 2 == 0
                B = cross // 2
                delta_var = V_new - V_x
                assert delta_var == V_z + 2 * B
                Nz_over_p_minus_Lz = Fraction(N_z, 13) - L_z
                trials_out[str(d)] = {
                    "ti_new": ti_new,
                    "N_x": N_x, "V_x": V_x, "L_x": L_x, "sur_x": sur_x,
                    "N_z": N_z, "V_z": V_z, "B": B, "two_B": cross,
                    "delta_var": delta_var, "V_new": V_new,
                    "L_z": L_z, "gain0": gain0,
                    "Nz_over_p_minus_Lz": f"{Nz_over_p_minus_Lz.numerator}/{Nz_over_p_minus_Lz.denominator}",
                    "Nz_over_p_minus_Lz_float": float(Nz_over_p_minus_Lz),
                    "floor_gain": fl_gain,
                    "sur_gain": sur_new - sur_x,
                    "sur_new": sur_new,
                    "B_over_sqrt_VxVz": B / math.sqrt(V_x * V_z) if V_x > 0 and V_z > 0 else None,
                }
            p0_rough_decomp[f"h{h}"].append({
                "q": q, "old_sur": sur_x, "trials": trials_out
            })

    # Summary across ALL third-conductor tests in tw_thirds (grouped by h, carrier j)
    thirds_summary = defaultdict(lambda: {"cases": 0, "trials": 0, "repairs": 0, "B_neg": 0, "B_pos": 0,
                                          "Nz_over_p_gt_Lz": 0, "min_Nz_over_p_minus_Lz": None, "max_Nz_over_p_minus_Lz": None})
    for rec in tw_thirds:
        ix, h, q, j, old_sur, tested = rec
        p = tw_ports[ix][0]
        for d, ti_new, N_z, V_z, cross, gain0, L_z, fl_gain, sur_new in tested:
            B = cross // 2
            diff = Fraction(N_z, p) - L_z
            st = thirds_summary[(h, j)]
            st["trials"] += 1
            if sur_new > 0:
                st["repairs"] += 1
            if B < 0:
                st["B_neg"] += 1
            elif B > 0:
                st["B_pos"] += 1
            if diff > 0:
                st["Nz_over_p_gt_Lz"] += 1
            st["min_Nz_over_p_minus_Lz"] = diff if st["min_Nz_over_p_minus_Lz"] is None else min(st["min_Nz_over_p_minus_Lz"], diff)
            st["max_Nz_over_p_minus_Lz"] = diff if st["max_Nz_over_p_minus_Lz"] is None else max(st["max_Nz_over_p_minus_Lz"], diff)
        thirds_summary[(h, j)]["cases"] += 1

    thirds_summary_out = {
        f"h{h}_{tw_meta['channels'][j]}": {
            "cases": v["cases"], "trials": v["trials"], "repairs": v["repairs"],
            "B_neg": v["B_neg"], "B_pos": v["B_pos"],
            "Nz_over_p_gt_Lz": v["Nz_over_p_gt_Lz"],
            "min_Nz_over_p_minus_Lz": float(v["min_Nz_over_p_minus_Lz"]),
            "max_Nz_over_p_minus_Lz": float(v["max_Nz_over_p_minus_Lz"]),
        }
        for (h, j), v in sorted(thirds_summary.items())
    }

    # 2) Identify WHICH exact 1/21 pair fails across all 36 scales in Through13 (j=1), and inspect h=2,4,8!
    through13_failures = defaultdict(list)
    for ti in range(27):  # 27 inherited portfolios (21 pairs + 6 triples)
        p, ds, stride, scales = tw_ports[ti]
        if len(ds) != 2:
            continue
        for h, q, measured, tracked in scales:
            st = measured[1]  # j=1 is through13
            if st[-1] <= 0:
                through13_failures[(ti, p, tuple(ds), stride, h)].append((q, st, tracked[1]))

    failing_pairs_t13 = {}
    for (ti, p, ds, stride, h), lst in sorted(through13_failures.items()):
        # Check chiral mass balance across all 36 scales: mass = [origin_chiral, origin_win_chiral]
        # Each chiral is [[pop_+, lo_+, hi_+], [pop_-, lo_-, hi_-]]
        w_plus = sum(x[2][1][0][0] for x in lst if x[2][1] is not None)
        w_minus = sum(x[2][1][1][0] for x in lst if x[2][1] is not None)
        o_plus = sum(x[2][0][0][0] for x in lst)
        o_minus = sum(x[2][0][1][0] for x in lst)
        failing_pairs_t13[f"port{ti}_p{p}_h{h}"] = {
            "portfolio_idx": ti, "p": p, "conductors": list(ds), "stride": stride, "h": h,
            "num_failing_scales": len(lst),
            "failing_qs": [x[0] for x in lst],
            "min_surplus": min(x[1][-1] for x in lst),
            "max_surplus": max(x[1][-1] for x in lst),
            "q31_stats": lst[0][1],
            "q199_stats": lst[-1][1],
            "q31_mass": lst[0][2],
            "q199_mass": lst[-1][2],
            "sum_origin_chiral_pop": {"W+": o_plus, "W-": o_minus},
            "sum_winner_chiral_pop": {"W+": w_plus, "W-": w_minus},
        }

    # Inspect 3-stage flows & secant scaling for that failing pair in tw_flows!
    # Also check ALL inherited pairs (0..26) at j=1 (through13) and j=2 (rough) for secant scaling
    # flow item: [h, q, j, prev, stats, [left_stage, owner_stage, right_stage], height_stage, ...]
    secant_violations_t13 = []
    failing_pair_flows = []
    for ti in range(27):
        p, ds, stride, _ = tw_ports[ti]
        if len(ds) != 2:
            continue
        for fl in tw_flows[ti]:
            h, q, j, prev, cur, stages, h_stage = fl[:7]
            if j == 1:  # through13
                n_prev, s_prev, V_prev, *_ = prev
                n_cur, s_cur, V_cur, *_ = cur
                # Secant scaling: V_cur / N_cur^2 <= V_prev / N_prev^2
                # Wait: in twins23.py line 250: sgn = V_cur*N_prev^2 - V_prev*N_cur^2
                secant_diff = V_cur * (n_prev ** 2) - V_prev * (n_cur ** 2)
                if secant_diff >= 0:
                    secant_violations_t13.append((ti, p, h, q, float(Fraction(V_cur, n_cur**2) - Fraction(V_prev, n_prev**2))))
                failing_pair_flows.append({
                    "ti": ti, "p": p, "h": h, "q": q,
                    "prev": prev, "cur": cur,
                    "left_stage": stages[0],
                    "owner_stage": stages[1],
                    "right_stage": stages[2],
                    "height_stage": h_stage,
                    "secant_reverses_V_over_N2_increases": secant_diff > 0,
                    "secant_V_over_N2_prev": float(Fraction(V_prev, n_prev**2)) if n_prev else None,
                    "secant_V_over_N2_cur": float(Fraction(V_cur, n_cur**2)) if n_cur else None,
                })

    print(f"[P1-D5] Done in {time.time() - t0:.2f}s.")
    return {
        "p13_rough_thirds_decomp": {
            "h4_all": p0_rough_decomp["h4"],
            "h8_sample": p0_rough_decomp["h8"][:8] + p0_rough_decomp["h8"][-4:],
            "h8_count": len(p0_rough_decomp["h8"]),
        },
        "all_thirds_summary": thirds_summary_out,
        "through13_failing_pairs": failing_pairs_t13,
        "through13_failing_flows_count": len(failing_pair_flows),
        "through13_secant_increases_count": len(secant_violations_t13),
        "through13_failing_flows_sample": failing_pair_flows[:6] + failing_pair_flows[-4:],
    }


def main():
    t_start = time.time()
    out = {}
    out.update(run_p1_d1_and_d2())
    out["P1_D3"] = run_p1_d3()
    out["P1_D4"] = run_p1_d4()
    out["P1_D5"] = run_p1_d5()
    out["total_runtime_seconds"] = round(time.time() - t_start, 3)

    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"ALL DONE in {out['total_runtime_seconds']}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
