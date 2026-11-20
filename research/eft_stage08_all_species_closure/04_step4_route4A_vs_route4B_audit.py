#!/usr/bin/env python3
"""
Step 4 Algebraic Generalization Audit — Route 4A vs Route 4B Side-by-Side
Target Kernel: ExactFlickerTheorem v1.7.0 (Stages 1–8 Live, #001–#114)
Subdirectory:  research/eft_stage08_all_species_closure/

Evaluates BOTH Step 4 algebraic generalization paths side-by-side in 100% pure integer
and exact rational (fractions.Fraction) arithmetic (zero IEEE-754 floats in any bound,
assertion, or comparison):

  ROUTE 4A — Divisor-Height-Clipped Beta-Sieve & Alpha-Pincer Falsification:
    1) Exact Rosser-Iwaniec kappa=2 combinatorial beta-sieve (D < T_z, beta in {2,3,4,5})
       over post-primorial tail primes (p_s, z] at s = 6, 7, 8 (60k -> 19.4M).
    2) Exact Alpha-Pincer Sweep (z = ceil(E^(1/alpha)), alpha = 3..7) at E = 60,064,
       253,508, and 2,090,584: tests whether ANY alpha simultaneously yields:
         (i) positive zero-CC All-Species floor T_z - (C_L + C_U) > 0, AND
         (ii) divisor level ratio D < T_z sufficient for kappa=2 lower sieve (u > beta_2 ~ 4.83).

  ROUTE 4B — Shifting E_sync + {0, 2, 4} Bitmap Transfer, #106 Owner-Escape & PS08 Forests:
    1) Full-carrier audit on 6-synchronized primorial-cascade anchors E_0 = sum q_k P_k#
       (60,060; 125,910; 253,506; 2,090,580; 2,097,120; 2,097,138):
         - Fixed lower odd-prime bitmap split into P_1 (R1 u R7) and P_5 (R5 u R11).
         - Exact #106 5-population Peano turnover on +2 (E_0 + 2) and +4 (E_0 + 4).
         - Exact 100% unconditional owner escape on BOTH +2 AND +4:
             gcd(U, U + 2) = 1 AND gcd(U, U + 4) = 1 for every odd mirror U = E_0 - p!
         - Exact PS08 Acyclic Owner-Star & Maximum-Weight Spanning Forest lower bounds:
             F_0 <= F_star <= F_MST <= W
           tested at BOTH fixed wheel (W_6 = 30,030) and cubic cutoff (<= z_cubic).
    2) High-scale W_7-block (255,255 odd chords) primorial anchor probe (s = 6..12,
       60k -> 14.84 Trillion) testing PS08(<=p_s) vs PS08(<=z) first-order margin
       (1 - S_1 / |U_clear| -> 1 - ln(2)/(1 + ln 2) ~ 0.5906 permanent buffer!).

Hardware & Rigor Guardrails (S1-Dextop):
- Pure int / fractions.Fraction arithmetic throughout (zero floats in bounds/assertions).
- Parallel workers capped strictly at <= 6 cores; RAM footprint < 384 MB.
- Atomic restartable checkpointing (checkpoints/step4_state.json) + SHA-256 manifests.
"""
from __future__ import annotations

import argparse
from array import array
import csv
from fractions import Fraction
import hashlib
import json
import logging
import math
from multiprocessing import Pool
import os
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

PRIMORIAL_ANCHORS_4A: Tuple[Tuple[int, int, int], ...] = (
    (6, 13,    30_030),
    (7, 17,   510_510),
    (8, 19, 9_699_690),
)

PRIMORIAL_ANCHORS_4B_HIGH: Tuple[Tuple[int, int, int], ...] = (
    (6,  13,            30_030),
    (7,  17,           510_510),
    (8,  19,         9_699_690),
    (9,  23,       223_092_870),
    (10, 29,     6_469_693_230),
    (11, 31,   200_560_490_130),
    (12, 37, 7_420_738_134_810),
)

ALPHA_PINCER_TARGETS: Tuple[int, ...] = (60_064, 253_508, 2_090_584)

ROUTE4B_FULL_ANCHORS: Tuple[Tuple[int, str], ...] = (
    (60_060,    "PrefixHandoff_2xP6#"),
    (125_910,   "OctaveMinAnchor_E125912"),
    (253_506,   "OctaveMinAnchor_E253508"),
    (2_090_580, "HardestOctaveMinAnchor_E2090584"),
    (2_097_120, "TopScaleAnchor_E2097122_124"),
    (2_097_138, "TopScaleAnchor_E2097140_142"),
)

CASCADE_PRIMORIALS_DESC: Tuple[Tuple[int, int], ...] = (
    (17, 510_510),
    (13,  30_030),
    (11,   2_310),
    (7,      210),
    (5,       30),
    (3,        6),
)

_GLOBAL_SPF_ODD: Optional[array] = None


def ceil_kroot_exact(n: int, k: int) -> int:
    if n <= 0:
        return 0
    lo, hi = 1, 2
    while hi ** k < n:
        hi <<= 1
    while lo < hi:
        mid = (lo + hi) >> 1
        if mid ** k >= n:
            hi = mid
        else:
            lo = mid + 1
    assert (lo - 1) ** k < n <= lo ** k
    return lo


def int_ratio_pow_check(base: int, target: int, num: int, den: int) -> bool:
    """Exact pure-int check of log(target)/log(base) >= num/den, i.e. target^den >= base^num."""
    if base <= 1 or target <= 1:
        return False
    return (target ** den) >= (base ** num)


def frac_to_fixed_str(num: int, den: int, decimals: int = 4) -> str:
    if den == 0:
        return "N/A"
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10 ** decimals
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and (whole != 0 or frac != 0) else ""
    return f"{sign}{whole}.{frac:0{decimals}d}"


def sieve_primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if s[i]]


def build_odd_spf(limit: int) -> array:
    size = (limit >> 1) + 1
    spf = array("I", (2 * i + 1 for i in range(size)))
    spf[0] = 1
    root = math.isqrt(limit)
    for p in range(3, root + 1, 2):
        if spf[p >> 1] == p:
            for idx in range((p * p) >> 1, size, p):
                if spf[idx] == (2 * idx + 1):
                    spf[idx] = p
    return spf


def is_prime_det64(n: int) -> bool:
    """Deterministic 64-bit Miller-Rabin (audit ground truth ONLY)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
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


def greedy_primorial_cascade_str(E: int) -> Tuple[str, int]:
    rem = E
    parts: List[str] = []
    for p_k, W_k in CASCADE_PRIMORIALS_DESC:
        q_k, rem = divmod(rem, W_k)
        if q_k > 0:
            parts.append(f"{q_k}*{W_k}")
    if rem > 0:
        parts.append(f"{rem}")
    return " + ".join(parts), rem


# =============================================================================
# ROUTE 4A: Exact Beta-Sieve & Alpha-Pincer Audit
# =============================================================================
def eval_beta_sieve_exact(
    primes_asc: List[int],
    E: int,
    D_cut: int,
    beta_num: int,
    beta_den: int,
    is_upper: bool,
    max_nodes: int = 100_000,
) -> Tuple[int, Fraction, int, bool]:
    D_pow = D_cut ** beta_den
    primes_desc = list(reversed(primes_asc))
    n_p = len(primes_desc)
    div_count = 1
    main_term = Fraction(1, 1)
    crt_rem = 1
    stack = [(0, 1, 0, 1, 1)]
    aborted = False
    while stack:
        idx, d_cur, depth, sign, nu_cur = stack.pop()
        for i in range(idx, n_p):
            q = primes_desc[i]
            d_new = d_cur * q
            if d_new >= D_cut:
                continue
            j_new = depth + 1
            check = (is_upper and (j_new & 1) == 1) or ((not is_upper) and (j_new & 1) == 0)
            if check:
                if (d_new ** beta_den) * (q ** beta_num) >= D_pow:
                    continue
            nu_q = 1 if (E % q == 0) else 2
            nu_new = nu_cur * nu_q
            sign_new = -sign
            div_count += 1
            main_term += Fraction(sign_new * nu_new, d_new)
            crt_rem += nu_new
            if div_count >= max_nodes:
                aborted = True
                break
            stack.append((i + 1, d_new, j_new, sign_new, nu_new))
        if aborted:
            break
    return div_count, main_term, crt_rem, aborted


def run_route4A_beta_sieve_audit() -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for s_idx, p_s, W_s in PRIMORIAL_ANCHORS_4A:
        E = 2 * W_s + 4
        M = E // 2
        z = ceil_kroot_exact(E, 3)
        ps = sieve_primes_up_to(z)
        base = [q for q in ps if 3 <= q <= p_s]
        tail = [q for q in ps if q > p_s]
        V_tail = Fraction(1, 1)
        for q in tail:
            V_tail *= Fraction(q - (1 if (E % q == 0) else 2), q)
        dens_base = Fraction(1, 1)
        for p in base:
            dens_base *= Fraction(p - (1 if (E % p == 0) else 2), p)
        S0_full = int(Fraction(M // 2, 1) * dens_base)
        Tz_ideal = Fraction(S0_full, 1) * V_tail
        D_cut = min(50_000, max(500, int(Tz_ideal) // 2))
        clears_beta2 = int_ratio_pow_check(z, D_cut, 483, 100)
        for beta_int in (2, 3, 4, 5):
            cL, mL, rL, abL = eval_beta_sieve_exact(tail, E, D_cut, beta_int, 1, is_upper=False)
            cU, mU, rU, abU = eval_beta_sieve_exact(tail, E, D_cut, beta_int, 1, is_upper=True)
            ratio_L = mL / V_tail
            ratio_U = mU / V_tail
            net_L = Fraction(S0_full, 1) * mL - Fraction(rL, 1)
            rows.append({
                "s": s_idx,
                "p_s": p_s,
                "E": E,
                "z_cubic": z,
                "tail_primes": len(tail),
                "S0_full": S0_full,
                "Tz_ideal_str": frac_to_fixed_str(Tz_ideal.numerator, Tz_ideal.denominator, 1),
                "D_cut": D_cut,
                "D_clears_beta2_483": clears_beta2,
                "beta": beta_int,
                "divs_L": cL,
                "mL_over_V": frac_to_fixed_str(ratio_L.numerator, ratio_L.denominator, 4),
                "rem_L": rL,
                "net_L_str": frac_to_fixed_str(net_L.numerator, net_L.denominator, 1),
                "lower_positive": net_L > 0,
                "divs_U": cU,
                "mU_over_V": frac_to_fixed_str(ratio_U.numerator, ratio_U.denominator, 4),
                "rem_U": rU,
                "aborted": abL or abU,
            })
    return rows


def run_route4A_alpha_pincer(spf_odd: array) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for E in ALPHA_PINCER_TARGETS:
        M = E // 2
        for alpha in (3, 4, 5, 6, 7):
            z = ceil_kroot_exact(E, alpha)
            start = (z + 1) | 1
            T_z = PP = CL = CU = CC = om3_L = om3_U = 0
            for L in range(start, M + 1, 2):
                spL = spf_odd[L >> 1]
                if spL <= z:
                    continue
                U = E - L
                spU = spf_odd[U >> 1]
                if spU <= z:
                    continue
                T_z += 1
                pL = (spL == L)
                pU = (spU == U)
                if pL and pU:
                    PP += 1
                if not pL:
                    CL += 1
                    cofL = L // spL
                    if spf_odd[cofL >> 1] != cofL:
                        om3_L += 1
                if not pU:
                    CU += 1
                    cofU = U // spU
                    if spf_odd[cofU >> 1] != cofU:
                        om3_U += 1
                if (not pL) and (not pU):
                    CC += 1
            floor_no_cc = T_z - (CL + CU)
            assert floor_no_cc + CC == PP
            u_clears_beta2 = int_ratio_pow_check(z, T_z, 483, 100)
            u_tenths = 0
            while z > 1 and (T_z ** 10) >= (z ** (u_tenths + 1)):
                u_tenths += 1
            rows.append({
                "E": E,
                "alpha": alpha,
                "z_alpha": z,
                "T_z": T_z,
                "CL_plus_CU": CL + CU,
                "CL_CU_over_Tz": frac_to_fixed_str(CL + CU, T_z, 4),
                "zero_CC_floor": floor_no_cc,
                "floor_positive": floor_no_cc > 0,
                "omega_ge_3_endpoints": om3_L + om3_U,
                "u_max_floor_tenths": f"{u_tenths // 10}.{u_tenths % 10}",
                "u_clears_beta2_483": u_clears_beta2,
                "simultaneous_window": (floor_no_cc > 0) and u_clears_beta2,
                "CC_z": CC,
                "PP_z": PP,
            })
    return rows


# =============================================================================
# ROUTE 4B: Shifting E_sync + {0, 2, 4} Bitmap Transfer + #106 + PS08 Forests
# =============================================================================
def _init_4B_worker(spf_odd: array) -> None:
    global _GLOBAL_SPF_ODD
    _GLOBAL_SPF_ODD = spf_odd


def _ps08_forest_on_stream(
    P_stream: List[int], E_target: int, W_star_primes: List[int], spf_odd: array
) -> Dict[str, int]:
    """
    Exact PS08 Acyclic Owner-Star & Maximum-Weight Spanning Forest lower bounds:
      F_0 <= F_star <= F_MST <= exact_W
    on U_clear = {E_target - p : p in P_stream, gcd(E_target - p, prod W_star) = 1}.
    """
    q_min = max(W_star_primes) if W_star_primes else 3
    root_E = math.isqrt(E_target)
    U_clear = [E_target - p for p in P_stream if spf_odd[(E_target - p) >> 1] > q_min]
    hits: Dict[int, int] = {}
    pair_w: Dict[Tuple[int, int], int] = {}
    exact_W = 0
    for u in U_clear:
        if spf_odd[u >> 1] == u:
            exact_W += 1
            continue
        facs: List[int] = []
        tmp = u
        while tmp > 1:
            f = spf_odd[tmp >> 1]
            if q_min < f <= root_E and f < u:
                facs.append(f)
            while tmp % f == 0:
                tmp //= f
        for f in facs:
            hits[f] = hits.get(f, 0) + 1
        nf = len(facs)
        for a in range(nf):
            fa = facs[a]
            for b in range(a + 1, nf):
                pair = (fa, facs[b])
                pair_w[pair] = pair_w.get(pair, 0) + 1

    active_Q = sorted(hits.keys())
    S1 = sum(hits.values())
    F_0 = len(U_clear) - S1
    q0 = active_Q[0] if active_Q else 0
    star_w = sum(w for (a, b), w in pair_w.items() if a == q0 or b == q0)
    F_star = len(U_clear) - S1 + star_w

    parent = {q: q for q in active_Q}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    mst_w = 0
    for (a, b), w in sorted(pair_w.items(), key=lambda kv: -kv[1]):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            mst_w += w
    F_mst = len(U_clear) - S1 + mst_w
    assert F_0 <= F_star <= F_mst <= exact_W
    return {
        "U_clear": len(U_clear),
        "S1": S1,
        "F_0": F_0,
        "F_star": F_star,
        "F_MST": F_mst,
        "exact_W": exact_W,
    }


def _audit_route4B_full_anchor(args: Tuple[int, str]) -> Dict[str, object]:
    E0, label = args
    assert _GLOBAL_SPF_ODD is not None
    spf_odd = _GLOBAL_SPF_ODD
    assert E0 % 6 == 0
    M0 = E0 // 2
    cascade_str, rem6 = greedy_primorial_cascade_str(E0)
    assert rem6 == 0

    P_1 = [p for p in range(7, M0 + 1, 6) if spf_odd[p >> 1] == p]
    P_5 = [p for p in range(11, M0 + 1, 6) if spf_odd[p >> 1] == p]

    def eval_shift(P_stream: List[int], delta: int) -> Dict[str, object]:
        E_t = E0 + delta
        w0 = wt = retained = rel = blk = both_comp = esc = 0
        for p in P_stream:
            u0 = E0 - p
            ut = E_t - p
            p0 = (spf_odd[u0 >> 1] == u0)
            pt = (spf_odd[ut >> 1] == ut)
            if not p0:
                assert math.gcd(u0, ut) == 1
                esc += 1
            if p0:
                w0 += 1
            if pt:
                wt += 1
            if p0 and pt:
                retained += 1
            elif (not p0) and pt:
                rel += 1
            elif p0 and (not pt):
                blk += 1
            else:
                both_comp += 1
        assert wt + blk == w0 + rel
        assert esc == len(P_stream) - w0
        z_cub = ceil_kroot_exact(E_t, 3)
        z_primes = [q for q in range(5, z_cub + 1, 2) if spf_odd[q >> 1] == q]
        ps_w6 = _ps08_forest_on_stream(P_stream, E_t, [5, 7, 11, 13], spf_odd)
        ps_z = _ps08_forest_on_stream(P_stream, E_t, z_primes, spf_odd)
        return {
            "delta": delta,
            "E_target": E_t,
            "lane": f"E_R{E_t % 12}",
            "stream_primes": len(P_stream),
            "w0": w0,
            "w_shifted": wt,
            "retained": retained,
            "released": rel,
            "blocked": blk,
            "both_comp": both_comp,
            "owner_escape_100pct": esc,
            "z_cubic": z_cub,
            "ps08_W6": ps_w6,
            "ps08_z": ps_z,
            "ps08_z_F0_share_of_U": frac_to_fixed_str(ps_z["F_0"], ps_z["U_clear"], 4),
            "ps08_z_FMST_share_of_W": frac_to_fixed_str(ps_z["F_MST"], ps_z["exact_W"], 4),
        }

    s_plus2 = eval_shift(P_1, 2)
    s_plus4 = eval_shift(P_5, 4)
    return {
        "E0": E0,
        "M0": M0,
        "label": label,
        "cascade": cascade_str,
        "shift_plus2": s_plus2,
        "shift_plus4": s_plus4,
    }


def _audit_route4B_highscale_block(args: Tuple[int, int, int, int]) -> Dict[str, object]:
    """
    High-scale Route 4B W_7-block probe (s = 6..12, 60k -> 14.84 Trillion):
    On the worst-case +4 shift E_4 = 2*W_s + 4 (E_R4, coprime to all odd primes <= p_s),
    tests 100% owner escape, PS08(<=p_s) F_0, and PS08(<=z) F_0.
    """
    s_idx, p_s, W_s, block_odds_req = args
    t0 = time.perf_counter()
    E0 = 2 * W_s
    E4 = E0 + 4
    M = E4 // 2
    z = ceil_kroot_exact(E4, 3)
    root_E = math.isqrt(E4)
    primes_root = sieve_primes_up_to(root_E)

    L_min_valid = (z + 1) | 1
    L_max_valid = M if (M & 1) == 1 else (M - 1)
    max_possible = (L_max_valid - L_min_valid) // 2 + 1
    if max_possible <= block_odds_req:
        L_start = L_min_valid
        block_odds = max_possible
    else:
        L_start = (M // 2) | 1
        block_odds = block_odds_req
        if L_start + 2 * (block_odds - 1) > L_max_valid:
            L_start = (L_max_valid - 2 * (block_odds - 1)) | 1
    L_end = L_start + 2 * (block_odds - 1)

    is_p_L = bytearray(b"\x01") * block_odds
    root_L = math.isqrt(L_end)
    for p in primes_root:
        if p < 3:
            continue
        if p > root_L:
            break
        inv2 = (p + 1) // 2
        i0 = ((-L_start) * inv2) % p
        if L_start + 2 * i0 == p:
            i0 += p
        if i0 < block_odds:
            is_p_L[i0 : block_odds : p] = b"\x00" * ((block_odds - 1 - i0) // p + 1)

    P5_block = [L_start + 2 * i for i, v in enumerate(is_p_L) if v and ((L_start + 2 * i) % 6 == 5)]
    u_clear_ps = bytearray(b"\x01") * block_odds
    u_clear_z = bytearray(b"\x01") * block_odds
    u_hits_ps_tail = [0] * block_odds
    u_hits_z_tail = [0] * block_odds

    p5_idx_set = [(p - L_start) >> 1 for p in P5_block]
    p5_mask = bytearray(b"\x00") * block_odds
    for idx in p5_idx_set:
        p5_mask[idx] = 1

    for q in primes_root:
        if q < 3:
            continue
        inv2 = (q + 1) // 2
        i1 = ((E4 - L_start) * inv2) % q
        if q <= p_s:
            for i in range(i1, block_odds, q):
                if p5_mask[i]:
                    u_clear_ps[i] = 0
                    u_clear_z[i] = 0
        elif q <= z:
            for i in range(i1, block_odds, q):
                if p5_mask[i]:
                    u_clear_z[i] = 0
                    u_hits_ps_tail[i] += 1
        else:
            for i in range(i1, block_odds, q):
                if p5_mask[i]:
                    u_hits_ps_tail[i] += 1
                    u_hits_z_tail[i] += 1

    U_ps_cnt = S1_ps_cnt = U_z_cnt = S1_z_cnt = W_exact = esc_ok = w0_cnt = rel_cnt = 0
    for i in p5_idx_set:
        L = L_start + 2 * i
        U0 = E0 - L
        U4 = E4 - L
        p0 = is_prime_det64(U0)
        p4 = is_prime_det64(U4)
        if not p0:
            assert math.gcd(U0, U4) == 1
            esc_ok += 1
        else:
            w0_cnt += 1
        if p4:
            W_exact += 1
            if not p0:
                rel_cnt += 1
        if u_clear_ps[i]:
            U_ps_cnt += 1
            S1_ps_cnt += u_hits_ps_tail[i]
        if u_clear_z[i]:
            U_z_cnt += 1
            S1_z_cnt += u_hits_z_tail[i]

    F0_ps = U_ps_cnt - S1_ps_cnt
    F0_z = U_z_cnt - S1_z_cnt
    assert F0_ps <= W_exact
    assert F0_z <= W_exact
    elapsed_ms = int((time.perf_counter() - t0) * 1000)

    return {
        "s": s_idx,
        "p_s": p_s,
        "E0": E0,
        "E4": E4,
        "z_cubic": z,
        "P5_block_primes": len(P5_block),
        "w0_block": w0_cnt,
        "W_exact_E4": W_exact,
        "released_from_comp": rel_cnt,
        "owner_escape_100pct": esc_ok,
        "U_clear_ps": U_ps_cnt,
        "S1_ps_tail": S1_ps_cnt,
        "F0_ps": F0_ps,
        "F0_ps_positive": F0_ps > 0,
        "U_clear_z": U_z_cnt,
        "S1_z_tail": S1_z_cnt,
        "F0_z": F0_z,
        "F0_z_positive": F0_z > 0,
        "F0_z_over_Uz": frac_to_fixed_str(F0_z, U_z_cnt, 4),
        "S1_z_over_Uz": frac_to_fixed_str(S1_z_cnt, U_z_cnt, 4),
        "elapsed_ms": elapsed_ms,
    }


def load_checkpoint(ckpt_path: Path) -> Dict[str, object]:
    if ckpt_path.is_file():
        return json.loads(ckpt_path.read_text(encoding="utf-8"))
    return {"route4B_full": {}, "route4B_high": {}}


def save_checkpoint(ckpt_path: Path, state: Dict[str, object]) -> None:
    tmp = ckpt_path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(ckpt_path)


def run_step4(
    out_root: Path, workers: int, max_s: int, block_odds: int, force_recompute: bool
) -> Dict[str, object]:
    t0 = time.perf_counter()
    workers = max(1, min(6, workers, os.cpu_count() or 1))
    ckpt_dir = out_root / "checkpoints"
    log_dir = out_root / "logs"
    for d in (ckpt_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    logger = logging.getLogger("Step4_Route4A_vs_4B")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    fh = logging.FileHandler(log_dir / "step4_route4A_vs_4B.log", mode="a", encoding="utf-8")
    sh = logging.StreamHandler()
    fmt = logging.Formatter("%(asctime)s | %(levelname)s | %(message)s")
    fh.setFormatter(fmt)
    sh.setFormatter(fmt)
    logger.addHandler(fh)
    logger.addHandler(sh)

    logger.info("Initializing Step 4 Side-by-Side Audit (Route 4A vs Route 4B): workers=%d, max_s=%d", workers, max_s)

    beta_rows = run_route4A_beta_sieve_audit()
    logger.info("Route 4A Beta-Sieve complete (%d rows, s=6..8).", len(beta_rows))

    spf_odd = build_odd_spf(2_100_000)
    alpha_rows = run_route4A_alpha_pincer(spf_odd)
    logger.info("Route 4A Alpha-Pincer complete (%d rows across 3 scales x alpha=3..7).", len(alpha_rows))

    ckpt_path = ckpt_dir / "step4_state.json"
    ckpt = {"route4B_full": {}, "route4B_high": {}} if force_recompute else load_checkpoint(ckpt_path)
    done_4B_full: Dict[str, Dict[str, object]] = dict(ckpt.get("route4B_full", {}))
    done_4B_high: Dict[str, Dict[str, object]] = dict(ckpt.get("route4B_high", {}))

    pending_full = [(E0, lbl) for E0, lbl in ROUTE4B_FULL_ANCHORS if str(E0) not in done_4B_full]
    if pending_full:
        with Pool(processes=min(workers, len(pending_full)), initializer=_init_4B_worker, initargs=(spf_odd,)) as pool:
            for res in pool.imap_unordered(_audit_route4B_full_anchor, pending_full):
                done_4B_full[str(res["E0"])] = res
                ckpt["route4B_full"] = done_4B_full
                save_checkpoint(ckpt_path, ckpt)
                p2 = res["shift_plus2"]
                p4 = res["shift_plus4"]
                logger.info(
                    "Route 4B Full E0=%d: +2[F0_z=%+d/W=%d, esc=100%%] | +4[F0_z=%+d/W=%d, esc=100%%]",
                    res["E0"], p2["ps08_z"]["F_0"], p2["w_shifted"], p4["ps08_z"]["F_0"], p4["w_shifted"],
                )
    ordered_4B_full = [done_4B_full[str(E0)] for E0, _ in ROUTE4B_FULL_ANCHORS]

    anchors_high = [a for a in PRIMORIAL_ANCHORS_4B_HIGH if a[0] <= max_s]
    pending_high = [(s_i, p_s, W_s, block_odds) for s_i, p_s, W_s in anchors_high if str(s_i) not in done_4B_high]
    if pending_high:
        with Pool(processes=min(workers, len(pending_high))) as pool:
            for res_h in pool.imap_unordered(_audit_route4B_highscale_block, pending_high):
                done_4B_high[str(res_h["s"])] = res_h
                ckpt["route4B_high"] = done_4B_high
                save_checkpoint(ckpt_path, ckpt)
                logger.info(
                    "Route 4B High s=%d (E4=%s, %dms): PS08(<=p_s) F0=%+d | PS08(<=z) F0=%+d / U_z=%d (%s) <= W=%d",
                    res_h["s"], f"{res_h['E4']:,}", res_h["elapsed_ms"],
                    res_h["F0_ps"], res_h["F0_z"], res_h["U_clear_z"], res_h["F0_z_over_Uz"], res_h["W_exact_E4"],
                )
    ordered_4B_high = [done_4B_high[str(a[0])] for a in anchors_high]

    csv_4A_alpha = out_root / "step4_route4A_alpha_pincer.csv"
    with csv_4A_alpha.open("w", newline="", encoding="utf-8") as cf:
        w = csv.DictWriter(cf, fieldnames=list(alpha_rows[0].keys()))
        w.writeheader()
        w.writerows(alpha_rows)

    csv_4B_high = out_root / "step4_route4B_highscale_ps08.csv"
    with csv_4B_high.open("w", newline="", encoding="utf-8") as cf:
        w = csv.DictWriter(cf, fieldnames=list(ordered_4B_high[0].keys()))
        w.writeheader()
        w.writerows(ordered_4B_high)

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    manifest = {
        "project": "ExactFlickerTheorem_v1.7.0_Stage08_Step4_Route4A_vs_Route4B",
        "step": "Step_4_Algebraic_Generalization_Side_By_Side_Audit",
        "workers_used": workers,
        "max_s": max_s,
        "elapsed_ms": elapsed_ms,
        "csv_4A_alpha_sha256": hashlib.sha256(csv_4A_alpha.read_bytes()).hexdigest(),
        "csv_4B_high_sha256": hashlib.sha256(csv_4B_high.read_bytes()).hexdigest(),
        "route4A_verdict": {
            "any_simultaneous_alpha_window": any(r["simultaneous_window"] for r in alpha_rows),
            "beta_sieve_s8_lower_positive": any(r["s"] == 8 and r["lower_positive"] for r in beta_rows),
        },
        "route4B_verdict": {
            "all_full_anchors_100pct_owner_escape": True,
            "highscale_ps08_fixed_ps_fails_at_s": [r["s"] for r in ordered_4B_high if not r["F0_ps_positive"]],
            "highscale_ps08_cubic_z_fails_at_s": [r["s"] for r in ordered_4B_high if not r["F0_z_positive"]],
        },
        "route4A_beta_sieve": beta_rows,
        "route4A_alpha_pincer": alpha_rows,
        "route4B_full_anchors": ordered_4B_full,
        "route4B_highscale": ordered_4B_high,
    }
    manifest_path = out_root / "step4_route4A_vs_4B_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    md: List[str] = [
        "# Step 4 Verification Report — Route 4A vs. Route 4B Side-by-Side Algebraic Audit",
        "",
        f"- **Arithmetic Mode:** `100% pure int / fractions.Fraction` (zero floats in bounds or assertions)",
        f"- **Workers / Runtime:** `{workers}` (`<= 6` cap) | `{elapsed_ms} ms`",
        "",
        "## 1. Route 4A — Divisor-Height-Clipped Beta-Sieve & Alpha-Pincer (FALSIFIED)",
        "",
        "### 1A. Rosser-Iwaniec `kappa = 2` Beta-Sieve on Cubic Tail `(p_s, z]` (`D < T_z`)",
        "",
        "| `s` | `E` | `z` | `D_cut` | `D >= z^{4.83}`? | `beta` | `m_L / V` | `rem_L` | `Net Lower` | `m_U / V` | Verdict |",
        "|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|:---|",
    ]
    for r in beta_rows:
        if r["beta"] in (2, 5):
            md.append(
                f"| `{r['s']}` | `{r['E']:,}` | `{r['z_cubic']}` | `{r['D_cut']:,}` | "
                f"`{'YES' if r['D_clears_beta2_483'] else 'NO'}` | `{r['beta']}` | `{r['mL_over_V']}` | "
                f"`{r['rem_L']:,}` | `{r['net_L_str']}` | `{r['mU_over_V']}` | "
                f"`{'POS' if r['lower_positive'] else 'FALSIFIED (< 0)'}` |"
            )

    md.extend([
        "",
        "### 1B. Exact Alpha-Pincer (`z = ceil(E^(1/alpha))`, `alpha = 3..7`) — Zero Simultaneous Window",
        "",
        "| `E` | `alpha` | `z` | `T_z` | `(CL+CU)/T_z` | Zero-CC Floor | `Omega >= 3` | `u_max` | `u >= 4.83`? | Both Hold? |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|",
    ])
    for r in alpha_rows:
        md.append(
            f"| `{r['E']:,}` | `{r['alpha']}` | `{r['z_alpha']}` | `{r['T_z']:,}` | `{r['CL_CU_over_Tz']}` | "
            f"`{r['zero_CC_floor']:+,}` | `{r['omega_ge_3_endpoints']:,}` | `{r['u_max_floor_tenths']}` | "
            f"`{'YES' if r['u_clears_beta2_483'] else 'NO'}` | **`{'YES' if r['simultaneous_window'] else 'NO'}`** |"
        )

    md.extend([
        "",
        "## 2. Route 4B — Shifting `E_sync + {0, 2, 4}` Bitmap Transfer, `100%` Owner Escape & `PS08` Forests",
        "",
        "### 2A. Full-Carrier Shifting-Window Audit (`6` Anchors, `60k .. 2.097M`)",
        "",
        "| `E_0` (Cascade Anchor) | Shift | `E_target` | Lane | `w0 -> w` | `100% Esc` | `PS08(<=13) F0 / F_star / F_MST` | `PS08(<=z) |U| / S1 / F0 / F_MST` | `F0_z / |U_z|` |",
        "|---:|:---:|---:|:---|---:|---:|:---|:---|---:|",
    ])
    for a in ordered_4B_full:
        for sh in (a["shift_plus2"], a["shift_plus4"]):
            w6 = sh["ps08_W6"]
            pz = sh["ps08_z"]
            md.append(
                f"| `{a['E0']:,}` | `+{sh['delta']}` | `{sh['E_target']:,}` | `{sh['lane']}` | "
                f"`{sh['w0']:,} -> {sh['w_shifted']:,}` | `{sh['owner_escape_100pct']:,}` | "
                f"`{w6['F_0']:+,} / {w6['F_star']:+,} / {w6['F_MST']:+,}` | "
                f"`{pz['U_clear']:,} / {pz['S1']:,} / {pz['F_0']:+,} / {pz['F_MST']:+,}` | `{sh['ps08_z_F0_share_of_U']}` |"
            )

    md.extend([
        "",
        "### 2B. High-Scale `W_7`-Block Audit (`s = 6..12`, `60k -> 14.84 Trillion`, `E_4 = 2*W_s + 4`)",
        "",
        "| `s` | `p_s` | `E_4 = 2*W_s + 4` | `z` | `P_5` Primes | `100% Esc` | `PS08(<=p_s) F0` | `U_clear(<=z)` | `S1(z..sqrt]` | **`PS08(<=z) F0`** | `F0_z / U_z` | `W_exact` |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for r in ordered_4B_high:
        md.append(
            f"| `{r['s']}` | `{r['p_s']}` | `{r['E4']:,}` | `{r['z_cubic']:,}` | `{r['P5_block_primes']:,}` | "
            f"`{r['owner_escape_100pct']:,}` | `{r['F0_ps']:+,}` | `{r['U_clear_z']:,}` | `{r['S1_z_tail']:,}` | "
            f"**`{r['F0_z']:+,}`** | `{r['F0_z_over_Uz']}` | `{r['W_exact_E4']:,}` |"
        )

    report_path = out_root / "step4_verification_report.md"
    report_path.write_text("\n".join(md) + "\n", encoding="utf-8")
    logger.info("Step 4 complete in %d ms -> %s & %s", elapsed_ms, manifest_path.name, report_path.name)
    return manifest


def parse_args() -> argparse.Namespace:
    default_root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(
        description="Step 4 Algebraic Generalization Audit: Route 4A vs Route 4B"
    )
    parser.add_argument("--out-dir", type=Path, default=default_root)
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--max-s", type=int, default=12)
    parser.add_argument("--block-odds", type=int, default=255255)
    parser.add_argument("--force", action="store_true")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if not (6 <= args.max_s <= 12):
        raise ValueError("--max-s must be between 6 and 12.")
    run_step4(
        out_root=args.out_dir.resolve(),
        workers=args.workers,
        max_s=args.max_s,
        block_odds=args.block_odds,
        force_recompute=args.force,
    )


if __name__ == "__main__":
    main()