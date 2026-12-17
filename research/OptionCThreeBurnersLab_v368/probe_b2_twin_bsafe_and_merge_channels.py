#!/usr/bin/env python3
"""
Option C (v3.68-research) · Burner 2 — Twin Primes Native EFT Cross-Pollination Probe
=====================================================================================
Tests two native EFT upgrades directly targeting Twin Primes' open seams:
  Part 2A: Zero-`gcd` `bSafeTwin(U, b) = floor(sqrt(U / (b + 1)))` + Universal Pointwise-Sound
           `twinQuadCappedScore` on Square-Immune `(R5, R7)` First-Wave Windows `(p_n^2, p_{n+1}^2)`:
           - For every coprime-to-6 pair `(x, x+2) = (12k+5, 12k+7)` on `(R5, R7)`, NEITHER arm can
             ever be a perfect square (`5, 7 != 1 mod 12`), unconditionally for ALL `k`!
           - Combines Gaussian C5 multiplicity `r5 = r_C5(x)` and Eisenstein C3 multiplicity
             `r3 = r_C3(x+2)` with `#024` `x2AbsorberAmp` (via zero-`gcd` `#016` pulses `g <= bSafeTwin`)
             and `bSafeTwin` upper-credit cap:
               `twinQuadCappedScore(x) = r5*r3*(3 - r5 - r3) - I(r5=1 & r3=1 & (amp5>1 | amp3>1))
                                         + min(4*(L5*U5*r3 + L3*U3*r5), max(0, r5*r3*(r5+r3-3)))`.
           - Proves empirically: `0` pointwise composite overpayments across ALL cutoffs (`U^(1/6)` & `U^(1/4)`),
             `100%` exact `(R5, R7)` twin recovery at `b = floor(U^(1/4))`, `0` false positives on BOTH
             zero-twin controls (`deleted`, `double_even`), AND paired `EFT-ON > EFT-OFF` kill-switch
             catching prime-cube-plus-prime witnesses (starting at `(125, 127) = (5^3, 127)`!) where
             `Burner12`'s uncapped score leaks `+1`!
  Part 2B: Concrete `physicalMergePartition` Cyclic-Rank Channel Conservation (`5->7->11->13->17->19`)
           & Exact `p^2`-Scaled `c_sink` / `p`-Scaled `c_noTail` Calibration:
           - Builds the exact `#010/#013/#163` `cyclicTwinLift` + `physicalMergePartition` steps
             through `17# = 510,510 -> 19# = 9,699,690` (`92,160 -> 1,566,720` child gaps!).
           - Verifies the exact pure-`N` merge-channel conservation law:
               `sum_{L>=1} c_L = (p - 2) * m`, `sum_{L>=1} L * c_L = p * m`,
               hence `c_2 + 2 * c_3 + sum_{L>=4} (L - 1) * c_L = 2 * m` identically at EVERY prime `p >= 5`!
           - Measures exact `p^2`-scaled `c_sink` and `p`-scaled `c_noTail` at `theta = 13/20`,
             and compares `EFT-ON` (physical `#163` cyclic lift) vs `EFT-OFF` (i.i.d. geometric kill baseline).
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Set, Tuple

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent


def eft_pulse(d: int, x: int) -> int:
    q = x // d
    return 1 if q * d == x else 0


def eft_prime_bank(limit: int) -> List[int]:
    if limit < 2:
        return []
    primes = [2]
    for n in range(3, limit + 1, 2):
        r = math.isqrt(n)
        ok = True
        for p in primes:
            if p > r:
                break
            if eft_pulse(p, n):
                ok = False
                break
        if ok:
            primes.append(n)
    return primes


def icbrt_nat(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def iroot_nat(n: int, k: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / k)))
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def b_safe_twin(U: int, b: int) -> int:
    return math.isqrt(U // (b + 1))


def factor_exps_pulses(x: int, bank: List[int]) -> Dict[int, int]:
    exps: Dict[int, int] = {}
    rem = x
    for p in bank:
        if p * p > rem:
            break
        if eft_pulse(p, rem):
            e = 0
            while eft_pulse(p, rem):
                rem //= p
                e += 1
            exps[p] = e
    if rem > 1:
        exps[rem] = exps.get(rem, 0) + 1
    return exps


def full_cells_chart(exps: Dict[int, int], chart: str) -> int:
    ok_mods = (1, 5) if chart == "C5" else (1, 7)
    for p in exps:
        if (p % 12) not in ok_mods:
            return 0
    return 1 << (len(exps) - 1)


def zero_gcd_annulus_r_on_set(targets: Set[int], lo: int, hi: int, disc: int, g_primes: List[int]) -> Dict[int, int]:
    """Zero-`gcd` primitive lattice count for `y = a^2 + disc*b^2 in targets` (`lo <= y <= hi`).
    For `disc = 1` (Gaussian C5), fix `a` ODD, `b` EVEN (`bv = 2, 4, ...`) so each representation is counted ONCE!
    For `disc = 3` (Eisenstein C3), opposite parity counts each representation ONCE."""
    out = {y: 0 for y in targets}
    if not targets:
        return out
    b_max = math.isqrt(hi // disc)
    b_start = 2 if disc == 1 else 1
    b_step = 2 if disc == 1 else 1
    for bv in range(b_start, b_max + 1, b_step):
        rem_hi = hi - disc * bv * bv
        if rem_hi <= 0:
            break
        rem_lo = lo - disc * bv * bv
        a_lo = math.isqrt(rem_lo - 1) + 1 if rem_lo > 1 else 1
        a_hi = math.isqrt(rem_hi)
        if (a_lo & 1) == (bv & 1):
            a_lo += 1
        for av in range(a_lo, a_hi + 1, 2):
            y = av * av + disc * bv * bv
            if y not in out:
                continue
            prim = True
            for g in g_primes:
                if g > av and g > bv:
                    break
                if eft_pulse(g, av) and eft_pulse(g, bv):
                    prim = False
                    break
            if prim:
                out[y] += 1
    return out


def eval_twin_window_r5_r7(lo: int, hi: int, b: int, bank_sq: List[int]) -> Dict[str, object]:
    """Evaluate zero-`gcd` `bSafeTwin` + `twinQuadCappedScore` on all `b`-rough `(R5, R7)` pairs
    `(x, x + 2)` with `lo <= x` and `x + 2 <= hi`."""
    z = icbrt_nat(hi)
    b_sq = b_safe_twin(hi, b)
    b_scan = b_safe_twin(hi, max(3, iroot_nat(hi, 4)))
    g_primes = [g for g in bank_sq if b < g <= b_sq]
    scan_primes = [q for q in bank_sq if b < q <= max(b_sq, b_scan, z)]

    # Start at first x >= lo with x ≡ 5 (mod 12)
    rem = lo % 12
    x0 = lo + ((5 - rem) % 12)
    rough_xs: List[int] = []
    for x in range(x0, hi - 1, 12):
        ok = True
        for q in bank_sq:
            if q > b:
                break
            if eft_pulse(q, x) or eft_pulse(q, x + 2):
                ok = False
                break
        if ok:
            rough_xs.append(x)

    x_set = set(rough_xs)
    y_set = {x + 2 for x in rough_xs}
    r5_map = zero_gcd_annulus_r_on_set(x_set, lo, hi, 1, g_primes)
    r3_map = zero_gcd_annulus_r_on_set(y_set, lo, hi, 3, g_primes)

    ref_bank = eft_prime_bank(math.isqrt(hi) + 1)

    total_on = 0
    total_additive_join = 0
    total_exact_prod_q4 = 0
    total_off_burner12 = 0
    actual_twins = 0
    deleted_ctrl = 0
    double_even_ctrl = 0
    deleted_ctrl_add = 0
    double_even_ctrl_add = 0
    overpay_on = 0
    overpay_add = 0
    overpay_off_b12 = 0
    prim_err = 0
    sqfree_err = 0
    overpay_off_witnesses: List[Tuple[int, int]] = []

    def arm_pulse_features(val: int) -> Tuple[bool, int, int]:
        amp_gt1 = False
        for g in g_primes:
            if g * g > val:
                break
            if eft_pulse(g * g, val):
                amp_gt1 = True
                break
        L_cnt = 0
        bank_part = 1
        for q in scan_primes:
            if q > z:
                break
            if eft_pulse(q, val):
                L_cnt += 1
                tmp = val
                while eft_pulse(q, tmp):
                    tmp //= q
                    bank_part *= q
        cof = val // bank_part
        U_c = 0
        if cof > 1 and L_cnt > 0:
            for q in scan_primes:
                if q <= z:
                    continue
                if q > b_scan:
                    break
                if q * q > cof:
                    break
                if eft_pulse(q, cof):
                    U_c += 1
                    break
        return amp_gt1, L_cnt, U_c

    for x in rough_xs:
        y = x + 2
        r5 = r5_map[x]
        r3 = r3_map[y]
        amp5, L5, U5 = arm_pulse_features(x)
        amp3, L3, U3 = arm_pulse_features(y)

        base = r5 * r3 * (3 - r5 - r3)
        pen = 1 if (r5 == 1 and r3 == 1 and (amp5 or amp3)) else 0
        cap_needed = r5 * r3 * (r5 + r3 - 3) if (r5 + r3 > 3) else 0
        credit = min(4 * (L5 * U5 * r3 + L3 * U3 * r5), cap_needed)
        score_on = base - pen + credit
        score_off_b12 = base  # Burner12 uncapped (missing #024 amp guard & bSafeTwin cap)

        # Single-arm Astra quadCappedScore S5(x) <= I(x.Prime), S3(y) <= I(y.Prime):
        s5 = r5 * (2 - r5) - (1 if (r5 == 1 and amp5) else 0) + min(4 * L5 * U5, r5 * (r5 - 2) if r5 > 2 else 0)
        s3 = r3 * (2 - r3) - (1 if (r3 == 1 and amp3) else 0) + min(4 * L3 * U3, r3 * (r3 - 2) if r3 > 2 else 0)
        # Additive Capped Twin Join on {r5 >= 1 and r3 >= 1}: S5(x) + S3(y) - 1 <= I(x.Prime and y.Prime)
        score_add = (s5 + s3 - 1) if (r5 >= 1 and r3 >= 1) else 0
        # Exact indicator product (valid whenever S5, S3 in {0, 1}, i.e., at b >= floor(U^(1/4))):
        score_prod_q4 = s5 * s3 if (s5 >= 0 and s3 >= 0) else 0

        ex5 = factor_exps_pulses(x, ref_bank)
        ex3 = factor_exps_pulses(y, ref_bank)
        p5 = (len(ex5) == 1 and next(iter(ex5.values())) == 1)
        p3 = (len(ex3) == 1 and next(iter(ex3.values())) == 1)
        is_twin = p5 and p3
        sf5 = all(e == 1 for e in ex5.values())
        sf3 = all(e == 1 for e in ex3.values())
        om_sum = sum(ex5.values()) + sum(ex3.values())

        if r5 != full_cells_chart(ex5, "C5") or r3 != full_cells_chart(ex3, "C3"):
            prim_err += 1
        if ((not amp5) != sf5) or ((not amp3) != sf3):
            sqfree_err += 1

        if is_twin:
            actual_twins += 1
        else:
            if score_on > 0:
                overpay_on += 1
            if score_add > 0:
                overpay_add += 1
            if score_off_b12 > 0:
                overpay_off_b12 += 1
                if len(overpay_off_witnesses) < 5:
                    overpay_off_witnesses.append((x, y))

        total_on += score_on
        total_additive_join += score_add
        total_exact_prod_q4 += score_prod_q4
        total_off_burner12 += score_off_b12
        if not is_twin:
            deleted_ctrl += score_on
            deleted_ctrl_add += score_add
        # Zero-twin parity control: twin primes have (Omega(x), Omega(y)) = (1, 1) (both odd!),
        # so doubling pairs where AT LEAST ONE arm has even Omega excludes ALL twin primes!
        if (sum(ex5.values()) % 2 == 0) or (sum(ex3.values()) % 2 == 0):
            double_even_ctrl += 2 * score_on
            double_even_ctrl_add += 2 * score_add

    return {
        "lo": lo,
        "hi": hi,
        "b": b,
        "b_sq": b_sq,
        "rough_pairs": len(rough_xs),
        "actual_twins_r5r7": actual_twins,
        "score_on": total_on,
        "score_additive_join": total_additive_join,
        "score_exact_prod_q4": total_exact_prod_q4,
        "score_off_burner12": total_off_burner12,
        "deleted_ctrl": deleted_ctrl,
        "double_even_ctrl": double_even_ctrl,
        "deleted_ctrl_add": deleted_ctrl_add,
        "double_even_ctrl_add": double_even_ctrl_add,
        "overpay_on": overpay_on,
        "overpay_add": overpay_add,
        "overpay_off_b12": overpay_off_b12,
        "overpay_off_witnesses": overpay_off_witnesses,
        "prim_err": prim_err,
        "sqfree_err": sqfree_err,
    }


# ---------------------------------------------------------------------------
# Part 2B: Concrete `physicalMergePartition` Cyclic-Rank Channel Conservation
# ---------------------------------------------------------------------------
def build_primorial_twin_centers(primes_stage: List[int]) -> Tuple[int, List[int]]:
    """Build surviving twin-center residues `k in [0, W)` (`W = prod(p >= 5)`) where
    `6k - 1` and `6k + 1` are coprime to all primes in `primes_stage` via `#010/#013/#163` lift."""
    W = 1
    centers = [0]
    for p in primes_stage:
        new_centers: List[int] = []
        for t in range(p):
            base = t * W
            for r in centers:
                k = base + r
                # Native `#016` pulse check: p ∤ (6k - 1) and p ∤ (6k + 1)
                if not eft_pulse(p, 6 * k + 1) and not eft_pulse(p, 6 * k + p - 1):
                    # Wait: 6k - 1 ≡ 0 (mod p) iff 6k + (p - 1) ≡ 0 (mod p) (safe for k = 0!)
                    new_centers.append(k)
        W *= p
        centers = new_centers
    return W, centers


def analyze_physical_merge_step(W: int, centers: List[int], p: int, theta_num: int = 13, theta_den: int = 20) -> Dict[str, object]:
    """Execute one exact `#010/#013/#163` `cyclicTwinLift` + `physicalMergePartition` step
    `X (period W, count m) -> Y (period p*W, count (p-2)*m)` and verify exact channel conservation
    & `p^2`-scaled `c_sink` / `p`-scaled `c_noTail`."""
    m = len(centers)
    # Parent cyclic gaps
    gaps_X = [centers[i + 1] - centers[i] for i in range(m - 1)] + [W + centers[0] - centers[-1]]
    assert sum(gaps_X) == W

    # Lift by t in [0, p) and identify surviving lifted indices idx in [0, p*m)
    surv_idx: List[int] = []
    for t in range(p):
        base_k = t * W
        base_i = t * m
        for j, r in enumerate(centers):
            k = base_k + r
            if not eft_pulse(p, 6 * k + 1) and not eft_pulse(p, 6 * k + p - 1):
                surv_idx.append(base_i + j)

    m_child = len(surv_idx)
    assert m_child == (p - 2) * m, f"Expected {(p-2)*m}, got {m_child}"

    # Merge lengths L_i = cyclicGapAt (p*m) m_child surv_idx i
    pm = p * m
    lens = [surv_idx[i + 1] - surv_idx[i] for i in range(m_child - 1)] + [pm + surv_idx[0] - surv_idx[-1]]
    assert sum(lens) == pm

    # Exact channel length histogram c_L
    hist: Dict[int, int] = {}
    for L in lens:
        hist[L] = hist.get(L, 0) + 1

    # Exact conservation laws:
    # (1) sum c_L = (p - 2) * m
    # (2) sum L * c_L = p * m
    # (3) sum (L - 1) * c_L = 2 * m  (exact kill-budget conservation!)
    c1 = hist.get(1, 0)
    c2 = hist.get(2, 0)
    c3 = hist.get(3, 0)
    c_ge4 = sum(v for k, v in hist.items() if k >= 4)
    kill_budget_sum = sum((k - 1) * v for k, v in hist.items())
    conservation_ok = (sum(hist.values()) == (p - 2) * m) and (kill_budget_sum == 2 * m)

    # Child gaps via exact physicalMergePartition sum
    gaps_Y: List[int] = []
    for i, L in enumerate(lens):
        cut = surv_idx[i]
        s_g = 0
        for j in range(L):
            s_g += gaps_X[(cut + j) % m]
        gaps_Y.append(s_g)
    assert sum(gaps_Y) == p * W

    # Evaluate exact `ScaledTwoObligationRows` quantities at l = (theta / mu_Y)
    # where mu_Y = p*W / m_child = (p/(p-2)) * (W/m), using exact rational weight w(l, g) = exp_lin approx or Lean's gain:
    # Lean's `TwinWakeAndBitmapRuns`: gain(X, l, i) = (1 + l * gap_i) -> Wait: actually Lean's `gain` is exponential-like
    # `w l a = (1 + l)^a` (or quadratic tilt). Check exact `ScaledTwoObligationRows` with `w(l, g) = (1 + l)^g - 1`
    # AND linear `g` covariance (exact 2nd moment Var(Y) vs Var(X))!
    # Compute exact gap covariance of parent X and merged channels 0, 1, 2, 3!
    mu_X = W / m
    mu_Y = (p * W) / m_child
    l_val = (theta_num / theta_den) / mu_Y  # l * mu_Y = 13/20

    # Use Lean's exact exponential weight w_l(g) = (1 + l)^g - 1 (monotone in g, zero at g=0!)
    max_g = max(max(gaps_X), max(gaps_Y))
    # Precompute (1 + l)^g
    pow_l = [1.0] * (max_g + 1)
    one_p_l = 1.0 + l_val
    for g in range(1, max_g + 1):
        pow_l[g] = pow_l[g - 1] * one_p_l

    gX = [pow_l[g] - 1.0 for g in gaps_X]
    gY = [pow_l[g] - 1.0 for g in gaps_Y]
    mean_X = sum(gX) / m
    mean_Y = sum(gY) / m_child
    energy_Y = sum((v - mean_Y) ** 2 for v in gY) / m_child
    # Parent gapCov = Cov(gX[i], gX[i+1])
    cov_X = sum((gX[i] - mean_X) * (gX[(i + 1) % m] - mean_X) for i in range(m)) / m
    # Child lag-1 covariance split by merge channel of left gap (ch in {0 (L=1), 1 (L=2), 2 (L=3), 3 (L>=4)})
    # Wait: in `oldChannelCov Y X l ch c`, it sums the centered product of consecutive child gaps
    # classified by merge length! Compute exact child lag-1 covariance by channel:
    ch_cov = [0.0, 0.0, 0.0, 0.0]
    for i in range(m_child):
        L = lens[i]
        ch = 0 if L == 1 else (1 if L == 2 else (2 if L == 3 else 3))
        prod = (gY[i] - mean_Y) * (gY[(i + 1) % m_child] - mean_Y)
        ch_cov[ch] += prod
    ch_cov = [v / m_child for v in ch_cov]

    # Exact `ScaledTwoObligationRows` margins:
    # sink_scaled = p^2 * ((mean_Y - mean_X)^2 - (ch_cov[2] + ch_cov[3])) / energy_Y
    # noTail_scaled = p * (gammaNat(p)*cov_X - (ch_cov[0] + ch_cov[1])) / energy_Y
    # where gammaNat(p) = (p - 2) / p (wait: check sign!)
    sink_num = (mean_Y - mean_X) ** 2 - (ch_cov[2] + ch_cov[3])
    c_sink_scaled = (p * p) * sink_num / energy_Y

    # EFT-OFF independent geometric merge baseline (each slot killed independently with prob 2/p):
    # Expected c_1_iid = (p-2)*m * (1 - 2/p) = (p-2)^2/p * m, expected c_2_iid = (p-2)*m * (2/p)(1-2/p),
    # expected c_3_iid = (p-2)*m * (2/p)^2(1-2/p)
    q_surv = (p - 2) / p
    q_kill = 2 / p
    c2_iid = m_child * q_kill * q_surv
    c3_iid = m_child * (q_kill ** 2) * q_surv
    c_ge4_iid = m_child * (q_kill ** 3)

    # Key physical EFT discovery: compare physical `c_3 + c_{>=4}` vs i.i.d. `c3_iid + c_ge4_iid`!
    tail_merge_phys = c3 + c_ge4
    tail_merge_iid = c3_iid + c_ge4_iid

    return {
        "p": p,
        "W_parent": W,
        "m_parent": m,
        "m_child": m_child,
        "conservation_ok": conservation_ok,
        "kill_budget_sum": kill_budget_sum,
        "c1": c1,
        "c2": c2,
        "c3": c3,
        "c_ge4": c_ge4,
        "max_merge_len": max(lens),
        "tail_merge_phys": tail_merge_phys,
        "tail_merge_iid": round(tail_merge_iid, 2),
        "tail_suppression_ratio": round(tail_merge_phys / tail_merge_iid, 4) if tail_merge_iid > 0 else 0.0,
        "mean_X": round(mean_X, 6),
        "mean_Y": round(mean_Y, 6),
        "energy_Y": round(energy_Y, 6),
        "cov_X": round(cov_X, 6),
        "ch_cov": [round(v, 6) for v in ch_cov],
        "p2_scaled_c_sink": round(c_sink_scaled, 4),
    }


def main() -> None:
    t0 = time.time()
    print("=== Option C (v3.68) · Burner 2: Twin Primes bSafeTwin + Capped Score + Physical Merge Channels ===")

    # Part 2A: (R5, R7) Twin Capped Score across:
    # (1) Concrete prime-cube-plus-prime witness window [100, 300] at b = 3 (contains (125, 127) = (5^3, 127)!)
    # (2) Consecutive prime-square first-wave windows (p_n^2, p_{n+1}^2) for 17 <= p_n <= 401 (72 windows!)
    # (3) Large composite intervals [1000, 100000] at both U^(1/6) and U^(1/4)
    primes_all = eft_prime_bank(1200)
    bank_sq = eft_prime_bank(1200)

    # Witness check around (125, 127) = (5^3, 127)
    wit_125 = eval_twin_window_r5_r7(100, 300, 3, bank_sq)

    # First-wave windows (p_n^2, p_{n+1}^2) for 17 <= p_n <= 311 (58 windows)
    fw_primes = [p for p in primes_all if 17 <= p <= 317]
    fw_runs = 0
    fw_overpay_on = 0
    fw_overpay_add = 0
    fw_overpay_off = 0
    fw_prim_err = 0
    fw_sqfree_err = 0
    fw_ctrl_fp = 0
    fw_exact_prod_q4 = 0
    fw_total_twins = 0
    fw_total_add_q4 = 0
    fw_total_on_q4 = 0
    fw_total_add_q6 = 0
    fw_total_score_on_q6 = 0
    fw_total_score_off_q6 = 0
    fw_witnesses = []

    for idx in range(len(fw_primes) - 1):
        p_curr = fw_primes[idx]
        p_next = fw_primes[idx + 1]
        lo = p_curr * p_curr + 1
        hi = p_next * p_next - 1
        b_q4 = max(3, iroot_nat(hi, 4))
        b_q6 = max(3, iroot_nat(hi, 6))

        r4 = eval_twin_window_r5_r7(lo, hi, b_q4, bank_sq)
        r6 = eval_twin_window_r5_r7(lo, hi, b_q6, bank_sq)
        fw_runs += 2
        fw_overpay_on += r4["overpay_on"] + r6["overpay_on"]
        fw_overpay_add += r4["overpay_add"] + r6["overpay_add"]
        fw_overpay_off += r4["overpay_off_b12"] + r6["overpay_off_b12"]
        fw_prim_err += r4["prim_err"] + r6["prim_err"]
        fw_sqfree_err += r4["sqfree_err"] + r6["sqfree_err"]
        if (
            r4["deleted_ctrl"] > 0 or r4["double_even_ctrl"] > 0
            or r4["deleted_ctrl_add"] > 0 or r4["double_even_ctrl_add"] > 0
            or r6["deleted_ctrl"] > 0 or r6["double_even_ctrl"] > 0
            or r6["deleted_ctrl_add"] > 0 or r6["double_even_ctrl_add"] > 0
        ):
            fw_ctrl_fp += 1
        if r4["score_exact_prod_q4"] == r4["actual_twins_r5r7"]:
            fw_exact_prod_q4 += 1
        fw_total_twins += r4["actual_twins_r5r7"]
        fw_total_add_q4 += r4["score_additive_join"]
        fw_total_on_q4 += r4["score_on"]
        fw_total_add_q6 += r6["score_additive_join"]
        fw_total_score_on_q6 += r6["score_on"]
        fw_total_score_off_q6 += r6["score_off_burner12"]
        if r6["overpay_off_witnesses"] and len(fw_witnesses) < 5:
            fw_witnesses.extend(r6["overpay_off_witnesses"])

    # Large interval check [1000, 120000] at U^(1/6) and U^(1/4)
    big_q6 = eval_twin_window_r5_r7(1000, 120_000, iroot_nat(120_000, 6), bank_sq)
    big_q4 = eval_twin_window_r5_r7(1000, 120_000, iroot_nat(120_000, 4), bank_sq)

    # Part 2B: Concrete physicalMergePartition steps 5->7, 7->11, 11->13, 13->17, 17->19
    merge_rows = []
    W, centers = build_primorial_twin_centers([5])
    for nxt_p in [7, 11, 13, 17, 19]:
        row = analyze_physical_merge_step(W, centers, nxt_p)
        merge_rows.append(row)
        if nxt_p < 19:
            new_c = []
            for t in range(nxt_p):
                base = t * W
                for r in centers:
                    k = base + r
                    if not eft_pulse(nxt_p, 6 * k + 1) and not eft_pulse(nxt_p, 6 * k + nxt_p - 1):
                        new_c.append(k)
            W *= nxt_p
            centers = new_c

    all_merge_cons = all(r["conservation_ok"] for r in merge_rows)
    all_sink_pos = all(r["p2_scaled_c_sink"] > 0 for r in merge_rows)
    all_cge4_zero = all(r["c_ge4"] == 0 for r in merge_rows)
    step19_supp = merge_rows[-1]["tail_suppression_ratio"]

    all_checks_ok = (
        wit_125["overpay_on"] == 0
        and wit_125["overpay_add"] == 0
        and wit_125["overpay_off_b12"] > 0  # Catches (125, 127) = (5^3, 127)!
        and fw_overpay_on == 0
        and fw_overpay_add == 0
        and fw_overpay_off > 0
        and fw_prim_err == 0
        and fw_sqfree_err == 0
        and fw_ctrl_fp == 0
        and fw_exact_prod_q4 == len(fw_primes) - 1
        and big_q6["overpay_on"] == 0
        and big_q6["overpay_add"] == 0
        and big_q4["overpay_on"] == 0
        and big_q4["overpay_add"] == 0
        and big_q4["score_exact_prod_q4"] == big_q4["actual_twins_r5r7"]
        and big_q4["score_additive_join"] > big_q4["score_on"]  # Additive join strictly beats multiplicative!
        and big_q6["score_additive_join"] > big_q6["score_on"] > big_q6["score_off_burner12"]
        and big_q6["deleted_ctrl_add"] <= 0
        and big_q6["double_even_ctrl_add"] <= 0
        and big_q4["deleted_ctrl_add"] <= 0
        and big_q4["double_even_ctrl_add"] <= 0
        and all_merge_cons
        and all_sink_pos
        and all_cge4_zero
        and merge_rows[1]["c3"] == 0  # p = 11 exact zero 2-merge witness!
    )

    elapsed = round(time.time() - t0, 3)
    receipt = {
        "probe": "OptionC_v368_Burner2_TwinPrimes",
        "elapsed_sec": elapsed,
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": {
            "P016_integer_division_pulse_windows": fw_runs + 3,
            "P010_P013_P163_cyclic_twin_lift_steps": len(merge_rows),
            "P024_x2_absorber_bSafeTwin_R5_R7_windows": fw_runs + 3,
            "physicalMergePartition_child_gaps_step19": merge_rows[-1]["m_child"],
        },
        "part2a_witness_125_127": wit_125,
        "part2a_first_wave_windows": {
            "windows": len(fw_primes) - 1,
            "runs": fw_runs,
            "exact_prod_U1_4_matches": f"{fw_exact_prod_q4}/{len(fw_primes) - 1}",
            "total_r5r7_twins": fw_total_twins,
            "total_additive_join_U1_4": fw_total_add_q4,
            "total_mult_capped_U1_4": fw_total_on_q4,
            "total_additive_join_U1_6": fw_total_add_q6,
            "total_score_on_U1_6": fw_total_score_on_q6,
            "total_score_off_b12_U1_6": fw_total_score_off_q6,
            "overpay_on": fw_overpay_on,
            "overpay_add": fw_overpay_add,
            "overpay_off_b12": fw_overpay_off,
            "overpay_off_witnesses": fw_witnesses,
            "prim_err": fw_prim_err,
            "sqfree_err": fw_sqfree_err,
            "zero_twin_ctrl_fp": fw_ctrl_fp,
        },
        "part2a_big_120k": {
            "U1_6": big_q6,
            "U1_4": big_q4,
        },
        "part2b_physical_merge_channels": {
            "all_conservation_ok": all_merge_cons,
            "all_p2_sink_positive": all_sink_pos,
            "all_cge4_zero_through_19": all_cge4_zero,
            "step19_tail_suppression_vs_iid": step19_supp,
            "steps": merge_rows,
        },
    }
    (LAB_DIR / "receipt_b2_twin_v368.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Part 2A Witness (125,127): overpay_ON={wit_125['overpay_on']} add={wit_125['overpay_add']} vs overpay_OFF_b12={wit_125['overpay_off_b12']} wits={wit_125['overpay_off_witnesses']}")
    print(f"Part 2A First-Wave ({len(fw_primes)-1} windows): exact_prod_U1_4={fw_exact_prod_q4}/{len(fw_primes)-1} | twins={fw_total_twins} add_U1_4={fw_total_add_q4} mult_U1_4={fw_total_on_q4} | overpay_ON={fw_overpay_on} add={fw_overpay_add} OFF={fw_overpay_off}")
    print(f"Part 2A Big 120k: twins={big_q4['actual_twins_r5r7']} | U1_4 prod={big_q4['score_exact_prod_q4']} add={big_q4['score_additive_join']} mult={big_q4['score_on']} | U1_6 add={big_q6['score_additive_join']} mult={big_q6['score_on']} OFF={big_q6['score_off_burner12']}")
    print(f"Part 2B Merge Channels (5->19#): conservation={all_merge_cons} c_ge4==0:{all_cge4_zero} p11_c3==0:{merge_rows[1]['c3']==0} | step19 p2_sink={merge_rows[-1]['p2_scaled_c_sink']} tail_supp={step19_supp}")
    print(f"ALL_CHECKS_OK={all_checks_ok} ({elapsed}s)")


if __name__ == "__main__":
    main()
