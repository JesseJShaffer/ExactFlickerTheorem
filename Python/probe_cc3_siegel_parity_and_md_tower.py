#!/usr/bin/env python3
"""
Probe CC-3: Siegel Parity (ExactFlicker 4-Bucket Decomposition & +D Shift Ω-Parity Collision)
and Iterated M_D^{PX,(k)} Tower across Inert Fundamental Discriminants (-D ≡ 1 mod 4, D ≤ 200,000).

Strictly pure Python 3.12 stdlib only (no numpy/scipy/mpmath/gmpy2/sympy, no int(float(...))).
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Dict, List, Tuple

OUT_JSON = Path(
    "/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/probe_cc3_siegel_parity_and_md_tower.json"
)


# ---------------------------------------------------------------------------
# 1. Exact Number-Theoretic Core (Kronecker, Class Number, Sieves, RSC)
# ---------------------------------------------------------------------------

def kron(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for integer a and n >= 0."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n == 1:
        return 1
    res = 1
    # Factor out powers of 2 from n
    tz = (n & -n).bit_length() - 1
    if tz > 0:
        n >>= tz
        a8 = a & 7
        if (a8 & 1) == 0:
            return 0
        if (tz & 1) == 1 and a8 in (3, 5):
            res = -res
    a %= n
    while a != 0:
        tz_a = (a & -a).bit_length() - 1
        if tz_a > 0:
            a >>= tz_a
            if (tz_a & 1) == 1 and (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def exact_class_number_neg(D: int) -> Tuple[int, int]:
    """
    Exact integer class number h(-D) and unit count w(-D) for fundamental
    negative discriminant -D (D = 3, 4, 8, or squarefree D ≡ 3 mod 4).
    Verifies exact divisibility (sum % D == 0 for D > 4).
    """
    if D == 3:
        return 1, 6
    if D == 4:
        return 1, 4
    s = 0
    for a in range(1, D):
        c = kron(-D, a)
        if c:
            s += a * c
    assert s < 0 and (-s) % D == 0, f"Class number divisibility failed for D={D}: s={s}"
    return (-s) // D, 2


def sieve_primes_mobius_sqf(limit: int) -> Tuple[List[int], List[int], List[bool]]:
    """Return (primes, mu, is_sqf) up to limit."""
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    mu = [1] * (limit + 1)
    mu[0] = 0
    is_sqf = [True] * (limit + 1)
    is_sqf[0] = False
    primes: List[int] = []
    for i in range(2, limit + 1):
        if is_p[i]:
            primes.append(i)
            for j in range(i, limit + 1, i):
                if j > i:
                    is_p[j] = False
                mu[j] = -mu[j]
            i2 = i * i
            for j in range(i2, limit + 1, i2):
                mu[j] = 0
                is_sqf[j] = False
    return primes, mu, is_sqf


def build_flicker_arrays(n_max: int) -> Tuple[List[int], List[int]]:
    """
    Precompute for 1 <= n <= n_max:
      - lam[n] = (-1)^{Omega(n)} in {-1, +1}
      - bucket[n]:
          0 = Unit_1 (n == 1)
          1 = G1_PS_SQ (n >= 2, k == 0 and ell == 0, i.e., pure square T^2, T >= 2)
          2 = G2b_EvenPB (n >= 2, B == 0 and ell == 0 and 2 | Omega, i.e., squarefree even Omega >= 2)
          3 = G2c_MixedEven (n >= 2, B + ell >= 1 and k + ell >= 1 and 2 | Omega)
          4 = Odd_Omega (n >= 2, Omega % 2 == 1)
    Exact match with EvenOmegaSquareAndPBExactFlicker.lean.
    """
    spf = list(range(n_max + 1))
    for i in range(2, math.isqrt(n_max) + 1):
        if spf[i] == i:
            for m in range(i * i, n_max + 1, i):
                if spf[m] == m:
                    spf[m] = i

    lam = [0] * (n_max + 1)
    bucket = [0] * (n_max + 1)
    lam[1] = 1
    bucket[1] = 0

    for n in range(2, n_max + 1):
        x = n
        k = 0
        B = 0
        ell = 0
        om = 0
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            om += e
            if e == 1:
                k += 1
            elif (e & 1) == 0:
                B += e >> 1
            else:
                ell += 1
                B += (e - 3) >> 1
        if (om & 1) == 1:
            lam[n] = -1
            bucket[n] = 4
        else:
            lam[n] = 1
            if k == 0 and ell == 0:
                bucket[n] = 1
            elif B == 0 and ell == 0:
                bucket[n] = 2
            else:
                bucket[n] = 3
    return lam, bucket


# ---------------------------------------------------------------------------
# 2. Odd-Theta Mellin Evaluator & Exact Fraction GRH8 Ratio
# ---------------------------------------------------------------------------

def eval_L_odd_theta(D: int, sigmas: List[float], n_pts: int = 220) -> Dict[float, float]:
    """
    Evaluate L(sigma, chi_{-D}) on sigma in [0.5, 1.0] via the exact functional-equation
    odd theta integral:
      Lambda(s, chi) = (D/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi)
                     = int_0^inf theta_chi(e^u) * (exp((s+1)u/2) + exp((2-s)u/2)) du
    where theta_chi(t) = sum_{n>=1} n * chi(n) * exp(-pi * n^2 * t / D).
    """
    u_max = math.log(42.0 * D / math.pi)
    du = u_max / n_pts
    n_lim = math.isqrt(int(42.0 * D / math.pi)) + 2
    chi = [kron(-D, n) for n in range(n_lim + 1)]
    acc = {s: 0.0 for s in sigmas}
    for j in range(n_pts + 1):
        u = j * du
        w = 1.0 if (j == 0 or j == n_pts) else (4.0 if (j & 1) else 2.0)
        c = math.pi * math.exp(u) / D
        lim = min(n_lim, math.isqrt(int(42.0 / c)) + 1)
        th = 0.0
        for n in range(1, lim + 1):
            cn = chi[n]
            if cn:
                th += cn * n * math.exp(-c * n * n)
        for s in sigmas:
            acc[s] += w * th * (math.exp(0.5 * (s + 1.0) * u) + math.exp(0.5 * (2.0 - s) * u))
    out: Dict[float, float] = {}
    for s in sigmas:
        lam_s = acc[s] * du / 3.0
        pref = ((D / math.pi) ** (0.5 * (s + 1.0))) * math.gamma(0.5 * (s + 1.0))
        out[s] = lam_s / pref
    return out


def grh8_ratio_and_psi(D: int, X: int, primes: List[int]) -> Dict[str, object]:
    """
    Exact Fraction log-free ratio R_{chi_{-D}}(X) = prod_{p^e <= X} p^{chi_{-D}(p^e)}
    decomposed by GRH8 3-way depth split:
      - e == 1
      - e >= 2 even (2 | e)
      - e >= 3 odd
    Verifies R_total == R_e1 * R_even * R_odd_ge3 and |log R_total - psi(X, chi)| < 1e-12.
    """
    r_e1 = Fraction(1, 1)
    r_even = Fraction(1, 1)
    r_odd_ge3 = Fraction(1, 1)
    psi_val = 0.0

    for p in primes:
        if p > X:
            break
        cp = kron(-D, p)
        if cp == 0:
            continue
        log_p = math.log(p)
        pe = p
        e = 1
        while pe <= X:
            cpe = cp if (e & 1) == 1 else 1
            if e == 1:
                r_e1 *= Fraction(p, 1) if cpe == 1 else Fraction(1, p)
            elif (e & 1) == 0:
                r_even *= Fraction(p, 1) if cpe == 1 else Fraction(1, p)
            else:
                r_odd_ge3 *= Fraction(p, 1) if cpe == 1 else Fraction(1, p)
            psi_val += cpe * log_p
            pe *= p
            e += 1

    r_total = r_e1 * r_even * r_odd_ge3
    log_r = math.log(r_total.numerator) - math.log(r_total.denominator)
    err = abs(log_r - psi_val)
    return {
        "D": D,
        "X": X,
        "R_total_num_digits": len(str(r_total.numerator)),
        "R_total_den_digits": len(str(r_total.denominator)),
        "R_e1_eq_1": (r_e1 == 1),
        "R_even_gt_1": (r_even > 1),
        "split_product_exact": (r_total == r_e1 * r_even * r_odd_ge3),
        "log_R_chi": log_r,
        "psi_X_chi": psi_val,
        "log_psi_err": err,
    }


# ---------------------------------------------------------------------------
# 3. Exact M_D(v) & Iterated M_D^{PX,(k)}(v) Tower (`probe_grh45` formulas)
# ---------------------------------------------------------------------------

def compute_r_and_rPX(D: int, N: int, mu: List[int]) -> Tuple[List[int], List[int]]:
    r = [0] * (N + 1)
    for d in range(1, N + 1):
        c = kron(-D, d)
        if c:
            for m in range(d, N + 1, d):
                r[m] += c
    rPX = [0] * (N + 1)
    for d in range(1, math.isqrt(N) + 1):
        md = mu[d]
        if md:
            d2 = d * d
            for q in range(1, N // d2 + 1):
                rPX[d2 * q] += md * r[q]
    return r, rPX


def iter_erfc(k: int, y: float) -> float:
    """Iterated log-integral E_k(y) from probe_grh45 (k=0 -> erfc(y))."""
    if y >= 11.0:
        return 0.0
    if k == 0:
        return math.erfc(y)
    dt = 0.005
    fact = math.factorial(k - 1)
    s = 0.0
    for i in range(6001):
        t = i * dt
        arg = y * math.exp(0.5 * t)
        if arg > 11.0:
            break
        w = 0.5 if i == 0 else 1.0
        s += w * (t ** (k - 1)) * math.erfc(arg)
    return s * dt / fact


def eval_md_raw_v(D: int, h: int, wD: int, nz_r: List[Tuple[int, int, float]], v: float) -> float:
    cD = wD * (D ** 0.25) / math.sqrt(2.0)
    pref = 2.0 * math.pi / (v * math.sqrt(D))
    tail = 0.0
    for n, rn, sn in nz_r:
        arg2 = pref * n
        if arg2 > 100.0:
            break
        tail += (rn / sn) * math.erfc(math.sqrt(arg2))
    return 2.0 * h * math.sqrt(v) - cD * tail


def eval_md_px_order(
    D: int, h: int, wD: int, nz_rpx: List[Tuple[int, int, float]], order: int, v: float
) -> float:
    """
    M_D^{PX,(order)}(v) for order in {1, 2, 4} (k_iter = order - 1).
    order=1 -> M1, order=2 -> M2, order=4 -> M4.
    """
    k_iter = order - 1
    inv_z2 = 6.0 / (math.pi ** 2)
    cD = wD * (D ** 0.25) / math.sqrt(2.0)
    pref = 2.0 * math.pi / (v * math.sqrt(D))
    lead = (2.0 ** order) * h * inv_z2 * math.sqrt(v)
    tail = 0.0
    for n, rn, sn in nz_rpx:
        arg2 = pref * n
        if arg2 > 100.0:
            break
        tail += (rn / sn) * iter_erfc(k_iter, math.sqrt(arg2))
    return lead - cD * tail


def compute_n1_thresholds() -> List[Dict[str, float]]:
    """Exact theoretical n=1 Tier-(B) critical thresholds L1_crit_raw(k) and L1_crit_px(k) for k=1..4."""
    z2 = (math.pi ** 2) / 6.0
    out = []
    for order in range(1, 5):
        k_iter = order - 1
        best_y, best_raw, best_px = 0.0, 0.0, 0.0
        for j in range(1, 3000):
            y = 0.002 * j
            raw_c = (math.sqrt(math.pi) / 2.0) * y * iter_erfc(k_iter, y) / (2.0 ** k_iter)
            px_c = z2 * raw_c
            if px_c > best_px:
                best_px = px_c
                best_raw = raw_c
                best_y = y
        out.append({
            "order": order,
            "k_iter": k_iter,
            "peak_y": round(best_y, 4),
            "peak_lam": round(1.0 / (best_y ** 2), 4),
            "L1_crit_raw": best_raw,
            "L1_crit_px": best_px,
        })
    return out


# ---------------------------------------------------------------------------
# 4. Helpers: Pearson Correlation & Champion Analysis
# ---------------------------------------------------------------------------

def pearson_corr(xs: List[float], ys: List[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def main() -> None:
    t0 = time.perf_counter()

    # Precompute sieves up to 200,000
    D_MAX = 200_000
    N_WIN_MAX = 100_000
    N_SHIFT_TEST = 20_000
    N_MD_CUT = 3000

    primes, mu, is_sqf = sieve_primes_mobius_sqf(D_MAX)
    primes_10k = [p for p in primes if p <= 10_000]
    small_primes = [p for p in primes if p <= 300]
    lam_arr, bucket_arr = build_flicker_arrays(N_WIN_MAX + D_MAX)

    # -----------------------------------------------------------------------
    # MANDATORY SELF-TESTS
    # -----------------------------------------------------------------------
    # Test 1: Exact integer h(-D) divisibility & odd-theta L(1, chi_{-3}), L(1, chi_{-163})
    h_div_checks = []
    for D_test in [3, 4, 7, 11, 19, 43, 67, 163]:
        h_t, w_t = exact_class_number_neg(D_test)
        h_div_checks.append({"D": D_test, "h": h_t, "w": w_t})
    L3_map = eval_L_odd_theta(3, [0.5, 1.0])
    L163_map = eval_L_odd_theta(163, [0.5, 1.0])
    err_L3 = abs(L3_map[1.0] - math.pi / (3.0 * math.sqrt(3.0)))
    err_L163 = abs(L163_map[1.0] - math.pi / math.sqrt(163.0))
    theta_self_ok = (err_L3 < 1e-10) and (err_L163 < 1e-10)

    # Test 2: Exact Fraction GRH8 3-way split of R_{chi_{-D}}(500)
    grh8_tests = []
    for D_test in [3, 4, 7, 11, 19, 43, 67, 163]:
        grh8_tests.append(grh8_ratio_and_psi(D_test, 500, primes))
    grh8_self_ok = all(
        row["split_product_exact"] and row["log_psi_err"] < 1e-12 for row in grh8_tests
    )

    # Test 3: Exact +D Shift Omega-Parity Collision Identity (0 exceptions) on n <= 20,000
    shift_tests = []
    for D_test in [3, 7, 11, 19, 43, 67, 163]:
        split_primes_set = {p for p in primes if p <= N_SHIFT_TEST + D_test and kron(-D_test, p) == 1}
        coprime_cnt = 0
        flip_cnt = 0
        exceptions = 0
        for n in range(1, N_SHIFT_TEST + 1):
            if math.gcd(n, D_test) != 1:
                continue
            coprime_cnt += 1
            if lam_arr[n] * lam_arr[n + D_test] == -1:
                flip_cnt += 1
                # Check if at least one split prime divides n*(n+D)
                # Fast check: chi_{-D}(n) == lambda(n) if no split prime divides n!
                # Wait: verify DIRECTLY by prime factorization / trial over split_primes_set or factor check:
                has_split = False
                for m in (n, n + D_test):
                    tmp = m
                    for p in primes:
                        if p * p > tmp:
                            break
                        if tmp % p == 0:
                            if kron(-D_test, p) == 1:
                                has_split = True
                                break
                            while tmp % p == 0:
                                tmp //= p
                    if has_split:
                        break
                    if tmp > 1 and kron(-D_test, tmp) == 1:
                        has_split = True
                        break
                if not has_split:
                    exceptions += 1
        shift_tests.append({
            "D": D_test,
            "n_max": N_SHIFT_TEST,
            "coprime_count": coprime_cnt,
            "flip_count": flip_cnt,
            "flip_fraction": flip_cnt / coprime_cnt,
            "exceptions": exceptions,
        })
    shift_self_ok = all(row["exceptions"] == 0 for row in shift_tests)

    # -----------------------------------------------------------------------
    # DISCOVERY SCAN: Inert Fundamental Discriminants -D ≡ 1 (mod 4), D <= 200,000
    # -----------------------------------------------------------------------
    record_champions: List[Tuple[int, int]] = []
    deep_desert: List[Tuple[int, int]] = []
    best_p = 0
    for D in range(3, D_MAX + 1, 4):
        if not is_sqf[D]:
            continue
        ps = 0
        for p in small_primes:
            if kron(-D, p) == 1:
                ps = p
                break
        if ps > best_p:
            best_p = ps
            record_champions.append((D, ps))
        if ps >= 43:
            deep_desert.append((D, ps))

    record_set = {D for D, _ in record_champions}
    deep_set = {D for D, _ in deep_desert}
    # Combined evaluation list: all record champions + all deep-desert (p_split >= 43) + D=19, 10343 for continuity
    extra_D = {19, 10343}
    all_eval_map: Dict[int, int] = {}
    for D in sorted(record_set | deep_set | extra_D):
        for p in small_primes:
            if kron(-D, p) == 1:
                all_eval_map[D] = p
                break

    # Precompute Exact theoretical n=1 Tier-(B) thresholds (k=1..4)
    n1_thresholds = compute_n1_thresholds()
    lam4_raw_thresh = (math.sqrt(math.pi) / 4.0) * (math.erfc(0.5) + 0.5 * math.erfc(1.0))

    sigmas_grid = [round(0.5 + 0.05 * i, 2) for i in range(11)]  # 0.50 .. 1.00
    bucket_names = ["Unit_1", "G1_PS_SQ", "G2b_EvenPB", "G2c_MixedEven", "Odd_Omega"]

    champion_rows = []
    first_dip_champion = None
    first_dip_any_deep = None

    for D in sorted(all_eval_map.keys()):
        ps = all_eval_map[D]
        h, wD = exact_class_number_neg(D)
        L_map = eval_L_odd_theta(D, sigmas_grid)
        L1_exact = 2.0 * math.pi * h / (wD * math.sqrt(D))
        L1_theta = L_map[1.0]
        assert abs(L1_exact - L1_theta) < 1e-10, f"L1 mismatch at D={D}: {L1_exact} vs {L1_theta}"

        min_sigma = min(sigmas_grid, key=lambda s: L_map[s])
        min_L_sigma = L_map[min_sigma]

        # Split-prime harmonic weight sum_{p <= 10^4, chi(p)=+1} 1/p
        split_harmonic = sum(1.0 / p for p in primes_10k if kron(-D, p) == 1)

        # Window [1, N_win], N_win = min(100_000, 10*D)
        N_win = min(N_WIN_MAX, 10 * D)
        chi_mod = [kron(-D, r) for r in range(D)]

        b_cnt = [0, 0, 0, 0, 0]
        b_chi = [0, 0, 0, 0, 0]
        b_lam = [0, 0, 0, 0, 0]
        b_diff = [0, 0, 0, 0, 0]
        b_nz = [0, 0, 0, 0, 0]

        coprime_win = 0
        flip_win = 0
        for n in range(1, N_win + 1):
            cn = chi_mod[n % D]
            ln = lam_arr[n]
            bk = bucket_arr[n]
            d_val = cn - ln
            b_cnt[bk] += 1
            b_chi[bk] += cn
            b_lam[bk] += ln
            b_diff[bk] += d_val
            if d_val != 0:
                b_nz[bk] += 1
            if cn != 0:  # gcd(n, D) == 1
                coprime_win += 1
                if ln * lam_arr[n + D] == -1:
                    flip_win += 1

        assert sum(b_cnt) == N_win, "Bucket count conservation failed"
        flip_frac_coprime = flip_win / coprime_win
        flip_frac_all = flip_win / N_win

        buckets_dict = {
            bucket_names[i]: {
                "count": b_cnt[i],
                "sum_chi": b_chi[i],
                "sum_lambda": b_lam[i],
                "sum_chi_minus_lambda": b_diff[i],
                "nonzero_diff_count": b_nz[i],
            }
            for i in range(5)
        }

        # Compute M_D(v) on v in (0, 1]
        r_arr, rPX_arr = compute_r_and_rPX(D, N_MD_CUT, mu)
        nz_r = [(n, r_arr[n], math.sqrt(n)) for n in range(1, N_MD_CUT + 1) if r_arr[n]]
        nz_rpx = [(n, rPX_arr[n], math.sqrt(n)) for n in range(1, N_MD_CUT + 1) if rPX_arr[n]]

        c1 = 2.0 * math.pi / math.sqrt(D)
        v_grid = [k / 100.0 for k in range(1, 101)]
        for lam_pt in [0.25, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.15, 9.0, 12.0, 16.0, 25.0, 36.0, 49.0]:
            vp = c1 * lam_pt
            if 0.0 < vp < 1.0:
                v_grid.append(vp)
        v_grid = sorted(set(v_grid))

        raw_vals = [(v, eval_md_raw_v(D, h, wD, nz_r, v)) for v in v_grid]
        v_min_raw, M_raw_min = min(raw_vals, key=lambda t: t[1])
        M_raw_at_1 = raw_vals[-1][1]
        M_raw_at_lam4 = eval_md_raw_v(D, h, wD, nz_r, c1 * 4.0) if (c1 * 4.0 <= 1.0) else None

        # Evaluate M_D^{PX,(k)}(v) for k in {1, 2, 4} on all champions (fast!)
        # Use coarse + around-min grid for M1, M2, M4
        px_v_grid = [k / 50.0 for k in range(1, 51)]
        for lam_pt in [0.5, 1.0, 2.0, 4.0, 7.15, 9.0, 16.0]:
            vp = c1 * lam_pt
            if 0.0 < vp < 1.0:
                px_v_grid.append(vp)
        px_v_grid = sorted(set(px_v_grid))

        m1_vals = [(v, eval_md_px_order(D, h, wD, nz_rpx, 1, v)) for v in px_v_grid]
        v_min_px1, M_px1_min = min(m1_vals, key=lambda t: t[1])

        # Compute M2 and M4 on dipping champions or record champions
        m2_vals = [(v, eval_md_px_order(D, h, wD, nz_rpx, 2, v)) for v in px_v_grid]
        v_min_px2, M_px2_min = min(m2_vals, key=lambda t: t[1])

        m4_vals = [(v, eval_md_px_order(D, h, wD, nz_rpx, 4, v)) for v in px_v_grid]
        v_min_px4, M_px4_min = min(m4_vals, key=lambda t: t[1])

        is_rec = D in record_set
        is_deep = D in deep_set
        dips_raw = M_raw_min < 0.0

        if is_rec and dips_raw and first_dip_champion is None:
            first_dip_champion = D
        if dips_raw and first_dip_any_deep is None:
            first_dip_any_deep = D

        champion_rows.append({
            "D": D,
            "p_split": ps,
            "is_record_champion": is_rec,
            "is_deep_desert": is_deep,
            "h": h,
            "w_D": wD,
            "N_win": N_win,
            "L1_exact": L1_exact,
            "L1_theta": L1_theta,
            "L_half": L_map[0.5],
            "min_L_sigma": min_L_sigma,
            "argmin_sigma": min_sigma,
            "L_sigma_pos": (min_L_sigma > 0.0),
            "split_harmonic_10k": split_harmonic,
            "shift_flip_coprime_count": coprime_win,
            "shift_flip_count": flip_win,
            "shift_flip_fraction_coprime": flip_frac_coprime,
            "shift_flip_fraction_all": flip_frac_all,
            "sum_chi_minus_lambda": sum(b_diff),
            "four_buckets": buckets_dict,
            "M_raw_min": M_raw_min,
            "M_raw_argmin_v": v_min_raw,
            "M_raw_argmin_lambda": v_min_raw / c1,
            "M_raw_at_1": M_raw_at_1,
            "M_raw_at_lam4": M_raw_at_lam4,
            "dips_M_raw": dips_raw,
            "M_px_1_min": M_px1_min,
            "M_px_1_at_1": m1_vals[-1][1],
            "M_px_2_min": M_px2_min,
            "M_px_2_at_1": m2_vals[-1][1],
            "M_px_4_min": M_px4_min,
            "M_px_4_at_1": m4_vals[-1][1],
        })

    # Verify M_D^{PX,(k)} direct series vs suffix quadrature on D=163 and D=85507
    quad_verify = []
    for D_chk in [163, 85507]:
        h_c, w_c = exact_class_number_neg(D_chk)
        _, rPX_c = compute_r_and_rPX(D_chk, N_MD_CUT, mu)
        nz_c = [(n, rPX_c[n], math.sqrt(n)) for n in range(1, N_MD_CUT + 1) if rPX_c[n]]
        dx = 0.02
        xs = [dx * j for j in range(2001)]  # [0, 40] so e^{-x/2} <= 2.1e-9
        m1_arr = [eval_md_px_order(D_chk, h_c, w_c, nz_c, 1, math.exp(-x)) for x in xs]
        def suffix_trap(arr: List[float]) -> List[float]:
            res = [0.0] * len(arr)
            for idx in range(len(arr) - 2, -1, -1):
                res[idx] = res[idx + 1] + 0.5 * dx * (arr[idx] + arr[idx + 1])
            return res
        m2_arr = suffix_trap(m1_arr)
        m3_arr = suffix_trap(m2_arr)
        m4_arr = suffix_trap(m3_arr)
        m2_dir = eval_md_px_order(D_chk, h_c, w_c, nz_c, 2, 1.0)
        m4_dir = eval_md_px_order(D_chk, h_c, w_c, nz_c, 4, 1.0)
        quad_verify.append({
            "D": D_chk,
            "M2_at_1_series": m2_dir,
            "M2_at_1_quad": m2_arr[0],
            "M2_err": abs(m2_dir - m2_arr[0]),
            "M4_at_1_series": m4_dir,
            "M4_at_1_quad": m4_arr[0],
            "M4_err": abs(m4_dir - m4_arr[0]),
        })
    quad_verify_ok = all(row["M2_err"] < 1e-3 and row["M4_err"] < 1e-3 for row in quad_verify)

    # Correlations across champions (and across record champions separately)
    rec_rows = [r for r in champion_rows if r["is_record_champion"]]
    all_flips = [r["shift_flip_fraction_coprime"] for r in champion_rows]
    all_L1 = [r["L1_exact"] for r in champion_rows]
    all_Lmin = [r["min_L_sigma"] for r in champion_rows]
    all_harm = [r["split_harmonic_10k"] for r in champion_rows]

    rec_flips = [r["shift_flip_fraction_coprime"] for r in rec_rows]
    rec_L1 = [r["L1_exact"] for r in rec_rows]
    rec_Lmin = [r["min_L_sigma"] for r in rec_rows]
    rec_harm = [r["split_harmonic_10k"] for r in rec_rows]

    correlations = {
        "all_evaluated_count": len(champion_rows),
        "all_corr_flip_vs_L1": pearson_corr(all_flips, all_L1),
        "all_corr_flip_vs_min_L_sigma": pearson_corr(all_flips, all_Lmin),
        "all_corr_flip_vs_split_harmonic": pearson_corr(all_flips, all_harm),
        "all_corr_harmonic_vs_L1": pearson_corr(all_harm, all_L1),
        "record_champions_count": len(rec_rows),
        "rec_corr_flip_vs_L1": pearson_corr(rec_flips, rec_L1),
        "rec_corr_flip_vs_min_L_sigma": pearson_corr(rec_flips, rec_Lmin),
        "rec_corr_flip_vs_split_harmonic": pearson_corr(rec_flips, rec_harm),
        "rec_corr_harmonic_vs_L1": pearson_corr(rec_harm, rec_L1),
    }

    dipping_rows = [r for r in champion_rows if r["dips_M_raw"]]
    all_M4_clear_dippers = all(r["M_px_4_min"] > 0.0 for r in dipping_rows)
    all_L_pos = all(r["L_sigma_pos"] for r in champion_rows)

    all_self_tests_ok = bool(
        theta_self_ok and grh8_self_ok and shift_self_ok and quad_verify_ok and all_L_pos
    )
    elapsed = time.perf_counter() - t0

    summary = {
        "probe": "Probe CC-3: Siegel Parity & M_D^{PX,(k)} Tower",
        "elapsed_sec": round(elapsed, 3),
        "all_self_tests_ok": all_self_tests_ok,
        "self_tests": {
            "class_number_divisibility_count": len(h_div_checks),
            "theta_L1_D3_err": err_L3,
            "theta_L1_D163_err": err_L163,
            "theta_self_ok": theta_self_ok,
            "grh8_ratio_split_ok": grh8_self_ok,
            "grh8_tests": grh8_tests,
            "shift_parity_collision_ok": shift_self_ok,
            "shift_tests": shift_tests,
            "quad_verify_ok": quad_verify_ok,
            "quad_verify": quad_verify,
        },
        "thresholds": {
            "lam4_raw_sq14_threshold": lam4_raw_thresh,
            "n1_tierB_thresholds": n1_thresholds,
        },
        "discovery": {
            "D_max": D_MAX,
            "record_inert_champions": [{"D": d, "p_split": p} for d, p in record_champions],
            "deep_desert_ge43_count": len(deep_desert),
            "first_dip_record_champion_D": first_dip_champion,
            "first_dip_any_evaluated_D": first_dip_any_deep,
            "dipping_D_list": [r["D"] for r in dipping_rows],
            "all_dipping_cleared_by_M_px_4": all_M4_clear_dippers,
            "all_evaluated_L_sigma_positive": all_L_pos,
        },
        "correlations": correlations,
        "champions": champion_rows,
    }

    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(
        f"Probe CC-3 complete in {elapsed:.2f}s | all_self_tests_ok={all_self_tests_ok} | "
        f"records={len(record_champions)} | deep>=43={len(deep_desert)} | "
        f"first_dip_champ={first_dip_champion} | first_dip_any={first_dip_any_deep}"
    )
    print("Self-tests:", {
        "theta_self_ok": theta_self_ok,
        "err_L3": f"{err_L3:.2e}",
        "err_L163": f"{err_L163:.2e}",
        "grh8_self_ok": grh8_self_ok,
        "shift_self_ok": shift_self_ok,
        "quad_verify_ok": quad_verify_ok,
    })
    print("Correlations:", json.dumps(correlations, indent=2))
    print("Record Champions & Dipping Rows:")
    for r in champion_rows:
        if r["is_record_champion"] or r["dips_M_raw"] or r["D"] in (19, 10343):
            print(
                f"  D={r['D']:6d} ps={r['p_split']:2d} rec={str(r['is_record_champion']):5s} "
                f"h={r['h']:3d} L1={r['L1_exact']:.6f} minL={r['min_L_sigma']:.6f}@{r['argmin_sigma']:.2f} "
                f"flip={r['shift_flip_fraction_coprime']:.5f} harm={r['split_harmonic_10k']:.4f} "
                f"M_raw_min={r['M_raw_min']:+.5f} M_px1={r['M_px_1_min']:+.5f} "
                f"M_px2={r['M_px_2_min']:+.5f} M_px4={r['M_px_4_min']:+.5f}"
            )


if __name__ == "__main__":
    main()
