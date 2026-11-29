#!/usr/bin/env python3
"""Probe CC-4: Fibonacci Gear Log-Grid, PseudoLucasLimiters, Burau/Newton Coalescence,
Exact Integer NTT Autocorrelation, Additive FFT Spectral Crest, and Log-Axis Dirichlet Crest.

Pure Python 3.12 stdlib only (no numpy/scipy/mpmath/gmpy2/sympy).
Does not modify any Lean, lakefile, or Specsheet files.
"""

from __future__ import annotations

import array
import cmath
import json
import math
import pathlib
import resource
import time
from typing import Any


P_NTT = 998244353
G_NTT = 3
N_MAX = 5_702_887  # F_34
F_35 = 9_227_465

OUT_JSON = pathlib.Path(__file__).with_suffix(".json")


def fib_and_lucas_tables(max_n: int) -> tuple[list[int], list[int]]:
    fib = [0, 1]
    luc = [2, 1]
    for _ in range(2, max_n + 1):
        fib.append(fib[-1] + fib[-2])
        luc.append(luc[-1] + luc[-2])
    return fib, luc


def build_sieve(n_max: int) -> dict[str, Any]:
    """Memory-lean pure-stdlib sieve up to n_max = F_34 = 5,702,887."""
    t0 = time.perf_counter()
    lim = math.isqrt(n_max)
    is_prime = bytearray(b"\x01") * (n_max + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    for p in range(2, lim + 1):
        if is_prime[p]:
            start = p * p
            is_prime[start : n_max + 1 : p] = bytearray(((n_max - start) // p) + 1)

    small_primes = [i for i in range(2, lim + 1) if is_prime[i]]
    primes = [i for i in range(2, n_max + 1) if is_prime[i]]

    spf = array.array("I", [0]) * (n_max + 1)
    for p in reversed(small_primes):
        start = p * p
        count = ((n_max - start) // p) + 1
        spf[start : n_max + 1 : p] = array.array("I", [p]) * count

    # Prime powers p^k (k >= 2) up to n_max for exact psi(x) - theta(x)
    prime_powers: dict[int, float] = {}
    for p in small_primes:
        lp = math.log(p)
        pk = p * p
        while pk <= n_max:
            prime_powers[pk] = lp
            pk *= p

    mu = array.array("b", [0]) * (n_max + 1)
    lam = array.array("b", [0]) * (n_max + 1)
    mu[1] = 1
    lam[1] = 1

    psi = 0.0
    theta = 0.0
    mertens = 0
    liouville = 0

    fib, _ = fib_and_lucas_tables(35)
    fib_targets = {fib[n]: n for n in range(6, 35)}
    dyadic_targets = {1 << k: k for k in range(3, 23)}
    fib_points: dict[int, dict[str, Any]] = {}
    dyadic_points: dict[int, dict[str, Any]] = {}

    for n in range(1, n_max + 1):
        if n >= 2:
            p = spf[n]
            if p == 0:
                mu[n] = -1
                lam[n] = -1
                lp = math.log(n)
                theta += lp
                psi += lp
            else:
                q = n // p
                lam[n] = -lam[q]
                mu[n] = 0 if (q % p == 0) else -mu[q]
                if n in prime_powers:
                    psi += prime_powers[n]
        mertens += mu[n]
        liouville += lam[n]

        if n in fib_targets:
            fn = fib_targets[n]
            fib_points[fn] = {
                "n": fn,
                "x": n,
                "psi": psi,
                "theta": theta,
                "M": mertens,
                "L": liouville,
            }
        if n in dyadic_targets:
            dk = dyadic_targets[n]
            dyadic_points[dk] = {
                "k": dk,
                "x": n,
                "psi": psi,
                "theta": theta,
                "M": mertens,
                "L": liouville,
            }

    t1 = time.perf_counter()
    return {
        "is_prime": is_prime,
        "primes": primes,
        "small_primes": small_primes,
        "spf": spf,
        "mu": mu,
        "lam": lam,
        "fib_points": fib_points,
        "dyadic_points": dyadic_points,
        "sieve_seconds": t1 - t0,
    }


def is_ps_sq_via_spf(n: int, spf_val: int, spf_arr: array.array[int] | None, small_primes: list[int]) -> bool:
    """Exact definition of pseudoSpeciesOf(n) == .PS_SQ from PseudoExactSpeciesDefinitions.lean:
    k = 0, ell = 0, j >= 1 <=> n >= 2 and every prime factor p^e has e >= 2 and e even.
    Uses spf_arr when n < len(spf_arr), else divides by spf_val and small_primes.
    """
    if n < 2:
        return False
    rem = n
    has_sq = False
    if spf_arr is not None and rem < len(spf_arr):
        while rem > 1:
            p = spf_arr[rem]
            if p == 0:
                return False  # prime factor with exponent 1 => k >= 1
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            if e % 2 == 1:
                return False  # linExp or cbExp nonzero
            has_sq = True
        return has_sq
    # Fallback for segmented interval [F_34 + 1, F_35] using spf_val first
    if spf_val == 0:
        return False
    p = spf_val
    e = 0
    while rem % p == 0:
        rem //= p
        e += 1
    if e % 2 == 1:
        return False
    has_sq = True
    for q in small_primes:
        if q * q > rem:
            break
        if rem % q == 0:
            eq = 0
            while rem % q == 0:
                rem //= q
                eq += 1
            if eq % 2 == 1:
                return False
    if rem > 1:
        return False
    return has_sq


def build_segmented_f34_f35(small_primes: list[int]) -> dict[str, Any]:
    """Segmented prime/spf/mu/lam on [F_34, F_35] using ~17 MB temporary buffers."""
    lo = N_MAX
    hi = F_35
    width = hi - lo + 1
    is_prime_seg = bytearray(b"\x01") * width
    spf_seg = array.array("I", [0]) * width
    lim = math.isqrt(hi)

    # Extend small primes up to sqrt(F_35) = 3037
    ext_flag = bytearray(b"\x01") * (lim + 1)
    ext_flag[0] = ext_flag[1] = 0
    for p in range(2, math.isqrt(lim) + 1):
        if ext_flag[p]:
            ext_flag[p * p : lim + 1 : p] = bytearray(((lim - p * p) // p) + 1)
    seg_primes = [p for p in range(2, lim + 1) if ext_flag[p]]

    for p in reversed(seg_primes):
        start = ((lo + p - 1) // p) * p
        if start < p * p:
            start = p * p
        if start <= hi:
            off = start - lo
            cnt = ((hi - start) // p) + 1
            is_prime_seg[off : width : p] = bytearray(cnt)
            spf_seg[off : width : p] = array.array("I", [p]) * cnt

    # Compute mu and lam on [lo, hi] via prime power factorization
    mu_seg = array.array("b", [0]) * width
    lam_seg = array.array("b", [0]) * width
    rem = array.array("I", range(lo, hi + 1))
    parity = bytearray(width)  # parity of bigOmega mod 2
    sqfree = bytearray(b"\x01") * width

    for p in seg_primes:
        start = ((lo + p - 1) // p) * p
        if start > hi:
            continue
        p2 = p * p
        for x in range(start, hi + 1, p):
            idx = x - lo
            r = rem[idx] // p
            if r % p == 0:
                sqfree[idx] = 0
                c = 1
                while r % p == 0:
                    r //= p
                    c += 1
                parity[idx] ^= (c & 1)
            else:
                parity[idx] ^= 1
            rem[idx] = r

    for idx in range(width):
        if rem[idx] > 1:
            parity[idx] ^= 1
        lam_seg[idx] = -1 if parity[idx] else 1
        if sqfree[idx]:
            mu_seg[idx] = -1 if parity[idx] else 1
        else:
            mu_seg[idx] = 0

    return {
        "lo": lo,
        "hi": hi,
        "is_prime_seg": is_prime_seg,
        "spf_seg": spf_seg,
        "mu_seg": mu_seg,
        "lam_seg": lam_seg,
        "seg_primes": seg_primes,
    }


# ---------------------------------------------------------------------------
# NTT & FFT engines
# ---------------------------------------------------------------------------

def make_ntt_plan(n: int) -> tuple[list[int], list[tuple[int, int, list[int]]]]:
    rev = [0] * n
    lg = n.bit_length() - 1
    for i in range(n):
        rev[i] = (rev[i >> 1] >> 1) | ((i & 1) << (lg - 1))
    roots: list[tuple[int, int, list[int]]] = []
    length = 2
    while length <= n:
        wlen = pow(G_NTT, (P_NTT - 1) // length, P_NTT)
        half = length >> 1
        r = [1] * half
        cur = 1
        for j in range(1, half):
            cur = (cur * wlen) % P_NTT
            r[j] = cur
        roots.append((length, half, r))
        length <<= 1
    return rev, roots


def ntt_inplace(a: list[int], rev: list[int], roots: list[tuple[int, int, list[int]]], invert: bool = False) -> None:
    n = len(a)
    p = P_NTT
    for i in range(n):
        j = rev[i]
        if i < j:
            a[i], a[j] = a[j], a[i]
    # Unroll length == 2 (half == 1, twiddle == 1)
    for i in range(0, n, 2):
        u = a[i]
        v = a[i + 1]
        s = u + v
        if s >= p:
            s -= p
        a[i] = s
        d = u - v
        if d < 0:
            d += p
        a[i + 1] = d
    # Unroll length == 4 (half == 2, r[0] == 1)
    w4 = roots[1][2][1]
    for i in range(0, n, 4):
        u0 = a[i]
        v0 = a[i + 2]
        s0 = u0 + v0
        if s0 >= p:
            s0 -= p
        d0 = u0 - v0
        if d0 < 0:
            d0 += p
        a[i] = s0
        a[i + 2] = d0

        u1 = a[i + 1]
        v1 = (a[i + 3] * w4) % p
        s1 = u1 + v1
        if s1 >= p:
            s1 -= p
        d1 = u1 - v1
        if d1 < 0:
            d1 += p
        a[i + 1] = s1
        a[i + 3] = d1
    for length, half, r in roots[2:]:
        for i in range(0, n, length):
            for j in range(half):
                idx1 = i + j
                idx2 = idx1 + half
                u = a[idx1]
                v = (a[idx2] * r[j]) % p
                s = u + v
                if s >= p:
                    s -= p
                a[idx1] = s
                d = u - v
                if d < 0:
                    d += p
                a[idx2] = d
    if invert:
        a[1:] = a[:0:-1]
        inv_n = pow(n, p - 2, p)
        for i in range(n):
            a[i] = (a[i] * inv_n) % p


def make_fft_plan(n: int) -> tuple[list[int], list[tuple[int, int, list[complex]]]]:
    rev = [0] * n
    lg = n.bit_length() - 1
    for i in range(n):
        rev[i] = (rev[i >> 1] >> 1) | ((i & 1) << (lg - 1))
    roots: list[tuple[int, int, list[complex]]] = []
    length = 2
    while length <= n:
        half = length >> 1
        ang_step = -2.0 * math.pi / length
        r = [complex(math.cos(ang_step * j), math.sin(ang_step * j)) for j in range(half)]
        roots.append((length, half, r))
        length <<= 1
    return rev, roots


def fft_inplace(a: list[complex], rev: list[int], roots: list[tuple[int, int, list[complex]]], invert: bool = False) -> None:
    n = len(a)
    for i in range(n):
        j = rev[i]
        if i < j:
            a[i], a[j] = a[j], a[i]
    if invert:
        for i in range(n):
            a[i] = a[i].conjugate()
    # Unroll length == 2 (half == 1, twiddle == 1)
    for i in range(0, n, 2):
        u = a[i]
        v = a[i + 1]
        a[i] = u + v
        a[i + 1] = u - v
    for length, half, r in roots[1:]:
        for i in range(0, n, length):
            for j in range(half):
                idx1 = i + j
                idx2 = idx1 + half
                u = a[idx1]
                v = a[idx2] * r[j]
                a[idx1] = u + v
                a[idx2] = u - v
    if invert:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] = a[i].conjugate() * inv_n


# ---------------------------------------------------------------------------
# Burau / Newton helpers (matching Batch9 / Batch10)
# ---------------------------------------------------------------------------

def anchored_tile(a: int, b: int, v_set: set[int] | list[int]) -> list[int]:
    interior = sorted({x for x in v_set if a < x < b})
    return [a] + interior + [b]


def tile_steps(tile: list[int]) -> list[int]:
    return [tile[i + 1] - tile[i] for i in range(len(tile) - 1)]


def quad_energy(ds: list[int]) -> int:
    return sum(d * d for d in ds)


def burau_excess_energy(ds: list[int]) -> int:
    return sum(d * (d - 1) for d in ds)


def delete_energy_gain(y: int, tile: list[int]) -> int:
    for i in range(1, len(tile) - 1):
        if tile[i] == y:
            return 2 * (tile[i] - tile[i - 1]) * (tile[i + 1] - tile[i])
    return 0


# ---------------------------------------------------------------------------
# Mandatory Self-Tests
# ---------------------------------------------------------------------------

def run_self_tests(sieve_data: dict[str, Any], seg_data: dict[str, Any]) -> dict[str, Any]:
    fib, luc = fib_and_lucas_tables(46)

    # 1. Cassini & Lucas identities for n = 1..45
    cassini_violations = 0
    lucas_violations = 0
    for n in range(1, 46):
        lhs = fib[n + 1] * fib[n - 1] - fib[n] * fib[n]
        rhs = 1 if (n % 2 == 0) else -1
        if lhs != rhs:
            cassini_violations += 1
        if luc[n] != fib[n - 1] + fib[n + 1]:
            lucas_violations += 1

    # 2. PseudoLucasLimiters
    spf = sieve_data["spf"]
    small_primes = sieve_data["small_primes"]
    is_prime = sieve_data["is_prime"]

    ps_sq_equiv_mismatches = 0
    # Verify equivalence pseudoSpeciesOf(n) == .PS_SQ <=> isqrt(n)^2 == n & n >= 4 across [2, 10000]
    for n in range(2, 10001):
        ps_flag = is_ps_sq_via_spf(n, spf[n], spf, small_primes)
        sq_flag = (math.isqrt(n) ** 2 == n and n >= 4)
        if ps_flag != sq_flag:
            ps_sq_equiv_mismatches += 1

    ps_sq_cap_violations = 0
    spf_seg = seg_data["spf_seg"]
    seg_primes = seg_data["seg_primes"]
    for n in range(4, 35):
        lo, hi = fib[n], fib[n + 1]
        cap = math.isqrt(hi) - math.isqrt(lo - 1)
        count_ps = 0
        if hi <= N_MAX:
            for x in range(lo, hi + 1):
                p0 = spf[x]
                if p0 == 0 or (x // p0) % p0 != 0:
                    continue
                if is_ps_sq_via_spf(x, p0, spf, small_primes):
                    count_ps += 1
                    if math.isqrt(x) ** 2 != x:
                        ps_sq_equiv_mismatches += 1
        else:
            for x in range(lo, hi + 1):
                if x <= N_MAX:
                    p0 = spf[x]
                    if p0 == 0 or (x // p0) % p0 != 0:
                        continue
                    ok = is_ps_sq_via_spf(x, p0, spf, small_primes)
                else:
                    p0 = spf_seg[x - N_MAX]
                    if p0 == 0 or (x // p0) % p0 != 0:
                        continue
                    ok = is_ps_sq_via_spf(x, p0, None, seg_primes)
                if ok:
                    count_ps += 1
                    if math.isqrt(x) ** 2 != x:
                        ps_sq_equiv_mismatches += 1
        if count_ps > cap:
            ps_sq_cap_violations += 1

    f32_violations = 0
    q_min = 3
    if (q_min + 2) ** 2 - q_min ** 2 != 4 * q_min + 4:
        f32_violations += 1
    primes = sieve_data["primes"]
    for n in range(6, 35):
        L, U = fib[n], fib[n + 1]
        for e in (2, 3):
            delta = (q_min + 2) ** e - q_min ** e
            cap = 1 + (U - L) // delta
            cnt = 0
            for p in primes:
                if p < q_min:
                    continue
                pe = p ** e
                if pe > U:
                    break
                if L <= pe <= U:
                    cnt += 1
            if cnt > cap:
                f32_violations += 1

    # 3. Burau / Newton quadratic excess energy & staged deletion telescope
    burau_mismatches = 0
    for n in (6, 10, 14, 18, 22, 26):
        a, b = fib[n], fib[n + 1]
        v_init = [x for x in range(a + 1, b) if is_prime[x]]
        # Include synthetic dense set on small shell too
        test_sets = [set(v_init)]
        if b - a <= 200:
            test_sets.append(set(range(a + 1, b)))
        for V0 in test_sets:
            V = set(V0)
            tile0 = anchored_tile(a, b, V)
            ds0 = tile_steps(tile0)
            X0 = burau_excess_energy(ds0)
            Q0 = quad_energy(ds0)
            if X0 != Q0 - (b - a):
                burau_mismatches += 1
            if X0 > (b - a) * (b - a - 1):
                burau_mismatches += 1
            if (X0 < (b - a) * (b - a - 1)) != (len(V) > 0):
                burau_mismatches += 1

            # Sample deletions (interior, endpoint, absent)
            v_list = sorted(V)
            sched = v_list[:: max(1, len(v_list) // 12)]
            if not sched and v_list:
                sched = [v_list[0]]
            # Test two orderings: forward and reversed
            for ordered_sched in (sched + [a, b, b + 5], list(reversed(sched)) + [a]):
                cur_V = set(V0)
                spend = 0
                for y in ordered_sched:
                    cur_tile = anchored_tile(a, b, cur_V)
                    gain = delete_energy_gain(y, cur_tile)
                    prev_X = burau_excess_energy(tile_steps(cur_tile))
                    if y in cur_V:
                        cur_V.remove(y)
                    next_X = burau_excess_energy(tile_steps(anchored_tile(a, b, cur_V)))
                    if next_X - prev_X != gain:
                        burau_mismatches += 1
                    spend += gain
                final_X = burau_excess_energy(tile_steps(anchored_tile(a, b, cur_V)))
                if final_X - X0 != spend:
                    burau_mismatches += 1

    # 4. Exact NTT round-trip, Parseval, and N=128 brute-force convolution
    ntt_roundtrip_mismatches = 0
    ntt_parseval_mismatches = 0
    for sz in (64, 1024, 4096):
        rev, roots = make_ntt_plan(sz)
        vec = [((i * 131 + 7) % 17) - 8 for i in range(sz)]
        vec_mod = [x % P_NTT for x in vec]
        trans = vec_mod[:]
        ntt_inplace(trans, rev, roots, invert=False)
        lhs_parseval = (sz * sum((x * x) % P_NTT for x in vec_mod)) % P_NTT
        rhs_parseval = sum((trans[k] * trans[(sz - k) % sz]) % P_NTT for k in range(sz)) % P_NTT
        if lhs_parseval != rhs_parseval:
            ntt_parseval_mismatches += 1
        rec = trans[:]
        ntt_inplace(rec, rev, roots, invert=True)
        if rec != vec_mod:
            ntt_roundtrip_mismatches += 1

    conv_mismatches = 0
    n_conv = 128
    a_conv = [((i * 29 + 3) % 11) - 5 for i in range(n_conv)]
    b_conv = [((i * 17 + 5) % 9) - 4 for i in range(n_conv)]
    brute = [0] * (2 * n_conv - 1)
    for i in range(n_conv):
        for j in range(n_conv):
            brute[i + j] += a_conv[i] * b_conv[j]
    rev256, roots256 = make_ntt_plan(256)
    fa = [x % P_NTT for x in a_conv] + [0] * n_conv
    fb = [x % P_NTT for x in b_conv] + [0] * n_conv
    ntt_inplace(fa, rev256, roots256, invert=False)
    ntt_inplace(fb, rev256, roots256, invert=False)
    fc = [(fa[k] * fb[k]) % P_NTT for k in range(256)]
    ntt_inplace(fc, rev256, roots256, invert=True)
    half_p = P_NTT // 2
    for k in range(2 * n_conv - 1):
        val = fc[k] - P_NTT if fc[k] > half_p else fc[k]
        if val != brute[k]:
            conv_mismatches += 1

    # Verify single-NTT autocorrelation (raw & centered) against brute force at N = 128
    rev256_ac, roots256_ac = make_ntt_plan(256)
    ac_test = ntt_autocorr_crests(a_conv, n_conv, rev256_ac, roots256_ac)
    brute_raw = [sum(a_conv[i] * a_conv[i + lag] for i in range(n_conv - lag)) for lag in range(1, n_conv)]
    mean_a = sum(a_conv) / n_conv
    brute_cent = [sum((a_conv[i] - mean_a) * (a_conv[i + lag] - mean_a) for i in range(n_conv - lag)) for lag in range(1, n_conv)]
    brute_raw_max = max(abs(x) for x in brute_raw)
    brute_raw_rms = math.sqrt(sum(x * x for x in brute_raw) / (n_conv - 1))
    brute_cent_max = max(abs(x) for x in brute_cent)
    brute_cent_rms = math.sqrt(sum(x * x for x in brute_cent) / (n_conv - 1))
    if ac_test["raw_autocorr_max"] != brute_raw_max or abs(ac_test["raw_autocorr_rms"] - brute_raw_rms) > 1e-9:
        conv_mismatches += 1
    if abs(ac_test["centered_autocorr_max"] - brute_cent_max) > 1e-9 or abs(ac_test["centered_autocorr_rms"] - brute_cent_rms) > 1e-9:
        conv_mismatches += 1

    # 5. Dirichlet FFT-Taylor vs direct cos/sin self-test at N = 2^10 (including step 1000 & t=100)
    mu = sieve_data["mu"]
    dirichlet_max_err = check_dirichlet_accuracy(mu, 1024)

    all_ok = (
        cassini_violations == 0
        and lucas_violations == 0
        and ps_sq_equiv_mismatches == 0
        and ps_sq_cap_violations == 0
        and f32_violations == 0
        and burau_mismatches == 0
        and ntt_roundtrip_mismatches == 0
        and ntt_parseval_mismatches == 0
        and conv_mismatches == 0
        and dirichlet_max_err < 1e-9
    )

    return {
        "all_self_tests_ok": all_ok,
        "cassini_violations": cassini_violations,
        "lucas_violations": lucas_violations,
        "ps_sq_equiv_mismatches": ps_sq_equiv_mismatches,
        "ps_sq_cap_violations": ps_sq_cap_violations,
        "f32_violations": f32_violations,
        "burau_mismatches": burau_mismatches,
        "ntt_roundtrip_mismatches": ntt_roundtrip_mismatches,
        "ntt_parseval_mismatches": ntt_parseval_mismatches,
        "ntt_conv_n128_mismatches": conv_mismatches,
        "dirichlet_n1024_max_err_vs_direct_cossin": dirichlet_max_err,
    }


# ---------------------------------------------------------------------------
# Dirichlet Log-Axis Crest Evaluator (FFT-Taylor on log-grid, < 1e-11 error)
# ---------------------------------------------------------------------------

def eval_dirichlet_grid_fft(
    coeffs: list[int] | array.array[int],
    n_limit: int,
    log_tbl: list[float] | None = None,
    plan: tuple[list[int], list[tuple[int, int, list[complex]]]] | None = None,
    m_fft: int = 16384,
    dt: float = 0.05,
    t_max: float = 100.0,
    order: int = 14,
) -> tuple[list[float], list[complex]]:
    """Evaluates S(t_k) = sum_{n=1}^{n_limit} coeffs[n] * n^{-i t_k} at t_k = k * dt, k = 1..K_max."""
    dx = 2.0 * math.pi / (m_fft * dt)
    inv_dx = 1.0 / dx
    k_max = round(t_max / dt)
    C = [[0.0] * m_fft for _ in range(order)]
    if log_tbl is None:
        log_tbl = [0.0] + [math.log(n) for n in range(1, n_limit + 1)]
    for n in range(1, n_limit + 1):
        a_n = coeffs[n]
        if a_n == 0:
            continue
        ln = log_tbl[n]
        j0 = round(ln * inv_dx)
        eps = ln - j0 * dx
        term = float(a_n)
        for m in range(order):
            C[m][j0] += term
            term *= eps / (m + 1)

    if plan is None:
        rev, roots = make_fft_plan(m_fft)
    else:
        rev, roots = plan
    t_grid = [k * dt for k in range(1, k_max + 1)]
    vals = [0j] * k_max

    for m in range(0, order, 2):
        c_re = C[m]
        c_im = C[m + 1] if (m + 1) < order else None
        if c_im is not None:
            buf = [complex(c_re[j], c_im[j]) for j in range(m_fft)]
        else:
            buf = [complex(c_re[j], 0.0) for j in range(m_fft)]
        fft_inplace(buf, rev, roots, invert=False)
        for idx in range(k_max):
            k = idx + 1
            zk = buf[k]
            zmk = buf[m_fft - k].conjugate()
            f0 = 0.5 * (zk + zmk)
            t = t_grid[idx]
            mt = -1j * t
            acc = f0 * (mt ** m)
            if c_im is not None:
                f1 = -0.5j * (zk - zmk)
                acc += f1 * (mt ** (m + 1))
            vals[idx] += acc

    return t_grid, vals


def check_dirichlet_accuracy(mu: array.array[int], n_limit: int) -> float:
    t_grid, vals = eval_dirichlet_grid_fft(mu, n_limit)
    # Check several points including step 1000 (index 999, t=50.0) and t=100.0 (index 1999)
    test_indices = [0, 1, 9, 99, 499, 999, 1999]
    max_err = 0.0
    for idx in test_indices:
        t = t_grid[idx]
        re_sum = 0.0
        im_sum = 0.0
        for n in range(1, n_limit + 1):
            a_n = mu[n]
            if a_n != 0:
                ang = t * math.log(n)
                re_sum += a_n * math.cos(ang)
                im_sum -= a_n * math.sin(ang)
        err = abs(vals[idx] - complex(re_sum, im_sum))
        if err > max_err:
            max_err = err
    return max_err


def refine_dirichlet_peak(coeffs: array.array[int], n_limit: int, t_center: float, half_span: float = 0.05, step: float = 0.005) -> tuple[float, float]:
    steps = round(2 * half_span / step)
    best_t = t_center
    best_mag = -1.0
    nz = [(math.log(n), coeffs[n]) for n in range(1, n_limit + 1) if coeffs[n] != 0]
    for s in range(steps + 1):
        t = t_center - half_span + s * step
        if t <= 0.0 or t > 100.0:
            continue
        re_s = 0.0
        im_s = 0.0
        for ln, a_n in nz:
            ang = t * ln
            re_s += a_n * math.cos(ang)
            im_s -= a_n * math.sin(ang)
        mag = math.hypot(re_s, im_s)
        if mag > best_mag:
            best_mag = mag
            best_t = t
    return best_t, best_mag


# ---------------------------------------------------------------------------
# Experiment A: Additive Fibonacci Gear Log-Grid vs Dyadic
# ---------------------------------------------------------------------------

def gap_energy_stats(
    lo: int,
    hi: int,
    ip_arr: bytearray,
    mu_arr: array.array[int],
    offset: int,
) -> dict[str, Any]:
    W = hi - lo
    mid = 0.5 * (lo + hi)
    log_mid = math.log(mid)

    # 1. Prime gaps on anchored tile [lo, hi] and interior prime-to-prime gaps
    p_tile = [lo]
    primes_in: list[int] = []
    for x in range(lo, hi + 1):
        if ip_arr[x - offset]:
            primes_in.append(x)
            if lo < x < hi:
                p_tile.append(x)
    p_tile.append(hi)
    p_ds = [p_tile[i + 1] - p_tile[i] for i in range(len(p_tile) - 1)]
    p_g = len(p_ds)
    p_quad = sum(d * d for d in p_ds)
    p_burau = p_quad - W
    p_max_gap = max(p_ds)

    if len(primes_in) >= 2:
        int_ds = [primes_in[i + 1] - primes_in[i] for i in range(len(primes_in) - 1)]
        int_quad = sum(d * d for d in int_ds)
        int_w = primes_in[-1] - primes_in[0]
        int_g = len(int_ds)
        int_max = max(int_ds)
    else:
        int_quad, int_w, int_g, int_max = 0, 0, 0, 0

    # 2. Squarefree-parity run lengths in [lo, hi]
    sqf_runs: list[int] = []
    cur_sign = 0
    cur_len = 0
    flip_positions = [lo]
    prev_sign = 0
    for idx in range(lo - offset, hi - offset + 1):
        m = mu_arr[idx]
        if m != 0:
            if m == cur_sign:
                cur_len += 1
            else:
                if cur_len > 0:
                    sqf_runs.append(cur_len)
                cur_sign = m
                cur_len = 1
            if prev_sign != 0 and m != prev_sign:
                x = idx + offset
                if lo < x < hi:
                    flip_positions.append(x)
            prev_sign = m
    if cur_len > 0:
        sqf_runs.append(cur_len)
    flip_positions.append(hi)

    flip_ds = [flip_positions[i + 1] - flip_positions[i] for i in range(len(flip_positions) - 1)]
    flip_quad = sum(d * d for d in flip_ds)
    sqf_total = sum(sqf_runs)
    sqf_run_quad = sum(d * d for d in sqf_runs)

    scale_w_log_sq_over_g = ((W / log_mid) ** 2 / p_g) if p_g > 0 else 0.0
    return {
        "lo": lo,
        "hi": hi,
        "W": W,
        "num_primes": len(primes_in),
        "prime_anchored_num_gaps": p_g,
        "prime_anchored_quad_energy": p_quad,
        "prime_anchored_burau_excess": p_burau,
        "prime_anchored_max_gap": p_max_gap,
        "prime_anchored_norm_W": p_quad / W,
        "prime_anchored_norm_W_log": p_quad / (W * log_mid),
        "prime_anchored_second_moment_ratio": (p_quad * p_g) / (W * W),
        "prime_anchored_norm_W_over_log_sq_over_G": p_quad / scale_w_log_sq_over_g if scale_w_log_sq_over_g > 0 else None,
        "prime_interior_num_gaps": int_g,
        "prime_interior_quad_energy": int_quad,
        "prime_interior_max_gap": int_max,
        "prime_interior_norm_W": (int_quad / int_w) if int_w > 0 else None,
        "prime_interior_norm_W_log": (int_quad / (int_w * log_mid)) if int_w > 0 else None,
        "sqf_count": sqf_total,
        "sqf_num_runs": len(sqf_runs),
        "sqf_run_quad_energy": sqf_run_quad,
        "sqf_run_norm_count": (sqf_run_quad / sqf_total) if sqf_total > 0 else None,
        "sqf_run_second_moment_ratio": (sqf_run_quad * len(sqf_runs) / (sqf_total * sqf_total)) if sqf_total > 0 else None,
        "sqf_flip_num_gaps": len(flip_ds),
        "sqf_flip_quad_energy": flip_quad,
        "sqf_flip_norm_W": flip_quad / W,
    }


def run_experiment_a(sieve_data: dict[str, Any], seg_data: dict[str, Any]) -> dict[str, Any]:
    t0 = time.perf_counter()
    fib, _ = fib_and_lucas_tables(35)
    is_prime = sieve_data["is_prime"]
    mu = sieve_data["mu"]
    lam = sieve_data["lam"]

    # Point grid metrics
    fib_point_rows = []
    for n in range(6, 35):
        pt = sieve_data["fib_points"][n]
        x = pt["x"]
        sx = math.sqrt(x)
        fib_point_rows.append({
            "n": n,
            "cassini_sign": 1 if (n % 2 == 0) else -1,
            "x": x,
            "psi_err_over_sqrt": (pt["psi"] - x) / sx,
            "M_over_sqrt": pt["M"] / sx,
            "L_over_sqrt": pt["L"] / sx,
            "psi_minus_theta_over_sqrt": (pt["psi"] - pt["theta"]) / sx,
        })

    dyadic_point_rows = []
    for k in range(3, 23):
        pt = sieve_data["dyadic_points"][k]
        x = pt["x"]
        sx = math.sqrt(x)
        dyadic_point_rows.append({
            "k": k,
            "x": x,
            "psi_err_over_sqrt": (pt["psi"] - x) / sx,
            "M_over_sqrt": pt["M"] / sx,
            "L_over_sqrt": pt["L"] / sx,
            "psi_minus_theta_over_sqrt": (pt["psi"] - pt["theta"]) / sx,
        })

    # Shell energy + shell increments
    is_prime_seg = seg_data["is_prime_seg"]
    mu_seg = seg_data["mu_seg"]
    lam_seg = seg_data["lam_seg"]

    # Compute F_35 point totals via segmented pass for completeness
    psi35 = sieve_data["fib_points"][34]["psi"]
    theta35 = sieve_data["fib_points"][34]["theta"]
    M35 = sieve_data["fib_points"][34]["M"]
    L35 = sieve_data["fib_points"][34]["L"]
    pp_seg: dict[int, float] = {}
    for p in seg_data["seg_primes"]:
        lp = math.log(p)
        pk = p * p
        while pk <= F_35:
            if pk > N_MAX:
                pp_seg[pk] = lp
            pk *= p
    for x in range(N_MAX + 1, F_35 + 1):
        idx = x - N_MAX
        if is_prime_seg[idx]:
            lp = math.log(x)
            theta35 += lp
            psi35 += lp
        elif x in pp_seg:
            psi35 += pp_seg[x]
        M35 += mu_seg[idx]
        L35 += lam_seg[idx]

    fib_pts_ext = dict(sieve_data["fib_points"])
    fib_pts_ext[35] = {"n": 35, "x": F_35, "psi": psi35, "theta": theta35, "M": M35, "L": L35}

    fib_shells = []
    for n in range(6, 35):
        lo, hi = fib[n], fib[n + 1]
        if hi <= N_MAX:
            st = gap_energy_stats(lo, hi, is_prime, mu, 0)
        else:
            st = gap_energy_stats(lo, hi, is_prime_seg, mu_seg, N_MAX)
        p_lo, p_hi = fib_pts_ext[n], fib_pts_ext[n + 1]
        W = hi - lo
        sw = math.sqrt(W)
        st["n"] = n
        st["cassini_sign"] = 1 if (n % 2 == 0) else -1
        st["dpsi_minus_W_over_sqrtW"] = ((p_hi["psi"] - p_lo["psi"]) - W) / sw
        st["dM_over_sqrtW"] = (p_hi["M"] - p_lo["M"]) / sw
        st["dL_over_sqrtW"] = (p_hi["L"] - p_lo["L"]) / sw
        st["d_psi_minus_theta_over_sqrtW"] = ((p_hi["psi"] - p_hi["theta"]) - (p_lo["psi"] - p_lo["theta"])) / sw
        fib_shells.append(st)

    dyadic_shells = []
    for k in range(3, 22):
        lo, hi = 1 << k, 1 << (k + 1)
        st = gap_energy_stats(lo, hi, is_prime, mu, 0)
        p_lo, p_hi = sieve_data["dyadic_points"][k], sieve_data["dyadic_points"][k + 1]
        W = hi - lo
        sw = math.sqrt(W)
        st["k"] = k
        st["dpsi_minus_W_over_sqrtW"] = ((p_hi["psi"] - p_lo["psi"]) - W) / sw
        st["dM_over_sqrtW"] = (p_hi["M"] - p_lo["M"]) / sw
        st["dL_over_sqrtW"] = (p_hi["L"] - p_lo["L"]) / sw
        st["d_psi_minus_theta_over_sqrtW"] = ((p_hi["psi"] - p_hi["theta"]) - (p_lo["psi"] - p_lo["theta"])) / sw
        dyadic_shells.append(st)

    # Cassini parity summary on mature shells (n = 16..34)
    even_shells = [s for s in fib_shells if s["n"] >= 16 and s["cassini_sign"] == 1]
    odd_shells = [s for s in fib_shells if s["n"] >= 16 and s["cassini_sign"] == -1]

    def avg(xs: list[float]) -> float:
        return sum(xs) / len(xs) if xs else 0.0

    summary = {
        "mature_fib_n16_34_even_cassini_plus1": {
            "count": len(even_shells),
            "mean_prime_norm_W_log": avg([s["prime_anchored_norm_W_log"] for s in even_shells]),
            "mean_prime_second_moment_ratio": avg([s["prime_anchored_second_moment_ratio"] for s in even_shells]),
            "mean_sqf_run_norm_count": avg([s["sqf_run_norm_count"] for s in even_shells]),
            "mean_abs_dM_over_sqrtW": avg([abs(s["dM_over_sqrtW"]) for s in even_shells]),
        },
        "mature_fib_n16_34_odd_cassini_minus1": {
            "count": len(odd_shells),
            "mean_prime_norm_W_log": avg([s["prime_anchored_norm_W_log"] for s in odd_shells]),
            "mean_prime_second_moment_ratio": avg([s["prime_anchored_second_moment_ratio"] for s in odd_shells]),
            "mean_sqf_run_norm_count": avg([s["sqf_run_norm_count"] for s in odd_shells]),
            "mean_abs_dM_over_sqrtW": avg([abs(s["dM_over_sqrtW"]) for s in odd_shells]),
        },
        "mature_dyadic_k11_21": {
            "count": len([s for s in dyadic_shells if s["k"] >= 11]),
            "mean_prime_norm_W_log": avg([s["prime_anchored_norm_W_log"] for s in dyadic_shells if s["k"] >= 11]),
            "mean_prime_second_moment_ratio": avg([s["prime_anchored_second_moment_ratio"] for s in dyadic_shells if s["k"] >= 11]),
            "mean_sqf_run_norm_count": avg([s["sqf_run_norm_count"] for s in dyadic_shells if s["k"] >= 11]),
            "mean_abs_dM_over_sqrtW": avg([abs(s["dM_over_sqrtW"]) for s in dyadic_shells if s["k"] >= 11]),
        },
    }
    return {
        "fib_point_grid": fib_point_rows,
        "dyadic_point_grid": dyadic_point_rows,
        "fib_shells": fib_shells,
        "dyadic_shells": dyadic_shells,
        "summary": summary,
        "elapsed_seconds": time.perf_counter() - t0,
    }


# ---------------------------------------------------------------------------
# Experiment B: NTT Autocorrelation, Additive FFT Spectral Crest, Log-Axis Crest
# ---------------------------------------------------------------------------

def ntt_stages_from_4(a: list[int], roots: list[tuple[int, int, list[int]]]) -> None:
    n = len(a)
    p = P_NTT
    w4 = roots[1][2][1]
    for i in range(0, n, 4):
        u0 = a[i]
        v0 = a[i + 2]
        s0 = u0 + v0
        if s0 >= p:
            s0 -= p
        d0 = u0 - v0
        if d0 < 0:
            d0 += p
        a[i] = s0
        a[i + 2] = d0

        u1 = a[i + 1]
        v1 = (a[i + 3] * w4) % p
        s1 = u1 + v1
        if s1 >= p:
            s1 -= p
        d1 = u1 - v1
        if d1 < 0:
            d1 += p
        a[i + 1] = s1
        a[i + 3] = d1
    for length, half, r in roots[2:]:
        for i in range(0, n, length):
            for j in range(half):
                idx1 = i + j
                idx2 = idx1 + half
                u = a[idx1]
                v = (a[idx2] * r[j]) % p
                s = u + v
                if s >= p:
                    s -= p
                a[idx1] = s
                d = u - v
                if d < 0:
                    d += p
                a[idx2] = d


def ntt_autocorr_crests(signal: list[int], n: int, rev2n: list[int], roots2n: list[tuple[int, int, list[int]]]) -> dict[str, Any]:
    """Computes exact integer linear autocorrelation c[lag] = sum_{i=0}^{n-1-lag} f[i]*f[i+lag]
    for lag = 1..n-1 via a SINGLE forward 2n-point NTT + A[k]*A[-k mod 2n] + ONE INTT mod P = 998244353,
    plus centered AC autocorrelation crest via exact algebraic mean-removal identity.
    """
    m2 = 2 * n
    p = P_NTT
    a = [0] * m2
    for j in range(n):
        v = signal[rev2n[j << 1]] % p
        idx = j << 1
        a[idx] = v
        a[idx + 1] = v
    ntt_stages_from_4(a, roots2n)

    prod = [0] * m2
    prod[0] = (a[0] * a[0]) % p
    prod[n] = (a[n] * a[n]) % p
    for k in range(1, n):
        v = (a[k] * a[m2 - k]) % p
        prod[k] = v
        prod[m2 - k] = v
    ntt_inplace(prod, rev2n, roots2n, invert=True)

    half_p = P_NTT // 2
    # Prefix sums for exact centered linear autocorrelation
    pref = [0] * (n + 1)
    s_acc = 0
    for i in range(n):
        s_acc += signal[i]
        pref[i + 1] = s_acc
    S = s_acc

    max_raw = 0
    max_raw_lag = 1
    sum_sq_raw = 0
    max_cent = 0.0
    max_cent_lag = 1
    sum_sq_cent = 0.0
    n_sq_int = n * n
    n_S = n * S
    S_sq = S * S
    n_sq_f = float(n_sq_int)

    for lag in range(1, n):
        v = prod[lag]
        if v > half_p:
            v -= P_NTT
        av = v if v >= 0 else -v
        if av > max_raw:
            max_raw = av
            max_raw_lag = lag
        sum_sq_raw += v * v

        sum_pair = pref[n - lag] + S - pref[lag]
        num_scaled = n_sq_int * v - n_S * sum_pair + (n - lag) * S_sq
        rc = num_scaled / n_sq_f
        arc = rc if rc >= 0.0 else -rc
        if arc > max_cent:
            max_cent = arc
            max_cent_lag = lag
        sum_sq_cent += rc * rc

    cnt = n - 1
    rms_raw = math.sqrt(sum_sq_raw / cnt)
    rms_cent = math.sqrt(sum_sq_cent / cnt)
    return {
        "mean": S / n,
        "raw_autocorr_max": max_raw,
        "raw_autocorr_argmax_lag": max_raw_lag,
        "raw_autocorr_rms": rms_raw,
        "raw_autocorr_crest": (max_raw / rms_raw) if rms_raw > 0 else 0.0,
        "centered_autocorr_max": max_cent,
        "centered_autocorr_argmax_lag": max_cent_lag,
        "centered_autocorr_rms": rms_cent,
        "centered_autocorr_crest": (max_cent / rms_cent) if rms_cent > 0 else 0.0,
    }


def fft_spectral_crest_pair(sig1: list[int], sig2: list[int] | None, n: int, rev: list[int], roots: list[tuple[int, int, list[complex]]]) -> tuple[dict[str, Any], dict[str, Any] | None]:
    """Computes AC spectral crest factor (bins m = 1..n-1) for two real signals in one complex FFT."""
    if sig2 is not None:
        buf = [complex(float(sig1[i]), float(sig2[i])) for i in range(n)]
    else:
        buf = [complex(float(sig1[i]), 0.0) for i in range(n)]
    fft_inplace(buf, rev, roots, invert=False)

    def summarize(mags_sq: list[float]) -> dict[str, Any]:
        max_m2 = -1.0
        argmax_m = 1
        sum_m2 = 0.0
        for idx, m2 in enumerate(mags_sq):
            sum_m2 += m2
            if m2 > max_m2:
                max_m2 = m2
                argmax_m = idx + 1
        rms = math.sqrt(sum_m2 / (n - 1))
        pk = math.sqrt(max_m2)
        return {
            "spectral_ac_peak": pk,
            "spectral_ac_argmax_bin": argmax_m,
            "spectral_ac_rms": rms,
            "spectral_ac_crest": (pk / rms) if rms > 0 else 0.0,
        }

    mags1 = []
    mags2 = [] if sig2 is not None else None
    for m in range(1, n):
        zm = buf[m]
        zmm = buf[n - m].conjugate()
        f1 = 0.5 * (zm + zmm)
        mags1.append(f1.real * f1.real + f1.imag * f1.imag)
        if mags2 is not None:
            f2 = -0.5j * (zm - zmm)
            mags2.append(f2.real * f2.real + f2.imag * f2.imag)

    r1 = summarize(mags1)
    r2 = summarize(mags2) if mags2 is not None else None
    return r1, r2


def fit_ols(xs: list[float], ys: list[float]) -> dict[str, float]:
    m = len(xs)
    mx = sum(xs) / m
    my = sum(ys) / m
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    slope = sxy / sxx if sxx > 0 else 0.0
    intercept = my - slope * mx
    r2 = (sxy * sxy / (sxx * syy)) if (sxx > 0 and syy > 0) else 0.0
    return {"slope": slope, "intercept": intercept, "r2": r2}


def run_experiment_b(sieve_data: dict[str, Any]) -> dict[str, Any]:
    t0 = time.perf_counter()
    primes15 = sieve_data["primes"][:15]  # p_1 = 2 .. p_15 = 47
    mu = sieve_data["mu"]
    lam = sieve_data["lam"]

    max_ntt_n = 1 << 18
    # Build P_k#-rough indicator signals iteratively up to max_ntt_n (indices 0..n-1 represent 1..n)
    # Store incremental rough indicators for k = 1..15 up to 2^16, plus milestone k up to 2^18
    rough_full = bytearray(b"\x01") * max_ntt_n
    milestones_2_18 = {1, 2, 4, 8, 12, 15}
    signals_by_k: dict[int, list[int]] = {}

    for k_idx, p in enumerate(primes15, start=1):
        # Zero out multiples of p (1-based n => 0-based n - 1)
        start = p - 1
        cnt = ((max_ntt_n - 1 - start) // p) + 1
        rough_full[start : max_ntt_n : p] = bytearray(cnt)
        # Keep up to 2^16 for all k, or 2^18 for milestones
        keep_len = max_ntt_n if (k_idx in milestones_2_18) else (1 << 16)
        signals_by_k[k_idx] = list(rough_full[:keep_len])

    mu_vec = [int(mu[i + 1]) for i in range(max_ntt_n)]
    lam_vec = [int(lam[i + 1]) for i in range(max_ntt_n)]

    ntt_results: dict[str, list[dict[str, Any]]] = {}
    fft_results: dict[str, list[dict[str, Any]]] = {}

    for exp_n in (12, 14, 16, 18):
        n = 1 << exp_n
        rev2n, roots2n = make_ntt_plan(2 * n)
        k_list = sorted(milestones_2_18) if exp_n == 18 else list(range(1, 16))
        named_signals: list[tuple[str, list[int]]] = [
            (f"rough_k{k}_P{primes15[k-1]}", signals_by_k[k][:n]) for k in k_list
        ] + [
            ("mobius_mu", mu_vec[:n]),
            ("liouville_lambda", lam_vec[:n]),
        ]

        rows_ntt = []
        for label, sig in named_signals:
            res = ntt_autocorr_crests(sig, n, rev2n, roots2n)
            res["signal"] = label
            rows_ntt.append(res)
        ntt_results[f"N=2^{exp_n}"] = rows_ntt

        if exp_n <= 16:
            rev_n, roots_n = make_fft_plan(n)
            rows_fft = []
            for idx in range(0, len(named_signals), 2):
                lbl1, s1 = named_signals[idx]
                if idx + 1 < len(named_signals):
                    lbl2, s2 = named_signals[idx + 1]
                    r1, r2 = fft_spectral_crest_pair(s1, s2, n, rev_n, roots_n)
                    r1["signal"] = lbl1
                    r2["signal"] = lbl2
                    rows_fft.append(r1)
                    rows_fft.append(r2)
                else:
                    r1, _ = fft_spectral_crest_pair(s1, None, n, rev_n, roots_n)
                    r1["signal"] = lbl1
                    rows_fft.append(r1)
            fft_results[f"N=2^{exp_n}"] = rows_fft

    # Log-axis Dirichlet polynomial crest factor for mu and lambda across N in {2^10, 2^12, 2^14, 2^16}
    dirichlet_rows = []
    sqf_norm_const = math.sqrt(6.0 / (math.pi * math.pi))
    log_tbl = [0.0] + [math.log(i) for i in range(1, (1 << 16) + 1)]
    dir_plan = make_fft_plan(16384)
    for exp_n in (10, 12, 14, 16):
        n = 1 << exp_n
        t_grid_mu, vals_mu = eval_dirichlet_grid_fft(mu, n, log_tbl=log_tbl, plan=dir_plan)
        t_grid_lam, vals_lam = eval_dirichlet_grid_fft(lam, n, log_tbl=log_tbl, plan=dir_plan)

        # Top separated grid maximum refined with direct cos/sin
        mags_mu = [(abs(v), i) for i, v in enumerate(vals_mu)]
        mags_mu.sort(reverse=True)
        best_mu_t, best_mu_pk = refine_dirichlet_peak(mu, n, t_grid_mu[mags_mu[0][1]], half_span=0.05, step=0.005)

        mags_lam = [(abs(v), i) for i, v in enumerate(vals_lam)]
        mags_lam.sort(reverse=True)
        best_lam_t, best_lam_pk = refine_dirichlet_peak(lam, n, t_grid_lam[mags_lam[0][1]], half_span=0.05, step=0.005)

        mu_rms = sqf_norm_const * math.sqrt(n)
        lam_rms = math.sqrt(n)
        dirichlet_rows.append({
            "exp_n": exp_n,
            "N": n,
            "log_N": math.log(n),
            "mu_peak_mag": best_mu_pk,
            "mu_peak_t": best_mu_t,
            "mu_l2_rms": mu_rms,
            "mu_crest_log": best_mu_pk / mu_rms,
            "lam_peak_mag": best_lam_pk,
            "lam_peak_t": best_lam_t,
            "lam_l2_rms": lam_rms,
            "lam_crest_log": best_lam_pk / lam_rms,
        })

    log_ns = [r["log_N"] for r in dirichlet_rows]
    mu_crests = [r["mu_crest_log"] for r in dirichlet_rows]
    lam_crests = [r["lam_crest_log"] for r in dirichlet_rows]
    dirichlet_fits = {
        "mu_crest_vs_logN": fit_ols(log_ns, mu_crests),
        "mu_log_crest_vs_logN_power_alpha": fit_ols(log_ns, [math.log(c) for c in mu_crests]),
        "lam_crest_vs_logN": fit_ols(log_ns, lam_crests),
        "lam_log_crest_vs_logN_power_alpha": fit_ols(log_ns, [math.log(c) for c in lam_crests]),
    }

    return {
        "primes15": primes15,
        "ntt_autocorrelation": ntt_results,
        "additive_fft_spectral_crest": fft_results,
        "log_axis_dirichlet_crest": dirichlet_rows,
        "dirichlet_scaling_fits": dirichlet_fits,
        "elapsed_seconds": time.perf_counter() - t0,
    }


def main() -> None:
    t_start = time.perf_counter()
    sieve_data = build_sieve(N_MAX)
    t_s = time.perf_counter()
    seg_data = build_segmented_f34_f35(sieve_data["small_primes"])
    t_seg = time.perf_counter()
    self_tests = run_self_tests(sieve_data, seg_data)
    t_st = time.perf_counter()
    exp_a = run_experiment_a(sieve_data, seg_data)
    t_a = time.perf_counter()
    exp_b = run_experiment_b(sieve_data)
    t_b = time.perf_counter()

    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    total_sec = time.perf_counter() - t_start

    timings = {
        "sieve_s": t_s - t_start,
        "segmented_f34_f35_s": t_seg - t_s,
        "self_tests_s": t_st - t_seg,
        "exp_a_s": t_a - t_st,
        "exp_b_s": t_b - t_a,
    }
    print("phase_timings:", json.dumps(timings))

    payload = {
        "probe": "Probe CC-4: Fibonacci Gear Log-Grid, PseudoLucasLimiters, Burau/Newton Coalescence, NTT & Log-Axis Crest",
        "N_max": N_MAX,
        "F_35": F_35,
        "runtime_seconds": total_sec,
        "peak_rss_mb": rss_kb / 1024.0,
        "self_tests": self_tests,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
    }

    OUT_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    print(f"all_self_tests_ok={self_tests['all_self_tests_ok']}")
    print(f"runtime_seconds={total_sec:.3f}s  peak_rss_mb={rss_kb / 1024.0:.2f} MB")
    print("self_tests:", json.dumps(self_tests, indent=2))
    print("exp_a_summary:", json.dumps(exp_a["summary"], indent=2))
    print("dirichlet_crest:", json.dumps(exp_b["log_axis_dirichlet_crest"], indent=2))
    print("dirichlet_fits:", json.dumps(exp_b["dirichlet_scaling_fits"], indent=2))


if __name__ == "__main__":
    main()
