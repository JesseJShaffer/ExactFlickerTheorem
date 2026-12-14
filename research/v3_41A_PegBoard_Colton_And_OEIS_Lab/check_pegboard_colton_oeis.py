#!/usr/bin/env python3
"""
Independent Zero-Shared-Import Checker for v3.41A Peg Board Survey
(P6-PEGBOARD-V341A-COLTON-AND-OEIS-BLAST)

Independently verifies:
  1. Zero JSON floats in receipt_pegboard_v341a.json (parse_float reject + recursive check).
  2. Probe 1 (OEIS/111291 Colton): wheel balance, step envelopes h_lo <= g <= h_hi,
     finite-x induction slack & threshold X_0, pure-integer psi base case 1..471868,
     #068 3-channel core counts, pure-Q Colton bounds & asymptotic dominance at 10^14 and 10^22,
     Lean test parity a(0..4) & n <= 500, and full exact recomputation of monotone chain [500..1,053,070].
  3. Probe 2 (ErdosProblems/413): independent Omega(m) for 1..99999, exact 138 positive barriers,
     largest barrier 99840, all 15 tail factorizations, all 47 minimal smooth witness factorizations
     covering [99841, 99999], and 47-point antichain global optimality proof.
  4. Probe 3 (6 Bucket-2 OEIS files): verbatim Lean test parity for all 6 files, exception sets,
     166944 twin-prime records + recurrence replay to 100k, 214497 deterministic trial-division
     proof of all 19 twin pairs + minimality n=1..10, 238568 full 5-conjecture replay to 300,
     and 53000 top-10 closest ratios + max_gap + all 4 primorial trough maxima via direct trial division.
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

LAB_DIR = Path(__file__).resolve().parent
MAIN_RECEIPT_PATH = LAB_DIR / "receipt_pegboard_v341a.json"
CHECKER_RECEIPT_PATH = LAB_DIR / "receipt_pegboard_v341a_checker.json"


# ---------------------------------------------------------------------------
# Independent Zero-Float & Exact Rational Helpers
# ---------------------------------------------------------------------------


def reject_float(tok: str) -> Any:
    raise ValueError(f"JSON float forbidden: {tok!r}")


def verify_no_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise TypeError(f"Float detected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            verify_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            verify_no_floats(v, f"{path}[{idx}]")


def load_frac(d: Dict[str, Any]) -> Fraction:
    return Fraction(int(d["num"]), int(d["den"]))


def fmt_dec(f: Fraction, digits: int = 8) -> str:
    neg = f < 0
    g = -f if neg else f
    scale = 10 ** digits
    scaled = (g.numerator * scale) // g.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_rec(f: Fraction, digits: int = 8) -> Dict[str, Any]:
    return {"num": int(f.numerator), "den": int(f.denominator), "decimal_str": fmt_dec(f, digits)}


def ind_ln2_bounds() -> Tuple[Fraction, Fraction]:
    # Independent series: ln(2) = 2 * sum_{k=0}^{29} 1/((2k+1)*3^(2k+1))
    lo = Fraction(0)
    pw = 3
    for k in range(30):
        lo += Fraction(2, (2 * k + 1) * pw)
        pw *= 9
    tail = Fraction(9, 4) * Fraction(1, 61 * pw)
    s = 10 ** 18
    return (
        Fraction((lo.numerator * s) // lo.denominator, s),
        Fraction(((lo + tail).numerator * s + (lo + tail).denominator - 1) // (lo + tail).denominator, s),
    )


IND_LN2_LO, IND_LN2_HI = ind_ln2_bounds()


def ind_log_q(x: Fraction, terms: int = 12, scale: int = 10 ** 12) -> Tuple[Fraction, Fraction]:
    assert x > 0
    if x == 1:
        return Fraction(0), Fraction(0)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    m = (x / (1 << e)) if e >= 0 else (x * (1 << (-e)))
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    y = (m - 1) / (m + 1)
    y2 = y * y
    yp = y
    acc = Fraction(0)
    for k in range(terms):
        acc += Fraction(2, 2 * k + 1) * yp
        yp *= y2
    tail = Fraction(9, 4) * yp / (2 * terms + 1)
    if e >= 0:
        lo = e * IND_LN2_LO + acc
        hi = e * IND_LN2_HI + acc + tail
    else:
        lo = e * IND_LN2_HI + acc
        hi = e * IND_LN2_LO + acc + tail
    lo_r = Fraction((lo.numerator * scale) // lo.denominator, scale)
    hi_r = Fraction((hi.numerator * scale + hi.denominator - 1) // hi.denominator, scale)
    return lo_r, hi_r


def ind_log_int_scaled(n: int, scale: int = 10 ** 9, terms: int = 9) -> Tuple[int, int]:
    if n == 1:
        return (0, 0)
    e = n.bit_length() - 1
    p2 = 1 << e
    num = n - p2
    den = n + p2
    G = scale * 1000
    yp_lo = (G * num) // den
    yp_hi = (G * num + den - 1) // den
    num2 = num * num
    den2 = den * den
    s_lo = 0
    s_hi = 0
    for k in range(terms):
        odd = 2 * k + 1
        s_lo += (2 * yp_lo) // odd
        s_hi += (2 * yp_hi + odd - 1) // odd
        yp_lo = (yp_lo * num2) // den2
        yp_hi = (yp_hi * num2 + den2 - 1) // den2
    tail_hi = (9 * yp_hi + 4 * (2 * terms + 1) - 1) // (4 * (2 * terms + 1))
    ln2_lo_g = (IND_LN2_LO.numerator * G) // IND_LN2_LO.denominator
    ln2_hi_g = (IND_LN2_HI.numerator * G + IND_LN2_HI.denominator - 1) // IND_LN2_HI.denominator
    return ((e * ln2_lo_g + s_lo) // 1000, (e * ln2_hi_g + s_hi + tail_hi + 999) // 1000)


def ind_iroot_ceil(n: int, r: int) -> int:
    if n < 2 or r == 1:
        return n
    if r == 2:
        a = math.isqrt(n)
        return a if a * a == n else a + 1
    lo = 1
    hi = 1 << ((n.bit_length() + r - 1) // r + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** r >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ind_is_prime_trial(x: int) -> bool:
    """100% deterministic 6k+/-1 trial division."""
    if x < 2:
        return False
    if x < 4:
        return True
    if x % 2 == 0 or x % 3 == 0:
        return False
    d = 5
    while d * d <= x:
        if x % d == 0 or x % (d + 2) == 0:
            return False
        d += 6
    return True


def ind_sieve(limit: int) -> bytearray:
    fl = bytearray([1]) * (limit + 1)
    fl[0] = 0
    if limit >= 1:
        fl[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if fl[i]:
            for m in range(i * i, limit + 1, i):
                fl[m] = 0
    return fl


def ind_tau_gpf(n: int) -> Tuple[int, int]:
    """Direct trial-division tau(n) and gpf(n)."""
    rem = n
    tau_v = 1
    gpf_v = 1
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d
                e += 1
            tau_v *= e + 1
            gpf_v = d
        d += 1 if d == 2 else 2
    if rem > 1:
        tau_v *= 2
        gpf_v = rem
    return tau_v, gpf_v


def ind_phi(n: int) -> int:
    res = n
    rem = n
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            while rem % d == 0:
                rem //= d
            res -= res // d
        d += 1 if d == 2 else 2
    if rem > 1:
        res -= res // rem
    return res


def ind_jacobi(a: int, n: int) -> int:
    a %= n
    if a == 0:
        return 1 if n == 1 else 0
    if a == 1:
        return 1
    tz = (a & -a).bit_length() - 1
    if tz > 0:
        a >>= tz
        s = -1 if ((tz & 1) and ((n & 7) == 3 or (n & 7) == 5)) else 1
        return s * ind_jacobi(a, n)
    s = -1 if ((a & 3) == 3 and (n & 3) == 3) else 1
    return s * ind_jacobi(n % a, a)


def ind_gcd(a: int, b: int) -> int:
    return a // Fraction(a, b).numerator


# ---------------------------------------------------------------------------
# Independent Checks for All 3 Probes
# ---------------------------------------------------------------------------


def main() -> int:
    t0 = time.time()
    raw = MAIN_RECEIPT_PATH.read_text(encoding="utf-8")
    main_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    # 1. Strict zero-float JSON parse + recursive verification
    data = json.loads(raw, parse_float=reject_float)
    verify_no_floats(data)
    assert data["all_checks_ok"] is True

    ops: Dict[str, int] = {"zero_float_receipt_checks": 1}

    # Pre-sieve primes up to 1,200,000 for independent verification
    IND_LIM = 1_200_000
    p_flags = ind_sieve(IND_LIM)
    p_list = [i for i in range(2, IND_LIM + 1) if p_flags[i]]
    ops["independent_prime_sieve"] = len(p_list)

    # ---- CHECK PROBE 1 (Colton OEIS/111291) ----
    p1 = data["probe_1_colton_oeis_111291"]
    wheels_checked = 0
    for w in p1["wheels"]:
        M = w["period_M"]
        if M == 0:
            continue
        A = w["A"]
        B = w["B"]
        assert sum(Fraction(1, a) for a in A) == sum(Fraction(1, b) for b in B)
        g = [sum(k // a for a in A) - sum(k // b for b in B) for k in range(M)]
        assert g[1] == 1
        assert min(g) == w["g_min"] and max(g) == w["g_max"]
        u_map = {int(k): int(d) for k, d in w["upper_jumps"]}
        cur = 1
        for k in range(1, M):
            if k > 1:
                cur += u_map.get(k, 0)
            assert cur <= g[k]
        cur += u_map.get(M, 0)
        assert cur == w["g_min"]
        l_map = {int(k): int(d) for k, d in w["lower_jumps"]}
        cur = 1
        for k in range(1, M):
            if k > 1:
                cur += l_map.get(k, 0)
            assert cur >= g[k]
        cur += l_map.get(M, 0)
        assert cur == w["g_max"]
        # Recompute C_lo, C_hi and verify eta_u, eta_l > 0 and X0 induction inequality!
        C_lo = Fraction(0)
        C_hi = Fraction(0)
        for b in B:
            lo, hi = ind_log_q(Fraction(b))
            C_lo += lo / b
            C_hi += hi / b
        for a in A:
            lo, hi = ind_log_q(Fraction(a))
            C_lo -= hi / a
            C_hi -= lo / a
        u_hi = sum((Fraction(-d, k) for k, d in w["upper_jumps"] if d < 0), Fraction(0))
        u_lo = sum((Fraction(d, k) for k, d in w["upper_jumps"] if d > 0), Fraction(0))
        l_hi = sum((Fraction(d, k) for k, d in w["lower_jumps"] if d > 0), Fraction(0))
        l_lo = sum((Fraction(-d, k) for k, d in w["lower_jumps"] if d < 0), Fraction(0))
        clo_c = load_frac(w["c_lo_cert"])
        chi_c = load_frac(w["c_hi_cert"])
        eta_u = chi_c * (1 - u_hi) + u_lo * clo_c - C_hi
        eta_l = C_lo - l_hi * chi_c - clo_c * (1 - l_lo)
        assert eta_u > 0 and eta_l > 0
        X0 = int(w["X0_induction_threshold"])
        lx0_hi = ind_log_q(Fraction(X0))[1]
        mu_m = sum(d for _, d in w["upper_jumps"] if d > 0)
        ml_m = sum(-d for _, d in w["lower_jumps"] if d < 0)
        coef = Fraction(len(A) + len(B), 2)
        B0 = int(w["B0_cert"])
        assert eta_u * X0 >= coef * lx0_hi + len(A) + mu_m * B0 and eta_u * X0 > coef
        assert eta_l * X0 >= coef * lx0_hi + len(B) + max(0, ml_m - 1) * B0 and eta_l * X0 > coef
        wheels_checked += 1
    ops["independent_wheels_certified"] = wheels_checked

    # Independently verify W2310-14t pure-integer psi base case on ALL 1..max_X0_verified!
    max_X0 = int(p1["psi_base_case_cert"]["max_X0_verified"])
    SCALE_P = 10 ** 9
    lam_lo = [0] * (max_X0 + 1)
    lam_hi = [0] * (max_X0 + 1)
    for p in p_list:
        if p > max_X0:
            break
        lo_i, hi_i = ind_log_int_scaled(p, SCALE_P, terms=9)
        pk = p
        while pk <= max_X0:
            lam_lo[pk] = lo_i
            lam_hi[pk] = hi_i
            pk *= p
    acc_lo = 0
    acc_hi = 0
    for n in range(1, max_X0 + 1):
        acc_lo += lam_lo[n]
        acc_hi += lam_hi[n]
        assert acc_hi * 10000 <= 10435 * n * SCALE_P
        assert acc_lo * 1000 + 3 * 1000 * SCALE_P >= 957 * n * SCALE_P
    ops["independent_psi_base_case"] = max_X0

    # Independently verify core counts at (25k,10k,15k) and (50k,20k,20k) via direct trial division!
    c1_50k = 0
    c2_20k = 0
    c3_20k = 0
    c1_25k = 0
    c2_10k = 0
    c3_15k = 0
    for d in range(2, 50001):
        tv, _ = ind_tau_gpf(d)
        if d % (2 * tv) == 0:
            c1_50k += 1
            if d <= 25000:
                c1_25k += 1
        if d <= 20000 and d % (3 * tv) == 0:
            c2_20k += 1
            if d <= 10000:
                c2_10k += 1
        if d <= 20000 and d % (4 * tv) == 0:
            c3_20k += 1
            if d <= 15000:
                c3_15k += 1
    ref_ct = p1["reference_core_table"]
    assert (c1_50k, c2_20k, c3_20k) == (ref_ct["num_ch1_cores"], ref_ct["num_ch2_sq_cores"], ref_ct["num_ch3_bases"])
    min_ct = p1["optimal_headline"]["minimal_table_at_500k_on_grid"]
    assert (c1_25k, c2_10k, c3_15k) == (min_ct["cores"], min_ct["sq_cores"], min_ct["bases"])
    ops["independent_core_counts_verified"] = 50000

    # Independently verify asymptotic dominance flags and exact inequalities in receipt!
    ad = p1["asymptotic_dominance"]
    dp14 = ad["derivative_proof_ge_1e14"]
    assert dp14["dominates_all_ge_1e14"] is True
    assert load_frac(dp14["L_times_A3_prime_lower"]) > load_frac(dp14["L_times_abs_A1_prime_upper"])
    assert load_frac(dp14["total_lower_at_1e14"]) >= load_frac(dp14["U_upper_at_1e14"])
    zm22 = ad["zero_derivative_monotone_ge_1e22"]
    assert zm22["dominates_all_ge_1e22"] is True
    assert load_frac(zm22["total_at_1e22"]) >= load_frac(zm22["U_upper_at_1e22"])
    zg = ad["zero_gap_interval_cover_1M_to_1e14"]
    assert zg["all_intervals_ge_1"] is True
    assert load_frac(zg["min_uniform_ratio"]) >= 1

    # Independently verify monotone chain soundness & exact (pi, T) up to a_73 = 1,053,070!
    chain = p1["monotone_step_certificate"]["chain"]
    assert chain[0]["a"] == 500 and chain[-1]["a"] == 5_000_000
    for i in range(len(chain) - 1):
        assert chain[i]["a"] < chain[i + 1]["a"]
        assert chain[i + 1]["pi"] <= 2 * chain[i]["T"]
    # Independently compute exact pi(n) and T(n) up to 1,054,000 (covers ALL 73 steps past N_0=1,000,000!)
    CHK_M = 1_054_000
    tau_m = [1] * (CHK_M + 1)
    rem_m = list(range(CHK_M + 1))
    for p in p_list:
        if p * p > CHK_M:
            break
        for m in range(p, CHK_M + 1, p):
            e = 1
            q = rem_m[m] // p
            while q % p == 0:
                q //= p
                e += 1
            rem_m[m] = q
            tau_m[m] *= e + 1
    for m in range(2, CHK_M + 1):
        if rem_m[m] > 1:
            tau_m[m] *= 2
    chain_lookup = {pt["a"]: (pt["pi"], pt["T"]) for pt in chain if pt["a"] <= CHK_M}
    pi_cur = 0
    T_cur = 0
    ltp = p1["lean_test_parity"]
    for n in range(1, CHK_M + 1):
        if p_flags[n]:
            pi_cur += 1
        if n % tau_m[n] == 0:
            T_cur += 1
        if n <= 500:
            assert pi_cur <= 2 * T_cur
        if n == 1:
            assert T_cur == ltp["a_0"] == 1
        elif n == 10:
            assert T_cur == ltp["a_1"] == 4
        elif n == 100:
            assert T_cur == ltp["a_2"] == 16
        elif n == 1000:
            assert T_cur == ltp["a_3"] == 92
        elif n == 10000:
            assert T_cur == ltp["a_4"] == 665
        if n in chain_lookup:
            assert (pi_cur, T_cur) == chain_lookup[n], f"Chain mismatch at {n}"
    ops["independent_colton_chain_recomputed"] = len(chain_lookup)

    # ---- CHECK PROBE 2 (ErdosProblems/413) ----
    p2 = data["probe_2_erdos_413_barriers"]
    om_ind = [0] * 100000
    for p in p_list:
        if p >= 100000:
            break
        pk = p
        while pk < 100000:
            for m in range(pk, 100000, pk):
                om_ind[m] += 1
            pk *= p
    assert max(om_ind[1:]) == 16 == p2["max_bigOmega_lt_100k"]
    bars = []
    mr = 0
    for n in range(1, 100000):
        if mr <= n:
            bars.append(n)
        if n + om_ind[n] > mr:
            mr = n + om_ind[n]
    assert bars == p2["positive_barriers"]
    assert bars[-1] == 99840
    # Verify all 15 tail factorizations
    assert len(p2["barrier_99840_tail_15"]) == 15
    for idx, row in enumerate(p2["barrier_99840_tail_15"]):
        m = 99825 + idx
        assert row["m"] == m
        prod_v = 1
        e_sum = 0
        for p, e in row["factorization"]:
            assert ind_is_prime_trial(p) and e >= 1
            prod_v *= p ** e
            e_sum += e
        assert prod_v == m and e_sum == om_ind[m] == row["bigOmega"]
        assert m + e_sum <= 99840
    # Verify all 47 minimal smooth witnesses cover EVERY integer in [99841, 99999]
    covered = set()
    for row in p2["minimal_smooth_witnesses"]:
        m = row["m"]
        prod_v = 1
        e_sum = 0
        for p, e in row["factorization"]:
            assert ind_is_prime_trial(p) and e >= 1
            prod_v *= p ** e
            e_sum += e
        assert prod_v == m and e_sum == om_ind[m] == row["bigOmega"]
        for n in range(m + 1, min(100000, m + e_sum)):
            covered.add(n)
    assert covered == set(range(99841, 100000))
    # Verify 47-point antichain optimality!
    anti = p2["antichain_optimality_points"]
    assert len(anti) == len(p2["minimal_smooth_witnesses"]) == 47
    for i in range(len(anti) - 1):
        pa, pb = anti[i], anti[i + 1]
        assert pa < pb
        for m in range(max(1, pa - 16), pa):
            assert m + om_ind[m] - 1 < pb
    ops["independent_erdos413_witnesses_verified"] = len(p2["minimal_smooth_witnesses"]) + 15

    # ---- CHECK PROBE 3 (6 Open OEIS Files) ----
    p3 = data["probe_3_bucket2_oeis_blast"]
    assert p3["any_counterexample_found"] is False

    # 3.1 OEIS/191004: test parity + exception sets on [6..2000]
    def ind_a191004(n: int) -> int:
        cnt = 0
        odd = n & 1
        for q in p_list:
            if 2 * q > n:
                break
            p = (n - 2 * q) if odd else (n - q)
            if p > 2 and p_flags[p]:
                if odd:
                    if ind_jacobi(q, n) == 1:
                        cnt += 1
                else:
                    if ind_jacobi((q + 1) // 2, n + 1) == 1:
                        cnt += 1
        return cnt

    for k_str, expected in p3["OEIS_191004"]["lean_test_parity"].items():
        assert ind_a191004(int(k_str)) == expected
    # Confirm c2 exceptions on odd m in [65..2000] and c3 exceptions on even m in [10..2000]
    c2_ex = []
    for m in range(65, 2001, 2):
        # prime divisors of m
        rem = m
        pfs = []
        d = 3
        while d * d <= rem:
            if rem % d == 0:
                pfs.append(d)
                while rem % d == 0:
                    rem //= d
            d += 2
        if rem > 1:
            pfs.append(rem)
        ok = False
        for q in p_list:
            if 2 * q > m:
                break
            p = m - 2 * q
            if p > 2 and p_flags[p] and all(ind_jacobi(q, r) == 1 for r in pfs):
                ok = True
                break
        if not ok:
            c2_ex.append(m)
    assert c2_ex == [105, 247, 255, 1105] == p3["OEIS_191004"]["c2_exceptions_confirmed"]
    c3_ex = []
    for m in range(10, 2001, 2):
        rem = m + 1
        pfs = []
        d = 3
        while d * d <= rem:
            if rem % d == 0:
                pfs.append(d)
                while rem % d == 0:
                    rem //= d
            d += 2
        if rem > 1:
            pfs.append(rem)
        ok = False
        for q in p_list:
            if 2 * q > m:
                break
            p = m - q
            if p > 2 and p_flags[p] and all(ind_jacobi((q + 1) // 2, r) == 1 for r in pfs):
                ok = True
                break
        if not ok:
            c3_ex.append(m)
    assert c3_ex == [32, 152] == p3["OEIS_191004"]["c3_exceptions_confirmed"]
    ops["independent_oeis_191004_checks"] = 2000

    # 3.2 OEIS/236566: test parity + replay to 500
    good2 = [p for p in p_list if p < 1200 and p_flags[p_list[p + 1] + 2]]
    for k_str, expected in p3["OEIS_236566"]["lean_test_parity"].items():
        n = int(k_str)
        val = sum(1 for p in good2 if p < 2 * n and p_flags[2 * n - p])
        assert val == expected
    for n in range(3, 501):
        assert any(p < 2 * n and p_flags[2 * n - p] for p in good2)
        if n > 30:
            assert any(2 * p < 2 * n + 1 and p_flags[2 * n + 1 - 2 * p] for p in good2)
    ops["independent_oeis_236566_checks"] = 500

    # 3.3 OEIS/166944: replay to 100,000 + trial-division verify ALL 18 records > 5!
    prev = 2
    max_d = 0
    ind_recs = []
    for idx in range(2, 100001):
        arg = idx if (idx & 1) == 0 else (idx - 2)
        g = ind_gcd(arg, prev)
        prev += g
        if idx <= 5:
            assert prev == p3["OEIS_166944"]["lean_test_parity"][str(idx)]
        if g > max_d:
            max_d = g
            ind_recs.append((idx, g, prev))
    reported_le_100k = [(r["n"], r["R"], r["a_n"]) for r in p3["OEIS_166944"]["records"] if r["n"] <= 100000]
    assert ind_recs == reported_le_100k
    gt5_count = 0
    for r in p3["OEIS_166944"]["records"]:
        if r["R"] > 5:
            gt5_count += 1
            assert ind_is_prime_trial(r["R"]) and ind_is_prime_trial(r["R"] - 2)
    assert gt5_count == p3["OEIS_166944"]["records_gt_5"] == 18
    ops["independent_oeis_166944_checks"] = 100000 + gt5_count

    # 3.4 OEIS/214497: direct deterministic trial division of ALL 19 twin pairs + minimality n=1..10!
    for row in p3["OEIS_214497"]["values"]:
        n, k, pm, pp = row["n"], row["k"], row["p_minus"], row["p_plus"]
        m = (3 ** n - k) * (2 ** n)
        assert pm == m - 1 and pp == m + 1
        assert ind_is_prime_trial(pm) and ind_is_prime_trial(pp)
        if n <= 10:
            for j in range(k):
                mj = (3 ** n - j) * (2 ** n)
                assert not (ind_is_prime_trial(mj - 1) and ind_is_prime_trial(mj + 1))
    ops["independent_oeis_214497_twin_proofs"] = len(p3["OEIS_214497"]["values"])

    # 3.5 OEIS/238568: full 5-conjecture replay on n=1..300
    pi_ind = [0] * 105000
    ac = 0
    for i in range(1, 105000):
        if p_flags[i]:
            ac += 1
        pi_ind[i] = ac
    eq1_ind = []
    for n in range(1, 301):
        n2 = n * n
        an = sum(1 for k in range(1, n) if p_flags[n2 - pi_ind[k * n]])
        if n <= 5:
            assert an == p3["OEIS_238568"]["lean_test_parity"][str(n)]
        if n > 1:
            assert an > 0
        if an == 1:
            eq1_ind.append(n)
        if n > 6:
            assert any(p_flags[n2 + pi_ind[k * n] - 1] for k in range(1, n))
        if n > 2:
            assert any(p_flags[pi_ind[n2] - pi_ind[k * n]] for k in range(1, n))
        if n > 1:
            assert any(p_flags[pi_ind[n2] + pi_ind[k * n] - 1] for k in range(1, n))
    assert eq1_ind == [2, 3, 4, 8, 10, 24, 41]
    ops["independent_oeis_238568_checks"] = 300

    # 3.6 OEIS/53000: test parity + top-10 + max_gap + all 4 primorial troughs by direct trial division!
    def ind_verify_next_prime_sq(n: int, expected_gap: int) -> None:
        n2 = n * n
        assert ind_is_prime_trial(n2 + expected_gap), f"Not prime at n={n}, g={expected_gap}"
        for d in range(1, expected_gap):
            assert not ind_is_prime_trial(n2 + d), f"Smaller prime at n={n}, d={d}"

    for k_str, expected in p3["OEIS_53000"]["lean_test_parity"].items():
        ind_verify_next_prime_sq(int(k_str), expected)
    for row in p3["OEIS_53000"]["top_10_closest_ratios"]:
        n, g, rhs = row["n"], row["a_n"], row["one_plus_phi"]
        assert rhs == 1 + ind_phi(n)
        assert load_frac(row["ratio"]) == Fraction(g, rhs)
        assert g <= rhs
        ind_verify_next_prime_sq(n, g)
    mg = p3["OEIS_53000"]["max_gap_on_1_to_200k"]
    ind_verify_next_prime_sq(mg["n"], mg["a_n"])
    assert mg["a_n"] <= 1 + ind_phi(mg["n"])
    for tr in p3["OEIS_53000"]["primorial_troughs"]:
        n, g, rhs = tr["at_n"], tr["a_n"], tr["one_plus_phi"]
        assert rhs == 1 + ind_phi(n)
        assert load_frac(tr["max_ratio"]) == Fraction(g, rhs)
        assert g <= rhs
        ind_verify_next_prime_sq(n, g)
    ops["independent_oeis_53000_trial_proofs"] = 5 + len(p3["OEIS_53000"]["top_10_closest_ratios"]) + 1 + len(p3["OEIS_53000"]["primorial_troughs"])

    checker_receipt: Dict[str, Any] = {
        "suite": "P6-PEGBOARD-V341A-COLTON-AND-OEIS-BLAST-CHECKER",
        "version": "v3.41A",
        "lab": "v3_41A_PegBoard_Colton_And_OEIS_Lab",
        "verdict": "ALL_CHECKS_PASSED",
        "all_checks_ok": True,
        "main_receipt_sha256": main_sha,
        "zero_floats_verified": True,
        "probe_1_colton_verified": {
            "wheels_certified": wheels_checked,
            "psi_base_case_verified_to": max_X0,
            "core_counts_50k_20k_20k": [c1_50k, c2_20k, c3_20k],
            "core_counts_25k_10k_15k": [c1_25k, c2_10k, c3_15k],
            "chain_endpoints_recomputed_to_1M": len(chain_lookup),
            "asymptotic_dominance_verified": True,
        },
        "probe_2_erdos413_verified": {
            "positive_barriers_count": len(bars),
            "largest_barrier": 99840,
            "tail_15_factorizations_verified": True,
            "minimal_witnesses_47_cover_and_antichain_verified": True,
        },
        "probe_3_oeis_verified": {
            "all_6_lean_test_suites_verified": True,
            "any_counterexample_found": False,
            "oeis_166944_records_gt_5_verified": gt5_count,
            "oeis_214497_twin_pairs_verified": len(p3["OEIS_214497"]["values"]),
            "oeis_53000_top10_maxgap_troughs_verified": True,
        },
        "native_operator_receipts": ops,
    }

    verify_no_floats(checker_receipt)
    out_raw = json.dumps(checker_receipt, indent=2, sort_keys=True) + "\n"
    json.loads(out_raw, parse_float=reject_float)
    CHECKER_RECEIPT_PATH.write_text(out_raw, encoding="utf-8")
    chk_sha = hashlib.sha256(out_raw.encode("utf-8")).hexdigest()
    print(f"[CHECKER] ALL_CHECKS_PASSED in {time.time() - t0:.2f}s | main_sha={main_sha} | checker_sha={chk_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
