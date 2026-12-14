#!/usr/bin/env python3
"""
Stage H3 Python HPC Gate G0 Verification Suite (v1.15.3 Hardening).

Pure-integer / Fraction exact verification (ZERO float->int casts, ZERO gmpy2):
  1. #059 / #064 / #146 Lossless Exact Species, Chain-3 (ell >= 1) vs LPF-Residual (ell = 0),
     LPF-Disjoint Fibers, Native Omega v4.0 Rotor, and #043 Affine Quotas (n in [1, 2000]).
  2. #111 Periodic Mod-30/210 Goldbach Midpoint Coverage & Timing Benchmark (M in [3, 30030]+).
  3. #125 Korial Corridor Positivity, wOrthZ == wOrth, DC-lock, Zero-Mean, and Parseval E_2.
  4. Stage H3 MURHPC Clean-Room Checks (FiberSpace patterns: paired-ray periodic mask,
     2-to-1 collapse iff p | 2M, rescueRows <= 2*len(ps), window_div_mod, ownerCodeMerge,
     stage_duplicate, and SegmentSummary fold invariance).
  5. Stage H3 ES_Zeros Compute Clean-Room Checks (Step160 / Step164 / Step165 / Step21 / Step37:
     sqrt(N) cut-line quadratic & multi-ray scaling k = ab, ProperStrike, sqrt_quotient_reciprocity,
     Mode 03 Ramanujan W_6 & W_420 15-mul Kronecker fold, DC-bias invariance, Parseval conservation,
     single-carry homomorphic dot equivariance, O(1) localShiftWitness, shared-core resurrection,
     Q=1 dead-zone, and G4 reciprocal carry mirror law).
  6. G2.64-G2.66 & R23/R24 Wave-Grid Checks (ProjRat Cayley cone + Z-Mobius J-ESC,
     wheelProjZ _|_ wheelResidZ & nuAdmWheel multiplicativity, Q_m = L_m / P_m# 5-species product
     & Euler pincers, and #013/R23/R24 twin wave-shear transport + p=13 vs p=37 dichotomy).

Writes JSON receipt to:
  ExactFlickerTheorem/Python/v1_15_3_hardening_gate_g0.json
"""
from __future__ import annotations

import itertools
import json
import math
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Shared Exact Integer Helpers
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def min_fac(n: int) -> int:
    """Matches Lean Nat.minFac for n >= 0 (minFac 0 = 2, minFac 1 = 1, minFac n = LPF(n) for n >= 2)."""
    if n == 0:
        return 2
    if n == 1:
        return 1
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    d = 5
    while d * d <= n:
        if n % d == 0:
            return d
        if n % (d + 2) == 0:
            return d + 2
        d += 6
    return n


def factorize(n: int) -> Dict[int, int]:
    """Exact prime-power factorization of n >= 1."""
    if n <= 1:
        return {}
    factors: Dict[int, int] = {}
    rem = n
    while rem > 1:
        p = min_fac(rem)
        e = 0
        while rem % p == 0:
            rem //= p
            e += 1
        factors[p] = e
    return factors


def nat_mod(a: int, b: int) -> int:
    """Lean Nat.mod semantics (a % 0 = a)."""
    return a if b == 0 else a % b


def nat_div(a: int, b: int) -> int:
    """Lean Nat.div semantics (a // 0 = 0)."""
    return 0 if b == 0 else a // b


def nat_min(a: int, b: int) -> int:
    return a - max(0, a - b)


def ceil_div_nat(a: int, b: int) -> int:
    return (a + b - 1) // b


def euler_phi(n: int) -> int:
    res = n
    for p in factorize(n):
        res = (res // p) * (p - 1)
    return res


def is_prime_pow(n: int) -> bool:
    if n < 2:
        return False
    return len(factorize(n)) == 1


# ---------------------------------------------------------------------------
# Group 1: #059 / #064 / #146 Lossless Exact Species, LPF Fibers & #043 Quotas
# ---------------------------------------------------------------------------

def local_rsc_exponents(e: int) -> Tuple[int, int, int, int, int]:
    """(linExp, sqExp, cbExp, sqInd, sharedInd) from PrimeExDefinitions."""
    cb = nat_min(e % 2, e // 2)
    lin = (e % 2) - cb
    sq = (e // 2) - cb
    sq_ind = nat_min(1, sq)
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def indexed_rsc5_of(n: int) -> Tuple[int, int, int, int, int, int, int]:
    """Returns (k, j, j0, ell, c0, s, B) matching Lean IndexedRSC5Tuple."""
    if n <= 1:
        return (0, 0, 0, 0, 0, 0, 0)
    fac = factorize(n)
    k = j = ell = s = B = 0
    for e in fac.values():
        lin, sq, cb, sq_ind, shared = local_rsc_exponents(e)
        k += lin
        j += sq_ind
        ell += cb
        s += shared
        B += sq
    return (k, j, j - s, ell, ell - s, s, B)


EXACT_SPECIES_14 = (
    "UNIT",
    "P_A",
    "P_B",
    "SQ_A",
    "SQ_B",
    "SQ_SQ",
    "C_A",
    "SQ_A_C_A",
    "SQ_B_C_A",
    "C_C",
    "P_SQ",
    "P_C",
    "SQ_C",
    "P_SQ_C",
)


def classify_exact_species_14(rsc: Tuple[int, int, int, int, int, int, int]) -> str:
    k, j, j0, ell, c0, s, B = rsc
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if B == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if B == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def classify_pseudo_species_9(rsc: Tuple[int, int, int, int, int, int, int]) -> str:
    k, j, j0, ell, c0, s, B = rsc
    if k == 0 and j == 0 and ell == 0:
        return "PS_UNIT"
    if j == 0 and ell == 0:
        return "PS_PA" if k == 1 else "PS_PB"
    if k == 0 and ell == 0:
        return "PS_SQ"
    if k == 0 and j == 0:
        return "PS_C"
    if ell == 0:
        return "PS_P_SQ"
    if j == 0:
        return "PS_P_C"
    if k == 0:
        return "PS_SQ_C"
    return "PS_P_SQ_C"


def gauss_mul(z1: Tuple[int, int], z2: Tuple[int, int]) -> Tuple[int, int]:
    return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])


def gauss_pow(z: Tuple[int, int], e: int) -> Tuple[int, int]:
    res = (1, 0)
    base = z
    rem = e
    while rem > 0:
        if rem & 1:
            res = gauss_mul(res, base)
        base = gauss_mul(base, base)
        rem >>= 1
    return res


def omega_quarter_turn_rotor(big_omega: int) -> Tuple[int, int]:
    return ((1, 0), (0, 1), (-1, 0), (0, -1))[big_omega % 4]


def triadic_indexed_rotor(k: int, B: int, ell: int) -> Tuple[int, int]:
    p1 = gauss_pow((0, 1), k)
    p2 = gauss_pow((-1, 0), B)
    p3 = gauss_pow((0, -1), ell)
    return gauss_mul(gauss_mul(p1, p2), p3)


def verify_group1_species_and_lpf_fibers() -> dict:
    checks = 0
    species_counts: Dict[str, int] = {sp: 0 for sp in EXACT_SPECIES_14}
    rsc_cache: Dict[int, Tuple[int, int, int, int, int, int, int]] = {}
    sp14_cache: Dict[int, str] = {}
    ps9_cache: Dict[int, str] = {}

    for n in range(1, 2001):
        fac = factorize(n)
        reconstructed = 1
        for p, e in fac.items():
            reconstructed *= pow(p, e)
        assert reconstructed == n
        checks += 1

        rsc = indexed_rsc5_of(n)
        k, j, j0, ell, c0, s, B = rsc
        big_om = sum(fac.values())
        small_om = len(fac)
        assert k + 2 * B + 3 * ell == big_om
        assert k + j0 + ell == small_om
        checks += 2

        sp14 = classify_exact_species_14(rsc)
        ps9 = classify_pseudo_species_9(rsc)
        species_counts[sp14] += 1
        rsc_cache[n] = rsc
        sp14_cache[n] = sp14
        ps9_cache[n] = ps9

        rotor = omega_quarter_turn_rotor(big_om)
        triadic = triadic_indexed_rotor(k, B, ell)
        assert rotor == triadic
        checks += 1

    assert sp14_cache[1] == "UNIT" and ps9_cache[1] == "PS_UNIT"
    assert sp14_cache[96] == "P_C" and ps9_cache[96] == "PS_P_SQ_C"
    assert sp14_cache[32] == "SQ_A_C_A" and ps9_cache[32] == "PS_SQ_C"
    checks += 3

    W = list(range(2, 2001))
    primes_pa = [n for n in W if sp14_cache[n] == "P_A"]
    chain2_ps_sq = [n for n in W if ps9_cache[n] == "PS_SQ"]
    chain3_cube = [
        n
        for n in W
        if sp14_cache[n] != "P_A" and ps9_cache[n] != "PS_SQ" and rsc_cache[n][3] >= 1
    ]
    lpf_residual = [
        n
        for n in W
        if sp14_cache[n] != "P_A" and ps9_cache[n] != "PS_SQ" and rsc_cache[n][3] == 0
    ]

    # Exact pairwise disjointness and conservation on W = [2, 2000]
    s_pa, s_c2, s_c3, s_res = set(primes_pa), set(chain2_ps_sq), set(chain3_cube), set(lpf_residual)
    assert s_pa.isdisjoint(s_c2)
    assert (s_pa | s_c2).isdisjoint(s_c3)
    assert (s_pa | s_c2 | s_c3).isdisjoint(s_res)
    assert len(W) == len(primes_pa) + len(chain2_ps_sq) + len(chain3_cube) + len(lpf_residual)
    assert (s_pa | s_c2 | s_c3 | s_res) == set(W)
    checks += 5

    # LPF-disjoint fibers across all composites in W
    composites = chain2_ps_sq + chain3_cube + lpf_residual
    lpf_fibers: Dict[int, List[int]] = defaultdict(list)
    for n in composites:
        lpf_fibers[min_fac(n)].append(n)

    seen_in_fibers = set()
    for q, fib in sorted(lpf_fibers.items()):
        assert is_prime(q) and q * q <= 2000
        fib_set = set(fib)
        assert seen_in_fibers.isdisjoint(fib_set)
        seen_in_fibers |= fib_set
        checks += 2
    assert seen_in_fibers == set(composites)
    assert sum(len(fib) for fib in lpf_fibers.values()) == len(composites)
    checks += 2

    # Native Omega v4.0 rotor checks on P_A and PS_SQ
    for n in primes_pa:
        big_om = sum(factorize(n).values())
        assert is_prime(n) and big_om == 1
        assert omega_quarter_turn_rotor(big_om) == (0, 1)
        checks += 1
    for n in chain2_ps_sq:
        big_om = sum(factorize(n).values())
        assert big_om % 2 == 0
        rotor = omega_quarter_turn_rotor(big_om)
        assert rotor[1] == 0 and rotor[0] in (1, -1)
        checks += 1

    # #043 Affine Quotas check on sample arithmetic progressions (A, t0, J, r)
    progressions = [
        (6, 0, 50, 1),
        (30, 1, 40, 7),
        (210, 0, 9, 11),
        (12, 2, 35, 5),
        (2, 0, 100, 1),
    ]
    progression_receipts = []
    for A, t0, J, r in progressions:
        vals = [A * t + r for t in range(t0, t0 + J)]
        assert max(vals) <= 2000
        quotas = {sp: sum(1 for x in vals if classify_exact_species_14(indexed_rsc5_of(x)) == sp) for sp in EXACT_SPECIES_14}
        unit_q = quotas["UNIT"]
        prime_pa_q = quotas["P_A"]
        pseudo_sq_q = quotas["SQ_A"] + quotas["SQ_B"] + quotas["SQ_SQ"]
        chain3_q = (
            quotas["C_A"]
            + quotas["SQ_A_C_A"]
            + quotas["SQ_B_C_A"]
            + quotas["C_C"]
            + quotas["P_C"]
            + quotas["SQ_C"]
            + quotas["P_SQ_C"]
        )
        lpf_res_q = quotas["P_B"] + quotas["P_SQ"]
        comp_other_q = chain3_q + lpf_res_q
        assert unit_q + prime_pa_q + pseudo_sq_q + comp_other_q == J
        assert sum(quotas.values()) == J
        # Cross-check against FTDMWindowDeconstruction
        w_vals = [x for x in vals if x >= 2]
        w_pa = [x for x in w_vals if sp14_cache[x] == "P_A"]
        w_c2 = [x for x in w_vals if ps9_cache[x] == "PS_SQ"]
        w_c3 = [x for x in w_vals if sp14_cache[x] != "P_A" and ps9_cache[x] != "PS_SQ" and rsc_cache[x][3] >= 1]
        w_res = [x for x in w_vals if sp14_cache[x] != "P_A" and ps9_cache[x] != "PS_SQ" and rsc_cache[x][3] == 0]
        assert len(w_pa) == prime_pa_q
        assert len(w_c2) == pseudo_sq_q
        assert len(w_c3) == chain3_q
        assert len(w_res) == lpf_res_q
        checks += 6
        progression_receipts.append(
            {
                "A": A,
                "t0": t0,
                "J": J,
                "r": r,
                "unitQuota": unit_q,
                "primePAQuota": prime_pa_q,
                "pseudoSquareQuota": pseudo_sq_q,
                "chain3CubeQuota": chain3_q,
                "lpfResidualQuota": lpf_res_q,
            }
        )

    return {
        "ok": True,
        "checks": checks,
        "window_range": [2, 2000],
        "window_card": len(W),
        "primesPA_count": len(primes_pa),
        "chain2PseudoSq_count": len(chain2_ps_sq),
        "chain3CubeAbsorbers_count": len(chain3_cube),
        "lpfResidualComposites_count": len(lpf_residual),
        "lpf_fiber_primes": sorted(lpf_fibers.keys()),
        "species14_counts_1_to_2000": species_counts,
        "affine_progression_quotas": progression_receipts,
    }


# ---------------------------------------------------------------------------
# Group 2: #111 Periodic Mod-30/210 Goldbach Midpoint Coverage & Benchmark
# ---------------------------------------------------------------------------

def has_goldbach_unpartitioned_6k(M: int) -> int | None:
    """Unpartitioned 6k +- 1 witness search returning smallest prime p <= M with 2M - p prime."""
    if M < 3:
        return None
    if is_prime(M):
        return M
    if is_prime(2 * M - 3):
        return 3
    d = 5
    while d <= M:
        if is_prime(d) and is_prime(2 * M - d):
            return d
        if d + 2 <= M and is_prime(d + 2) and is_prime(2 * M - (d + 2)):
            return d + 2
        d += 6
    return None


def build_mod210_lane_tables() -> Tuple[Dict[int, List[int]], Dict[int, List[int]]]:
    """For each residue e210 = (2*M) % 210, list admissible residues r in [0, 210) with gcd(r,210)==1 & gcd(2M-r,210)==1."""
    units210 = [r for r in range(210) if math.gcd(r, 210) == 1]
    tables: Dict[int, List[int]] = {}
    tables_ge11: Dict[int, List[int]] = {}
    for e210 in range(0, 210, 2):
        lanes = [r for r in units210 if math.gcd((e210 - r) % 210, 210) == 1]
        tables[e210] = lanes
        tables_ge11[e210] = [r for r in lanes if r >= 11]
    return tables, tables_ge11


def has_goldbach_mod210_filtered(
    M: int,
    mod210_lanes: Dict[int, List[int]],
    mod210_lanes_ge11: Dict[int, List[int]],
) -> int | None:
    """Mod-210 lane-filtered fast witness search using the same exact is_prime primitive."""
    if M < 3:
        return None
    is_p = is_prime
    if is_p(M):
        return M
    two_M = 2 * M
    if is_p(two_M - 3):
        return 3
    if M >= 5 and is_p(two_M - 5):
        return 5
    if M >= 7 and is_p(two_M - 7):
        return 7
    e210 = two_M % 210
    for d in mod210_lanes_ge11[e210]:
        if d > M:
            return None
        if is_p(d) and is_p(two_M - d):
            return d
    lanes = mod210_lanes[e210]
    base = 210
    while base <= M:
        for r in lanes:
            d = base + r
            if d > M:
                return None
            if is_p(d) and is_p(two_M - d):
                return d
        base += 210
    return None


def verify_group2_goldbach_coverage_and_benchmark() -> dict:
    checks = 0
    mod210_lanes, mod210_lanes_ge11 = build_mod210_lane_tables()

    # Check Step164 admissible210 lane bounds: 15 <= |adm| <= 48, and 30 <= |adm| when 3 | 2M
    min_lanes = min(len(v) for v in mod210_lanes.values())
    max_lanes = max(len(v) for v in mod210_lanes.values())
    assert min_lanes == 15 and max_lanes == 48
    for e210, lanes in mod210_lanes.items():
        if e210 % 3 == 0:
            assert len(lanes) >= 30
        checks += 1

    # Warmup & verify all M in [3, 30030]
    witnesses_unpart = []
    witnesses_mod210 = []
    for M in range(3, 30031):
        p1 = has_goldbach_unpartitioned_6k(M)
        p2 = has_goldbach_mod210_filtered(M, mod210_lanes, mod210_lanes_ge11)
        assert p1 is not None and p2 is not None
        assert is_prime(p1) and is_prime(2 * M - p1)
        assert is_prime(p2) and is_prime(2 * M - p2)
        witnesses_unpart.append(p1)
        witnesses_mod210.append(p2)
        checks += 2
    assert len(witnesses_unpart) == 30028 and len(witnesses_mod210) == 30028

    # Clean timing benchmark (3 passes summed to eliminate cold-start jitter)
    t0_ns = time.perf_counter_ns()
    for _ in range(3):
        for M in range(3, 30031):
            has_goldbach_unpartitioned_6k(M)
    t1_ns = time.perf_counter_ns()
    unpart_ns = t1_ns - t0_ns

    t2_ns = time.perf_counter_ns()
    for _ in range(3):
        for M in range(3, 30031):
            has_goldbach_mod210_filtered(M, mod210_lanes, mod210_lanes_ge11)
    t3_ns = time.perf_counter_ns()
    mod210_ns = t3_ns - t2_ns

    # Also verify extension past 30030: M in [30031, 60060] via Mod-210 filter
    ext_count = 0
    for M in range(30031, 60061):
        p = has_goldbach_mod210_filtered(M, mod210_lanes, mod210_lanes_ge11)
        assert p is not None and is_prime(p) and is_prime(2 * M - p)
        ext_count += 1
        checks += 1
    assert ext_count == 30030

    # #111 M = 30026 regression check (2*30026 = 60052 = 29759 + 30293)
    assert is_prime(29759) and is_prime(30293) and 29759 + 30293 == 2 * 30026
    for q in range(30026, 30031):
        assert not (is_prime(q) and is_prime(2 * 30026 - q))
        checks += 1

    # Pure-integer/Fraction speedup calculation
    assert mod210_ns > 0 and unpart_ns > mod210_ns
    speedup_frac = Fraction(unpart_ns, mod210_ns)
    # Exact 4-decimal integer scaled string without float->int cast
    speedup_scaled = (unpart_ns * 10000) // mod210_ns
    speedup_str = f"{speedup_scaled // 10000}.{speedup_scaled % 10000:04d}"
    checks += 2

    return {
        "ok": True,
        "checks": checks,
        "prefix_range": [3, 30030],
        "verified_count": len(witnesses_mod210),
        "expected_count": 30028,
        "extended_range": [30031, 60060],
        "extended_verified_count": ext_count,
        "mod210_lane_bounds": [min_lanes, max_lanes],
        "unpartitioned_ns": unpart_ns,
        "mod210_filtered_ns": mod210_ns,
        "speedup_factor_exact": f"{speedup_frac.numerator}/{speedup_frac.denominator}",
        "speedup_factor_dec": speedup_str,
        "speedup_gt_one": speedup_frac > 1,
        "m30026_regression_ok": True,
    }


# ---------------------------------------------------------------------------
# Group 3: #125 Korial Corridor Positivity & wOrthZ == wOrth
# ---------------------------------------------------------------------------

def w_orth(q: int, r: int, r0: int) -> int:
    """Exact Lean wOrth q r r0 with Nat.mod semantics."""
    return (q - 1) if nat_mod(r, q) == nat_mod(r0, q) else -1


def w_orth_z(q: int, n: int) -> int:
    """Exact Lean wOrthZ q n = if q | n then q - 1 else -1 (0 | n iff n == 0)."""
    dvd = (n == 0) if q == 0 else (n % q == 0)
    return (q - 1) if dvd else -1


def korial(a: int, L: int) -> int:
    prod = 1
    for j in range(L):
        prod *= a + j
    return prod


def korial_twin_center(W: int) -> int:
    return (W - 1) * W * (W + 1)


def parseval_e2_q(R_set: Sequence[int], Q_set: Sequence[int]) -> Fraction:
    total = Fraction(0, 1)
    card_r = len(R_set)
    for q in Q_set:
        hits = sum(1 for n in R_set if n % q == 0)
        diff = Fraction(hits, 1) - Fraction(card_r, q)
        total += diff * diff
    return total


def verify_group3_korial_and_worthz() -> dict:
    checks = 0
    # 1. Exact equality wOrthZ(q, n) == wOrth(q, n, 0) across q in [0, 50], n in [0, 200]
    for q in range(0, 51):
        for n in range(0, 201):
            wz = w_orth_z(q, n)
            wo = w_orth(q, n, 0)
            assert wz == wo
            if q >= 1 and n % q == 0:
                assert wz == q - 1
            checks += 1

    # 2. Zero-mean over complete period and uncaptured AC frames
    for q in range(1, 51):
        assert sum(w_orth_z(q, r) for r in range(q)) == 0
        checks += 1
        for R_val in (1, 7, 11, 30, 210):
            if math.gcd(q, R_val) == 1:
                for u in (0, 1, 5, 19):
                    assert sum(w_orth_z(q, k * R_val + u) for k in range(q)) == 0
                    checks += 1

    # 3. DC-lock on captured Korial frames
    for p in (2, 3, 5, 7, 11, 13):
        R_val = 210 * 11 * 13
        for k in range(5):
            for u in range(0, 25):
                assert w_orth_z(p, k * R_val + u) == w_orth_z(p, u)
                assert w_orth_z(p, (k + 1) * R_val + u) - w_orth_z(p, k * R_val + u) == 0
                checks += 2

    # 4. Parseval E_2(R, Q) non-negativity, expansion, and filter-bank additivity
    R_slices = [
        list(range(100, 145)),
        list(range(500, 563)),
        list(range(1000, 1210)),
    ]
    band_low = [2, 3, 5]
    band_mid = [7, 11, 13]
    band_hi = [17, 19, 23]
    Q_union = band_low + band_mid + band_hi
    for R_set in R_slices:
        e_total = parseval_e2_q(R_set, Q_union)
        e_bands = (
            parseval_e2_q(R_set, band_low)
            + parseval_e2_q(R_set, band_mid)
            + parseval_e2_q(R_set, band_hi)
        )
        assert e_total >= 0
        assert e_total == e_bands
        # Verify exact algebraic expansion (#125.9b)
        card_r = len(R_set)
        sum_h2 = sum(Fraction(sum(1 for n in R_set if n % q == 0) ** 2, 1) for q in Q_union)
        sum_hq = sum(Fraction(sum(1 for n in R_set if n % q == 0), q) for q in Q_union)
        sum_q2 = sum(Fraction(1, q * q) for q in Q_union)
        assert e_total == sum_h2 - 2 * card_r * sum_hq + (card_r ** 2) * sum_q2
        checks += 3

    # 5. korial_twin_corridor_composite non-vacuous positivity
    corridor_cases = 0
    for W in (6, 10, 12, 14, 18, 20, 30):
        ktc = korial_twin_center(W)
        # Choose R as squarefree radical of ktc (or 2 * ktc) so every prime p | ktc divides R
        R_rad = 1
        for p in factorize(ktc):
            R_rad *= p
        for R_val in (R_rad, 2 * R_rad):
            for k in (1, 2, 3):
                # Test u covering |u| <= 1 and gcd(|u|, W) > 1 up to |u| <= R_val
                test_us = [-1, 0, 1] + [
                    u for u in range(-R_val, R_val + 1)
                    if abs(u) > 1 and math.gcd(abs(u), W) > 1
                ]
                for u in test_us:
                    val = k * R_val + W + u
                    assert val > 0
                    assert math.gcd(val, R_val) > 1
                    corridor_cases += 1
                    checks += 2

    return {
        "ok": True,
        "checks": checks,
        "wOrth_grid_verified": "q in [0,50], n in [0,200]",
        "corridor_cases_verified": corridor_cases,
    }


# ---------------------------------------------------------------------------
# Group 4: Stage H3 MURHPC Clean-Room Checks (FiberSpace Patterns)
# ---------------------------------------------------------------------------

def lower_ray(M: int, p: int) -> int:
    first_off = (M + 1) % 2
    inv2 = (p + 1) // 2
    return ((M - first_off) * inv2) % p


def upper_ray(M: int, p: int) -> int:
    first_off = (M + 1) % 2
    inv2 = (p + 1) // 2
    return ((p - (M + first_off) % p) * inv2) % p


def offset_at(M: int, j: int) -> int:
    return ((M + 1) % 2) + 2 * j


def raw_hit(M: int, p: int, j: int) -> bool:
    return (j % p == lower_ray(M, p)) or (j % p == upper_ray(M, p))


def proper_hit(M: int, p: int, j: int) -> bool:
    r = offset_at(M, j)
    return (j % p == lower_ray(M, p) and (M - r) != p) or (
        j % p == upper_ray(M, p) and (M + r) != p
    )


def owner_code_merge(a: int, b: int) -> int:
    if a == 0:
        return b
    if b == 0:
        return a
    return min(a, b)


def sparse_stage(p: int, indices: Sequence[int], arr: List[int]) -> List[int]:
    out = list(arr)
    for j in indices:
        if 0 <= j < len(out):
            out[j] = owner_code_merge(out[j], p)
    return out


def window_sum_periodic(f: Callable[[int], int], s: int, n: int) -> int:
    return sum(f(s + i) for i in range(n))


def verify_group4_murhpc_cleanroom() -> dict:
    checks = 0
    targets_M = [25, 42, 77, 105, 180, 231, 315, 500]
    odd_primes_small = [3, 5, 7, 11, 13, 17, 19, 23]

    for M in targets_M:
        row_count = (M - 1) // 2
        ps = [p for p in odd_primes_small if p * p <= 2 * M]
        if not ps:
            ps = [3, 5]
        # 1. Paired-ray mask periodicity & 2-to-1 collapse iff p | 2M
        for p in ps:
            lr = lower_ray(M, p)
            ur = upper_ray(M, p)
            assert (lr == ur) == ((2 * M) % p == 0)
            w_mult = 3 * p
            for j in range(row_count):
                r = offset_at(M, j)
                assert raw_hit(M, p, j) == (((M - r) % p == 0) or ((M + r) % p == 0))
                assert raw_hit(M, p, j + w_mult) == raw_hit(M, p, j)
                checks += 2
            checks += 1

        # 2. Sparse rescue bound: rescueRows <= 2 * len(ps)
        rescue_rows = set()
        for j in range(row_count):
            raw_ok = all(not raw_hit(M, p, j) for p in ps)
            prop_ok = all(not proper_hit(M, p, j) for p in ps)
            assert (not raw_ok) or prop_ok
            if prop_ok and not raw_ok:
                rescue_rows.add(j)
            checks += 1
        assert len(rescue_rows) <= 2 * len(ps)
        checks += 1

        # 3. window_div_mod O(1) periodic rank formula across (M, ps, s, n)
        sub_ps = ps[:3]
        w_per = 1
        for p in sub_ps:
            w_per *= p
        f_raw = lambda j, _M=M, _ps=sub_ps: 1 if all(not raw_hit(_M, p, j) for p in _ps) else 0
        full_period_mass = window_sum_periodic(f_raw, 0, w_per)
        for s in (0, 1, 7, 19, w_per + 3):
            for n in (0, 5, w_per - 1, w_per, w_per + 17, 2 * w_per + 11):
                lhs = window_sum_periodic(f_raw, s, n)
                rhs = (n // w_per) * full_period_mass + window_sum_periodic(f_raw, s, n % w_per)
                assert lhs == rhs
                checks += 1

        # 4. Idempotent zero-coded ownerCodeMerge + stage_duplicate + exact match to dense scan
        dense = [0] * row_count
        for p in ps:
            for j in range(row_count):
                if proper_hit(M, p, j):
                    dense[j] = owner_code_merge(dense[j], p)
        sparse = [0] * row_count
        for p in ps:
            idx_list = [j for j in range(row_count) if proper_hit(M, p, j)]
            s1 = sparse_stage(p, idx_list, sparse)
            s2 = sparse_stage(p, idx_list + idx_list, sparse)
            assert s1 == s2
            sparse = s1
            checks += 1
        assert sparse == dense
        # Verify algebraic merge properties on domain values
        for a in (0, 3, 5, 11):
            for b in (0, 3, 7, 11):
                assert owner_code_merge(a, b) == owner_code_merge(b, a)
                assert owner_code_merge(a, a) == a
                for c in (0, 5, 13):
                    assert owner_code_merge(owner_code_merge(a, b), c) == owner_code_merge(
                        a, owner_code_merge(b, c)
                    )
                checks += 1

        # 5. Disjoint partition SegmentSummary fold invariance (segmented == whole under permutations & variable chunkings)
        row_depths = [sum(1 for p in ps if proper_hit(M, p, j)) for j in range(row_count)]
        row_owners = [dense[j] for j in range(row_count)]

        def summarize_segment(lo: int, hi: int) -> Tuple[int, int, Dict[int, int], Dict[int, int]]:
            owners: Dict[int, int] = defaultdict(int)
            depths: Dict[int, int] = defaultdict(int)
            unhit = 0
            for j in range(lo, hi):
                d = row_depths[j]
                depths[d] += 1
                if d == 0:
                    unhit += 1
                if row_owners[j] != 0:
                    owners[row_owners[j]] += 1
            return (hi - lo, unhit, dict(owners), dict(depths))

        def merge_summary(s1, s2):
            own = defaultdict(int, s1[2])
            for k_o, v_o in s2[2].items():
                own[k_o] += v_o
            dep = defaultdict(int, s1[3])
            for k_d, v_d in s2[3].items():
                dep[k_d] += v_d
            return (s1[0] + s2[0], s1[1] + s2[1], dict(own), dict(dep))

        whole_summary = summarize_segment(0, row_count)
        # Variable chunkings
        for num_chunks in (1, 2, 3, 5):
            step = max(1, row_count // num_chunks)
            bounds = []
            cur = 0
            while cur < row_count:
                nxt = min(row_count, cur + step)
                bounds.append((cur, nxt))
                cur = nxt
            if len(bounds) == 0:
                bounds = [(0, 0)]
            seg_summaries = [summarize_segment(a, b) for a, b in bounds]
            folded = (0, 0, {}, {})
            for seg in seg_summaries:
                folded = merge_summary(folded, seg)
            assert folded == whole_summary
            # Reversed / rotated permutation invariance
            folded_rev = (0, 0, {}, {})
            for seg in reversed(seg_summaries):
                folded_rev = merge_summary(folded_rev, seg)
            assert folded_rev == whole_summary
            checks += 2

    return {
        "ok": True,
        "checks": checks,
        "targets_tested": targets_M,
    }


# ---------------------------------------------------------------------------
# Group 5: Stage H3 ES_Zeros Compute Clean-Room Checks (Step160/164/165)
# ---------------------------------------------------------------------------

def proper_strike(d: int, N: int) -> bool:
    return (N % d == 0) and (d < N)


def is_physical_obstructed(E: int, q: int, x: int) -> bool:
    return (q < x and x % q == 0) or (q < E - x and (E - x) % q == 0)


def local_shift_witness(E: int, q: int) -> int:
    return 2 if E % q == 1 else 1


def verify_group5_es_zeros_compute() -> dict:
    checks = 0

    # 1. sqrt(N) reciprocal cut-line quadratic delta^2 + (s + eps)*delta - (d0*s - r0) == 0 & multi-ray k = a*b
    semiprime_cases = [
        (11, 13, 1, 1),
        (101, 103, 1, 1),
        (1009, 1013, 1, 1),
        (10007, 10009, 1, 1),
        (101, 211, 2, 1),      # multi-ray k = 2 * 1 (2*101=202 <= sqrt(2*21311)=206 <= 211)
        (103, 313, 3, 1),      # multi-ray k = 3 * 1 (3*103=309 <= sqrt(3*32239)=311 <= 313)
        (107, 541, 5, 1),      # multi-ray k = 5 * 1 (5*107=535 <= sqrt(5*57887)=538 <= 541)
        (337, 509, 3, 2),      # multi-ray k = 3 * 2 (3*337=1011 <= sqrt(6*171533)=1014 <= 2*509=1018)
    ]
    for p, q, a, b in semiprime_cases:
        N = p * q
        k = a * b
        kN = k * N
        x = a * p
        y = b * q
        if x > y:
            x, y = y, x
        assert x * y == kN
        d0 = math.isqrt(kN)
        Q0, r0 = divmod(kN, d0)
        eps = Q0 - d0
        delta = d0 - x
        s = (x + y) - (d0 + Q0)
        assert delta >= 0
        # Exact cut-line quadratic identity: delta^2 + (s + eps)*delta - (d0*s - r0) == 0
        quad_val = delta * delta + (s + eps) * delta - (d0 * s - r0)
        assert quad_val == 0
        # Discriminant (s + eps)^2 + 4*(d0*s - r0) == (y - x)^2
        disc = (s + eps) ** 2 + 4 * (d0 * s - r0)
        assert disc == (y - x) ** 2
        # Division-free crystal recovery
        A_sum = (d0 << 1) + eps + s
        R_diff = y - x
        assert A_sum * A_sum - ((kN) << 2) == R_diff * R_diff
        assert ((A_sum - R_diff) >> 1) * ((A_sum + R_diff) >> 1) == kN
        checks += 4

    # 2. Zero-branch ProperStrike(d, N) <-> q >= 2 /\ r = 0 & sqrt_quotient_reciprocity
    for N in range(2, 301):
        root_N = math.isqrt(N)
        for d in range(2, N + 1):
            q, r = divmod(N, d)
            assert proper_strike(d, N) == (q >= 2 and r == 0)
            if d <= root_N:
                assert d * d <= N
                assert d <= q
                assert N // q == d
                assert N % q == r
            checks += 1

    # 3. Mode 03 Ramanujan zero-sum folding (W_6, W_420 15-mul Kronecker fold, arbitrary q),
    #    exact equality to wOrth comb projection, DC-bias invariance, Parseval conservation,
    #    and single-carry homomorphic dot equivariance
    X_vec = [(i * 17 - 31) % 53 - 26 for i in range(256)]
    X_vec_420 = [(i * 17 - 31) % 53 - 26 for i in range(420)]
    # Arbitrary q comb projection equality + DC-bias + Parseval conservation q^2 sum f^2 - q M^2
    for q in (3, 4, 5, 6, 7, 11, 13):
        L_aligned = (256 // q) * q
        for r0 in range(q):
            a_comb = [w_orth(q, c, r0) for c in range(q)]
            assert sum(a_comb) == 0
            # Fold X_vec (length 256) mod q
            X_lanes = [sum(X_vec[i] for i in range(256) if i % q == c) for c in range(q)]
            direct_dot = sum(X_vec[i] * w_orth(q, i, r0) for i in range(256))
            folded_dot = sum((X_lanes[c] - X_lanes[q - 1]) * a_comb[c] for c in range(q - 1))
            assert direct_dot == folded_dot
            # Lane-uniform DC-bias invariance on folded lanes (any block length)
            x_bias = 137
            assert sum((X_lanes[c] + x_bias) * a_comb[c] for c in range(q)) == direct_dot
            # Element-wise DC-bias invariance on q-aligned block length L_aligned
            aligned_dot = sum(X_vec[i] * w_orth(q, i, r0) for i in range(L_aligned))
            aligned_biased = sum((X_vec[i] + x_bias) * w_orth(q, i, r0) for i in range(L_aligned))
            assert aligned_biased == aligned_dot
            checks += 4

        # Parseval conservation: sum_{r < q} (q * f_r - M)^2 == q^2 * sum(f_r^2) - q * M^2 where M = sum(f_r)
        f_vals = [((r * 7 + 3) % 19) for r in range(q)]
        M_sum = sum(f_vals)
        lhs_parseval = sum((q * f_r - M_sum) ** 2 for f_r in f_vals)
        rhs_parseval = (q * q) * sum(f_r * f_r for f_r in f_vals) - q * (M_sum * M_sum)
        assert lhs_parseval == rhs_parseval
        checks += 1

    # W_6 (5-mul) and W_420 = 4*3*5*7 (15-mul Kronecker fold)
    assert 4 * 3 * 5 * 7 == 420
    assert (4 - 1) + (3 - 1) + (5 - 1) + (7 - 1) == 15
    assert 6 - 1 == 5
    a4 = [w_orth(4, c, 1) for c in range(4)]
    a3 = [w_orth(3, c, 0) for c in range(3)]
    a5 = [w_orth(5, c, 2) for c in range(5)]
    a7 = [w_orth(7, c, 4) for c in range(7)]
    anchor_420 = [a4[i % 4] + a3[i % 3] + a5[i % 5] + a7[i % 7] for i in range(420)]
    direct_420_256 = sum(X_vec[i] * anchor_420[i] for i in range(256))
    X4 = [sum(X_vec[i] for i in range(256) if i % 4 == c) for c in range(4)]
    X3 = [sum(X_vec[i] for i in range(256) if i % 3 == c) for c in range(3)]
    X5 = [sum(X_vec[i] for i in range(256) if i % 5 == c) for c in range(5)]
    X7 = [sum(X_vec[i] for i in range(256) if i % 7 == c) for c in range(7)]
    fold_420_256 = (
        sum((X4[c] - X4[3]) * a4[c] for c in range(3))
        + sum((X3[c] - X3[2]) * a3[c] for c in range(2))
        + sum((X5[c] - X5[4]) * a5[c] for c in range(4))
        + sum((X7[c] - X7[6]) * a7[c] for c in range(6))
    )
    assert direct_420_256 == fold_420_256
    # Lane-uniform DC-bias invariance on 256-superblock & element-wise DC-bias invariance on full 420-period
    assert (
        sum((X4[c] + 999) * a4[c] for c in range(4))
        + sum((X3[c] + 999) * a3[c] for c in range(3))
        + sum((X5[c] + 999) * a5[c] for c in range(5))
        + sum((X7[c] + 999) * a7[c] for c in range(7))
    ) == direct_420_256
    direct_420_full = sum(X_vec_420[i] * anchor_420[i] for i in range(420))
    assert sum((X_vec_420[i] + 999) * anchor_420[i] for i in range(420)) == direct_420_full
    checks += 4

    # Single-carry homomorphic dot equivariance (Step159 / Step164 Mode 03)
    for d_mod in (16, 64, 17):
        w_vec = [((i * 29 + 5) % 97) for i in range(256)]
        # Split w_i = anchor_i + d_mod * w_quot_i + w_rem_i using Python floor divmod
        w_anchor = [a4[i % 4] + a3[i % 3] + a5[i % 5] + a7[i % 7] for i in range(256)]
        w_quot = [(w_vec[i] - w_anchor[i]) // d_mod for i in range(256)]
        w_rem = [(w_vec[i] - w_anchor[i]) % d_mod for i in range(256)]
        dot_direct = sum(X_vec[i] * w_vec[i] for i in range(256))
        sum_quot = sum(X_vec[i] * w_quot[i] for i in range(256))
        sum_rem = sum(X_vec[i] * w_rem[i] for i in range(256))
        dot_hom = fold_420_256 + d_mod * (sum_quot + (sum_rem // d_mod)) + (sum_rem % d_mod)
        assert dot_direct == dot_hom
        # And modulo/quotient carry equivariance:
        assert (dot_direct - fold_420_256) // d_mod == sum_quot + (sum_rem // d_mod)
        assert (dot_direct - fold_420_256) % d_mod == sum_rem % d_mod
        checks += 3

    # 4. O(1) localShiftWitness(E, q), shared-core generator resurrection, Q=1 dead-zone, G4 reciprocal carry mirror
    for q in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        for E in range(2, 501, 2):
            w_sh = local_shift_witness(E, q)
            assert 1 <= w_sh < q
            assert w_sh % q != 0 and w_sh % q != E % q
            if 2 * q < E:
                assert (not is_physical_obstructed(E, q, q)) == ((E - q) % q != 0)
            checks += 2

        # Q = 1 dead-zone: q < x < 2q
        for x in range(q + 1, 2 * q):
            assert x // q == 1
            assert x - q > 0 and x - q < q
            assert x % q == x - q and x % q != 0
            checks += 1

    # G4 reciprocal carry mirror law across (E, d, x) with E = d*K (Step165) and general E (Step37)
    for d in (3, 5, 7, 11, 13):
        for K in range(5, 20):
            E_mult = d * K
            for x in range(1, E_mult):
                Qx, rx = divmod(x, d)
                if 0 < rx < d:
                    assert E_mult - x == d * (K - Qx - 1) + (d - rx)
                    assert 0 < d - rx < d
                    assert Qx + (K - Qx - 1) + 1 == K
                    checks += 1
        # General Step37 G4.1 reciprocal carry classification
        for N_val in range(10, 120):
            for d_sub in range(1, N_val + 1):
                q_sub, r_sub = divmod(N_val, d_sub)
                carry = (N_val // q_sub) - d_sub
                assert N_val // q_sub == d_sub + r_sub // q_sub
                assert N_val % q_sub == r_sub % q_sub
                assert carry == r_sub // q_sub
                assert (carry == 0) == (r_sub < q_sub)
                assert (carry > 0) == (q_sub <= r_sub)
                checks += 1

    return {
        "ok": True,
        "checks": checks,
        "semiprime_cutline_cases": len(semiprime_cases),
        "w420_fold_multiplies": 15,
    }


# ---------------------------------------------------------------------------
# Group 6: G2.64-G2.66 & R23/R24 Wave-Grid Checks
# ---------------------------------------------------------------------------

def cayley_cone(p: int, q: int) -> Tuple[int, int, int]:
    return (q * q - p * p, 2 * q * p, q * q + p * p)


def mobius_act(mat: Tuple[int, int, int, int], u: Tuple[int, int]) -> Tuple[int, int]:
    a, b, c, d = mat
    return (a * u[0] + b * u[1], c * u[0] + d * u[1])


def wheel_proj_z(f: Callable[[int], int], W: int, T: int, n: int) -> int:
    a = n % W
    return sum(f(k * W + a) for k in range(T))


def wheel_resid_z(f: Callable[[int], int], W: int, T: int, n: int) -> int:
    return T * f(n) - wheel_proj_z(f, W, T, n)


def finite_conv_z(g: Callable[[int], int], h: Callable[[int], int], E: int) -> int:
    return sum(g(n) * h(E - n) for n in range(E + 1))


def nu_adm_wheel(W: int, E: int) -> int:
    return sum(
        1
        for a in range(W)
        if math.gcd(a, W) == 1 and math.gcd((E + W - a) % W, W) == 1
    )


def primorial_up_to(m: int) -> int:
    res = 1
    for p in range(2, m + 1):
        if is_prime(p):
            res *= p
    return res


def lcm_anchor_up_to(m: int) -> int:
    res = 1
    for n in range(1, m + 1):
        res = math.lcm(res, n)
    return res


def mult_von_mangoldt_step(n: int) -> int:
    return min_fac(n) if is_prime_pow(n) else 1


def euler_pincer_num(d: int) -> int:
    fd = math.factorial(d)
    return sum(fd // math.factorial(j) for j in range(d + 1))


def verify_group6_g264_to_g266_and_r23_r24() -> dict:
    checks = 0

    # --- G2.64: ProjRat Cayley Cone + Z-Mobius J-ESC ---
    for p, q in ((1, 2), (3, 5), (-7, 10), (11, 30), (-13, 60)):
        x_num, y_num, norm = cayley_cone(p, q)
        assert x_num * x_num + y_num * y_num == norm * norm
        # GaussInt squaring (q + i*p)^2
        z_sq = gauss_mul((q, p), (q, p))
        assert z_sq[0] == x_num and z_sq[1] == y_num
        assert q * q + p * p == norm
        checks += 2

    # Frame insertion-drop & secant parabola + J-ESC semicircle trichotomy + Mod-30 8/8 immunity
    M_f = 30
    for x, y, z in ((1, 7, 11), (-5, 3, 19)):
        u, v, w_pr = (x, M_f), (y, M_f), (z, M_f)
        pl_uw = u[0] * w_pr[1] - w_pr[0] * u[1]
        pl_uv = u[0] * v[1] - v[0] * u[1]
        pl_vw = v[0] * w_pr[1] - w_pr[0] * v[1]
        norm_u = u[1] ** 2 + u[0] ** 2
        norm_v = v[1] ** 2 + v[0] ** 2
        norm_w = w_pr[1] ** 2 + w_pr[0] ** 2
        lhs = 4 * pl_uw ** 2 * norm_v - 4 * pl_uv ** 2 * norm_w - 4 * pl_vw ** 2 * norm_u
        rhs = 8 * (M_f ** 2) * (y - x) * (z - y) * (M_f ** 2 + x * z)
        assert lhs == rhs
        checks += 1

    # reflM(E) involution & J-ESC trichotomy across E = 14 (E % 6 == 2)
    mod30_lanes = {1, 7, 11, 13, 17, 19, 23, 29}
    for E_val in (14, 20, 26, 32):
        refl_E = (-1, E_val, 0, 1)
        assert mobius_act(refl_E, mobius_act(refl_E, (7, 1))) == (7, 1)
        for p1 in (3, 11, E_val, 37, 43):
            vp, vq = mobius_act(refl_E, (p1, 1))
            _, y_c, _ = cayley_cone(vp, vq)
            assert vp == E_val - p1 and y_c == 2 * (E_val - p1)
            assert (y_c > 0) == (p1 < E_val)
            assert (y_c == 0) == (p1 == E_val)
            assert (y_c < 0) == (E_val < p1)
            checks += 1
        # Mod-30 8/8 wheel SQ-A immunity for E % 6 == 2
        if E_val % 6 == 2:
            struck = {(E_val + 1) % 30, (E_val + 19) % 30}
            assert len(mod30_lanes - struck) == 8
            checks += 1

    # --- G2.65: wheelProjZ _|_ wheelResidZ & nuAdmWheel multiplicativity ---
    W, T = 30, 4
    f_rough = lambda n: 1 if (is_prime(n) and math.gcd(n, W) == 1) else 0
    orth_sum = sum(
        wheel_proj_z(f_rough, W, T, n) * wheel_resid_z(f_rough, W, T, n)
        for n in range(T * W)
    )
    assert orth_sum == 0
    for a in range(W):
        assert sum(wheel_resid_z(f_rough, W, T, k * W + a) for k in range(T)) == 0
        checks += 1
    for E_test in (60, 90, 92, 110):
        lhs_split = (T ** 2) * finite_conv_z(f_rough, f_rough, E_test)
        U_fn = lambda n: wheel_proj_z(f_rough, W, T, n)
        R_fn = lambda n: wheel_resid_z(f_rough, W, T, n)
        rhs_split = (
            finite_conv_z(U_fn, U_fn, E_test)
            + 2 * finite_conv_z(U_fn, R_fn, E_test)
            + finite_conv_z(R_fn, R_fn, E_test)
        )
        assert lhs_split == rhs_split
        checks += 1
    # nuAdmWheel prime-power & CRT multiplicativity
    for W1, W2 in ((4, 9), (8, 15), (6, 35), (10, 21)):
        assert math.gcd(W1, W2) == 1
        for E_nu in (12, 20, 30, 42, 70):
            assert nu_adm_wheel(W1 * W2, E_nu) == nu_adm_wheel(W1, E_nu) * nu_adm_wheel(W2, E_nu)
            checks += 1
    for p, e in ((2, 3), (3, 2), (5, 2), (7, 1)):
        pe = p ** e
        for E_nu in (10, 14, 15, 21, 30):
            expected_nu = (p ** (e - 1)) * ((p - 1) if E_nu % p == 0 else (p - 2))
            assert nu_adm_wheel(pe, E_nu) == expected_nu
            checks += 1

    # --- G2.66: Q_m = L_m / P_m# 5-species product & Euler pincers ---
    for m in range(2, 45):
        L_m = lcm_anchor_up_to(m)
        P_m = primorial_up_to(m)
        assert L_m % P_m == 0
        Q_m = L_m // P_m
        assert lcm_anchor_up_to(m + 1) == L_m * mult_von_mangoldt_step(m + 1)
        primes_m = [p for p in range(2, m + 1) if is_prime(p)]
        prod_sqa = math.prod(p for p in primes_m if p ** 2 <= m)
        prod_ca = math.prod(p for p in primes_m if p ** 3 <= m)
        prod_sqaca = math.prod(p for p in primes_m if p ** 5 <= m)
        # Pure integer log_p(m)
        def int_log(p_base: int, val: int) -> int:
            k_log = 0
            cur = p_base
            while cur <= val:
                k_log += 1
                cur *= p_base
            return k_log

        prod_sqb = 1
        prod_sqbca = 1
        for p in primes_m:
            lp = int_log(p, m)
            b_exp = max(0, (lp // 2) - 1)
            bca_exp = max(0, ((lp - 1) // 2) - 2)
            prod_sqb *= p ** b_exp
            prod_sqbca *= p ** bca_exp
        assert Q_m == prod_sqa * prod_ca * prod_sqb * prod_sqaca * prod_sqbca
        assert L_m == P_m * Q_m
        # W-rough * W-smooth split at W = 30
        rough = 1
        for n in range(1, m + 1):
            if math.gcd(n, 30) == 1:
                rough = math.lcm(rough, n)
        smooth = 1
        for p in primes_m:
            if 30 % p == 0:
                smooth *= p ** int_log(p, m)
        assert math.gcd(rough, smooth) == 1
        assert L_m == rough * smooth
        checks += 5

    for d in range(1, 15):
        p_num = euler_pincer_num(d)
        lo_den = math.factorial(d)
        hi_num = d * p_num + 1
        hi_den = d * lo_den
        assert p_num * hi_den < hi_num * lo_den
        p_num_next = euler_pincer_num(d + 1)
        lo_den_next = math.factorial(d + 1)
        hi_num_next = (d + 1) * p_num_next + 1
        hi_den_next = (d + 1) * lo_den_next
        assert p_num * lo_den_next < p_num_next * lo_den
        assert hi_num_next * hi_den < hi_num * hi_den_next
        checks += 3

    # --- #013 + R23/R24: Twin Wave-Shear Transport & p=13 vs p=37 Dichotomy ---
    # 1. #013 (t_wave, r_slot, u_cof, rem) twin wave-shear transport
    for A in (30, 210):
        for d in (5, 7, 11, 13):
            for a in (11, 17, 29, 41, 71, 101, 197):
                for n in (a, a + 2):
                    t_wave, r_slot = divmod(n, A)
                    u_cof, rem = divmod(n, d)
                    assert A * t_wave + r_slot == d * u_cof + rem == n
                    assert (rem == 0) == (n % d == 0)
                    checks += 2

    # 2. R23 Sharp Cauchy-Schwarz phase floor + 3-stage partition + 2^60 mass bracket + W_b channels
    # Sharp integer CS phase floor & strict surplus <->
    for p_cs, x_vals in ((5, [4, 5, 6, 4, 5]), (7, [8, 9, 7, 8, 10, 9, 8])):
        s_val = sum(x_vals)
        V_val = p_cs * sum(xi * xi for xi in x_vals) - s_val * s_val
        floor_val = ceil_div_nat(s_val - math.isqrt((p_cs - 1) * V_val), p_cs)
        for xi in x_vals:
            assert floor_val <= xi
        for L_test in (0, 3, 5, 7):
            assert (L_test < floor_val) == (p_cs * L_test < s_val and (p_cs - 1) * V_val < (s_val - p_cs * L_test) ** 2)
        checks += 2

    # R23 3-stage partition [q1^2, h*q1^3) -> [q2^2, h*q2^3) & 2^60 reciprocal-square mass brackets
    q1, q2, h_cube = 7, 11, 2
    assert q2 <= 2 * q1 and q2 ** 2 <= h_cube * q1 ** 3
    bilat_min_lpf = lambda a: min(min_fac(a), min_fac(a + 2))
    C1 = [a for a in range(q1 ** 2, h_cube * q1 ** 3) if a % 2 == 1 and bilat_min_lpf(a) >= q1]
    C2 = [a for a in range(q2 ** 2, h_cube * q2 ** 3) if a % 2 == 1 and bilat_min_lpf(a) >= q2]
    C_left = [a for a in range(q1 ** 2, q2 ** 2) if a % 2 == 1 and bilat_min_lpf(a) >= q1]
    C_owner = [a for a in range(q2 ** 2, h_cube * q1 ** 3) if a % 2 == 1 and q1 <= bilat_min_lpf(a) < q2]
    C_mid = [a for a in range(q2 ** 2, h_cube * q1 ** 3) if a % 2 == 1 and bilat_min_lpf(a) >= q2]
    C_right = [a for a in range(h_cube * q1 ** 3, h_cube * q2 ** 3) if a % 2 == 1 and bilat_min_lpf(a) >= q2]
    assert set(C1) == set(C_left) | set(C_mid) | set(C_owner)
    assert set(C2) == set(C_mid) | set(C_right)
    scale60 = 1 << 60
    mass_floor = lambda S: sum(scale60 // (a * a) for a in S)
    mass_upper = lambda S: mass_floor(S) + len(S)
    assert mass_floor(C2) == mass_floor(C1) - mass_floor(C_left) - mass_floor(C_owner) + mass_floor(C_right)
    assert mass_upper(C2) == mass_upper(C1) - mass_upper(C_left) - mass_upper(C_owner) + mass_upper(C_right)
    exact_q_mass = sum(Fraction(scale60, a * a) for a in C2)
    assert Fraction(mass_floor(C2), 1) <= exact_q_mass < Fraction(mass_upper(C2), 1)
    checks += 5

    # R23 disjoint W_b channels & zero twin-prime mass on b < a
    S_odd = [a for a in range(15, 200, 2)]
    W_b = {b: [a for a in S_odd if bilat_min_lpf(a) == b] for b in (3, 5, 7, 11, 13)}
    W_t13 = [a for a in S_odd if bilat_min_lpf(a) > 13]
    assert sum(len(v) for v in W_b.values()) + len(W_t13) == len(S_odd)
    for b, ch in W_b.items():
        assert all(not (is_prime(a) and is_prime(a + 2)) for a in ch)
    checks += 2

    # 3. R24 Exact p-rough ramification profile, scaled variance (6p - 16), & p=13 vs p=37 dichotomy
    def ram_profile(p_val: int, t: int) -> int:
        rough = {a for a in range(p_val) if a % p_val != 0 and (a + 2) % p_val != 0}
        return sum(1 for a in rough if ((a + t) % p_val) in rough)

    def sigma_ram_sq_q(p_val: int) -> Fraction:
        return Fraction((p_val - 1) * (6 * p_val - 16), (p_val - 2) ** 4)

    for p_val in (5, 7, 11, 13, 17, 37):
        profs = [ram_profile(p_val, t) for t in range(p_val)]
        assert profs[0] == p_val - 2
        assert profs[2 % p_val] == p_val - 3
        assert profs[(p_val - 2) % p_val] == p_val - 3
        for t in range(p_val):
            if t not in (0, 2 % p_val, (p_val - 2) % p_val):
                assert profs[t] == p_val - 4
        s_prof = sum(profs)
        scaled_var = p_val * sum(v * v for v in profs) - s_prof * s_prof
        assert s_prof == (p_val - 2) ** 2
        assert scaled_var == 6 * p_val - 16
        assert Fraction((p_val - 1) * scaled_var, s_prof * s_prof) == sigma_ram_sq_q(p_val)
        checks += 4

    s13 = sigma_ram_sq_q(13)
    s37 = sigma_ram_sq_q(37)
    assert s13 == Fraction(744, 14641) and Fraction(225, 1000) ** 2 < s13
    assert s37 == Fraction(7416, 1500625) and s37 < Fraction(71, 1000) ** 2
    assert s37 < s13
    assert Fraction(323, 1000) < 1 - Fraction(11, 13) * (1 - Fraction(225, 1000))
    assert (1 - Fraction(13, 11) * (1 - Fraction(323, 1000))) ** 2 < s13
    assert 1 - Fraction(35, 37) * (1 - Fraction(71, 1000)) < Fraction(323, 1000)
    assert s37 < (1 - Fraction(37, 35) * (1 - Fraction(323, 1000))) ** 2
    checks += 7

    # R24 Bilinear rank-1 pooling vs anti-correlation sign-flip law
    p_bi = 13
    N_bi = [ram_profile(p_bi, t) for t in range(p_bi)]
    # Orthogonal perturbation eps (phaseVarBilinear(N_bi, eps) == 0)
    # Since N_bi is symmetric under t <-> -t, any antisymmetric eps has zero bilinear covariance with N_bi!
    eps_bi = [0 if t == 0 else (t if t <= p_bi // 2 else t - p_bi) for t in range(p_bi)]
    bilin_NE = p_bi * sum(N_bi[i] * eps_bi[i] for i in range(p_bi)) - sum(N_bi) * sum(eps_bi)
    var_N = p_bi * sum(v * v for v in N_bi) - sum(N_bi) ** 2
    var_E = p_bi * sum(v * v for v in eps_bi) - sum(eps_bi) ** 2
    assert bilin_NE == 0 and var_N == 6 * p_bi - 16 and var_E > 0
    alpha, rho = Fraction(1, 4), Fraction(1, 2)
    xQ = [alpha * N_bi[i] + eps_bi[i] for i in range(p_bi)]
    zQ = [rho * (1 - alpha) * N_bi[i] - rho * eps_bi[i] for i in range(p_bi)]
    B_Q = p_bi * sum(xQ[i] * zQ[i] for i in range(p_bi)) - sum(xQ) * sum(zQ)
    assert B_Q == alpha * rho * (1 - alpha) * var_N - rho * var_E
    assert B_Q < 0  # anti-correlation sign-flip since var_E > alpha*(1-alpha)*var_N
    # Zero-variance N_const test
    N_const = [10] * p_bi
    x_c = [2 * N_const[i] + eps_bi[i] for i in range(p_bi)]
    z_c = [3 * N_const[i] - 5 * eps_bi[i] for i in range(p_bi)]
    B_c = p_bi * sum(x_c[i] * z_c[i] for i in range(p_bi)) - sum(x_c) * sum(z_c)
    assert B_c == -5 * var_E < 0
    checks += 4

    return {
        "ok": True,
        "checks": checks,
        "sigmaRamSqQ_13": str(s13),
        "sigmaRamSqQ_37": str(s37),
        "r24_bilinear_sign_flip_B_Q": str(B_Q),
    }


def main() -> int:
    t_start = time.perf_counter_ns()
    g1 = verify_group1_species_and_lpf_fibers()
    g2 = verify_group2_goldbach_coverage_and_benchmark()
    g3 = verify_group3_korial_and_worthz()
    g4 = verify_group4_murhpc_cleanroom()
    g5 = verify_group5_es_zeros_compute()
    g6 = verify_group6_g264_to_g266_and_r23_r24()
    t_end = time.perf_counter_ns()

    groups = {
        "group1_species_lpf_native_omega_affine": g1,
        "group2_goldbach_mod210_coverage_benchmark": g2,
        "group3_korial_corridor_worthz_parseval": g3,
        "group4_murhpc_cleanroom": g4,
        "group5_es_zeros_compute_cleanroom": g5,
        "group6_g264_to_g266_and_r23_r24": g6,
    }

    total_checks = sum(g["checks"] for g in groups.values())
    all_ok = all(g["ok"] for g in groups.values())
    elapsed_ms_scaled = ((t_end - t_start) * 1000) // 1_000_000_000
    receipt = {
        "gate": "v1.15.3_hardening_gate_g0",
        "all_checks_ok": all_ok,
        "total_checks": total_checks,
        "total_elapsed_ms": (t_end - t_start) // 1_000_000,
        "groups": groups,
    }

    out_path = Path(__file__).with_name("v1_15_3_hardening_gate_g0.json")
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"Stage H3 Gate G0: all_checks_ok={all_ok}, total_checks={total_checks}, elapsed_ms={receipt['total_elapsed_ms']}")
    for name, g in groups.items():
        print(f"  - {name}: ok={g['ok']}, checks={g['checks']}")
    print(f"  - Goldbach [3, 30030]: {g2['verified_count']}/{g2['expected_count']}, "
          f"unpart_ns={g2['unpartitioned_ns']}, mod210_ns={g2['mod210_filtered_ns']}, "
          f"speedup={g2['speedup_factor_dec']}x")
    print(f"Receipt saved to: {out_path}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
