#!/usr/bin/env python3
"""
step166_division_free_witness_benchmark.py
Benchmarks Division-Free Verifiable Witnesses (.5upm Cut-Line Crystal Witnesses
and Bilateral G4 Non-Divisibility Certificates) on AMD FX-8350 (6 worker cores).
"""

import time
import math
import random
import multiprocessing as mp
from dataclasses import dataclass
from typing import List, Tuple

# ---------------------------------------------------------------------------
# Protocol I: .5upm Cut-Line & Multi-Ray Semiprime Witness (Step161 / Step163)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CrystalSemiprimeWitness:
    """
    Compact 20-bit .5upm Cut-Line Witness + pre-aligned difference R.
    Prover sends (eps, s, R, a, b) where a, b are coprime Fibonacci-ray scalars.
    """
    eps: int          # 2 bits: Q0 - d0 in {0, 1, 2}
    s: int            # 14 bits: shear offset (a*q + b*p) - (dk + Qk)
    R: int            # |a*q - b*p|
    a: int = 1        # Ray multiplier for q
    b: int = 1        # Ray multiplier for p
    triadic_rb: int = 2  # 4-bit species code (r_p, b_p, r_q, b_q)


def generate_close_semiprime_and_witness(bits: int = 2048, s_target: int = 4096) -> Tuple[int, int, CrystalSemiprimeWitness]:
    """Generates a balanced semiprime N = p * q and its 20-bit .5upm Cut-Line Witness."""
    half_bits = bits // 2
    base = (1 << (half_bits - 1)) | (random.getrandbits(half_bits - 2) << 1) | 1
    step = random.randint(1, max(2, int(math.isqrt(s_target * base)) // 2)) * 2
    p = base - step
    q = base + step
    N = p * q

    d0 = math.isqrt(N)
    Q0 = N // d0
    eps = Q0 - d0
    s = (p + q) - (d0 + Q0)
    R = q - p
    return N, d0, CrystalSemiprimeWitness(eps=eps, s=s, R=R, a=1, b=1)


def verify_crystal_witness_division_free(N: int, d0: int, w: CrystalSemiprimeWitness) -> Tuple[bool, int, int]:
    """
    Step161.fiveupm_crystal_witness_exact_recovery:
    Verifies p * q = N and recovers (p, q) using ONLY additions, subtractions,
    multiplications, and 1-bit shifts (>> 1). ZERO divisions or modulos.
    """
    A = (d0 << 1) + w.eps + w.s
    # Check 1: Polynomial discriminant identity A^2 - 4*a*b*N == R^2
    if A * A - ((w.a * w.b * N) << 2) != w.R * w.R:
        return False, 0, 0
    # Check 2: Parity alignment (A - R) must be even
    diff = A - w.R
    if (diff & 1) != 0:
        return False, 0, 0
    # Recover p and q via 1-bit right shift (no division)
    bp = diff >> 1
    aq = (A + w.R) >> 1
    # Check 3: Direct multiplicative conservation
    ok = (bp * aq == w.a * w.b * N) and (bp > 1) and (aq > 1)
    return ok, bp, aq


# ---------------------------------------------------------------------------
# Protocol II: Bilateral G4 Mirror Non-Divisibility Witness (Step165 & PEX2)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BilateralG4StageWitness:
    """
    Certifies d does not divide X = M - r and d does not divide Y = M + r
    using only multiplication and subtraction (zero DIV/MOD).
    """
    d: int
    K_2M: int     # Precomputed (2*M) // d
    R_2M: int     # Precomputed (2*M) % d
    Qx: int       # Prover witness: X // d
    rx: int       # Prover witness: X % d
    carry: int    # 0 if rx <= R_2M else 1


def build_bilateral_g4_witnesses(M: int, r: int, primes: List[int]) -> List[BilateralG4StageWitness]:
    X = M - r
    two_M = M << 1
    witnesses = []
    for d in primes:
        K_2M, R_2M = divmod(two_M, d)
        Qx, rx = divmod(X, d)
        carry = 0 if rx <= R_2M else 1
        witnesses.append(BilateralG4StageWitness(d=d, K_2M=K_2M, R_2M=R_2M, Qx=Qx, rx=rx, carry=carry))
    return witnesses


def verify_bilateral_g4_division_free(M: int, r: int, witnesses: List[BilateralG4StageWitness]) -> bool:
    """
    Step165.g4_exact_reciprocal_carry_mirror_law + TrackF.radiusResidualPhase_upper_from_lower:
    Verifies that every prime d in `witnesses` fails to divide both X = M - r and Y = M + r
    using ZERO division or modulo instructions.
    """
    X = M - r
    Y = M + r
    for w in witnesses:
        # 1. Lower endpoint QR reconstruction & strict non-zero remainder bound
        if w.rx <= 0 or w.rx >= w.d:
            return False
        if w.d * w.Qx + w.rx != X:
            return False
        # 2. Mirror upper endpoint reconstruction via branchless carry subtraction
        if w.carry == 0:
            ry = w.R_2M - w.rx
            Qy = w.K_2M - w.Qx
        else:
            ry = w.R_2M + w.d - w.rx
            Qy = w.K_2M - w.Qx - 1
        if ry <= 0 or ry >= w.d:
            return False
        if w.d * Qy + ry != Y:
            return False
    return True


def _worker_verify_batch(args) -> int:
    N, d0, w, iterations = args
    valid_count = 0
    for _ in range(iterations):
        ok, _, _ = verify_crystal_witness_division_free(N, d0, w)
        if ok:
            valid_count += 1
    return valid_count


def run_benchmarks():
    print("=" * 74)
    print("5UP / ES_Zeros Division-Free Verifiable Witness Benchmark (6 CPU Cores)")
    print("=" * 74)

    # 1. Benchmark 4096-bit .5upm Cut-Line Crystal Witness vs Trial Division
    N, d0, w = generate_close_semiprime_and_witness(bits=4096, s_target=8192)
    ok, p_rec, q_rec = verify_crystal_witness_division_free(N, d0, w)
    print(f"[Protocol I] 4096-bit Semiprime Crystal Witness:")
    print(f"  Witness Payload : eps={w.eps} (2b), s={w.s} (14b), rb={w.triadic_rb} (4b) -> 20 bits Core")
    print(f"  Verified Exact  : {ok} (p*q == N: {p_rec * q_rec == N})")

    iters = 50_000
    t0 = time.perf_counter()
    for _ in range(iters):
        _ = (N % p_rec == 0)
    t_div = time.perf_counter() - t0

    t0 = time.perf_counter()
    for _ in range(iters):
        verify_crystal_witness_division_free(N, d0, w)
    t_df = time.perf_counter() - t0

    # Parallel 6-core throughput test
    cores = min(6, mp.cpu_count() or 6)
    t0 = time.perf_counter()
    with mp.Pool(processes=cores) as pool:
        totals = pool.map(_worker_verify_batch, [(N, d0, w, iters // cores)] * cores)
    t_par = time.perf_counter() - t0

    print(f"  4096-bit BigInt Division (50k)      : {t_div:.4f} s")
    print(f"  1-Core Division-Free Verify (50k)   : {t_df:.4f} s")
    print(f"  {cores}-Core Division-Free Verify (50k)   : {t_par:.4f} s ({sum(totals):,} verified)")

    # 2. Benchmark Protocol II: Bilateral G4 Mirror Certificate on M = 510,510
    M = 510_510
    r = 1  # (510509, 510511)
    # Active primes up to cube-root (2*M)^(1/3) = 100
    primes_up_to_100 = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    g4_witnesses = build_bilateral_g4_witnesses(M, r, primes_up_to_100)
    g4_ok = verify_bilateral_g4_division_free(M, r, g4_witnesses)
    print("-" * 74)
    print(f"[Protocol II] Bilateral G4 Cube-Root Witness (2M = {2*M:,}, r = {r}):")
    print(f"  Cube-Root Primes Checked : {len(primes_up_to_100)} primes <= (2M)^(1/3)")
    print(f"  Division-Free G4 Valid   : {g4_ok} (Zero DIV/MOD instructions executed)")
    print("=" * 74)


if __name__ == "__main__":
    run_benchmarks()