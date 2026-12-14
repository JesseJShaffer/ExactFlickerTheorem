#!/usr/bin/env python3
"""
5UP / FiberSpace / ES_Zeros True Random Number Species Resolver (v8)
Architecture for Arbitrary Random Integers & Unbalanced Random Semiprimes:
  1. Stage 1 (Primorial Lighthouse Batch-GCD): Extracts all prime owners <= 50,000
     via a single gcd(N, Primorial_50000) call + OMC wheel up to N^{1/3}.
  2. Stage 2 (12-Thread Ryzen OpenMP Multi-Ray sqrt(k*N) Cut-Line Fan):
     Sweeps k = 1 .. N^{1/3} across the reciprocal cut-lines d_k = isqrt(k*N)
     with bounded Shear window s_k <= ceil(N^{1/6} / (4*sqrt(k))) and 64-bit
     quadratic residue bitmasks (mod 64, 63, 65, 11).
  3. Stage 3 (Batched Square-Residual Geodesic on QR Grid):
     For >64-bit random cofactors, walks r_N(x^2 + c) with batched gcd(|x - y|, N).
  4. Stage 4 (Full Exact Species Synthesis): Outputs Model A, Model B, UnitProcession,
     and Step 142/145 Triadic Power Shells (r, a, b).
"""

import ctypes
import json
import logging
import secrets
import subprocess
import time
from math import isqrt, gcd, prod
from pathlib import Path
from typing import Dict, List, Tuple

LAB_DIR = Path("./fiveup_reciprocal_zero_lab")
LAB_DIR.mkdir(parents=True, exist_ok=True)
LOG_FILE = LAB_DIR / "random_species_resolution.log"
JSON_FILE = LAB_DIR / "random_species_certificates.json"
C_SRC_FILE = LAB_DIR / "fiveup_multiray_random.c"
SO_FILE = LAB_DIR / "libfiveup_multiray_random.so"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, mode="w", encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger("5UP_Random_Resolver")


# ---------------------------------------------------------------------------
# 1. Native 12-Thread Ryzen OpenMP Multi-Ray sqrt(k*N) Cut-Line Kernel
# ---------------------------------------------------------------------------
C_MULTIRAY_CODE = r"""
#include <stdint.h>
#include <math.h>
#include <omp.h>

typedef unsigned __int128 u128;

static inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/*
 * Sweeps the Multi-Ray Reciprocal Cut-Line Fan N_k = k * N for k = 1 .. k_max
 * plus OMC wheel up to cbrt_N across all 12 Ryzen threads.
 * Uses 64-bit quadratic residue bitmasks mod 64, mod 63, mod 65, and mod 11.
 */
int resolve_random_u64_multiray_omp(
    uint64_t N,
    uint64_t cbrt_N,
    double sixth_root_N,
    uint64_t *out_p,
    uint64_t *out_q,
    uint64_t *out_winning_k,
    uint64_t *out_s_offset,
    uint64_t *out_rays_tested
) {
    /* Precompute 64-bit quadratic residue absorber bitmasks */
    uint64_t mask64 = 0, mask63 = 0, mask65 = 0, mask11 = 0;
    for (uint64_t i = 0; i < 64; ++i) mask64 |= (1ULL << ((i * i) & 63ULL));
    for (uint64_t i = 0; i < 63; ++i) mask63 |= (1ULL << ((i * i) % 63ULL));
    for (uint64_t i = 0; i < 65; ++i) {
        uint64_t r = (i * i) % 65ULL;
        if (r < 64) mask65 |= (1ULL << r);
    }
    for (uint64_t i = 0; i < 11; ++i) mask11 |= (1ULL << ((i * i) % 11ULL));

    volatile int found = 0;
    uint64_t best_p = 0, best_q = 0, best_k = 0, best_s = 0;
    uint64_t rays_count = 0;

    #pragma omp parallel reduction(+:rays_count)
    {
        /* Phase A: Parallel OMC First-Owner check up to N^{1/3} */
        #pragma omp for schedule(dynamic, 1024) nowait
        for (uint64_t j = 1; j <= (cbrt_N + 6) / 6; ++j) {
            if (found) continue;
            uint64_t d1 = 6 * j - 1;
            uint64_t d2 = 6 * j + 1;
            if (d1 > 1 && d1 <= cbrt_N && (N % d1 == 0)) {
                #pragma omp critical
                {
                    if (!found) {
                        best_p = d1;
                        best_q = N / d1;
                        best_k = 0;
                        best_s = 0;
                        found = 1;
                    }
                }
            }
            if (!found && d2 <= cbrt_N && (N % d2 == 0)) {
                #pragma omp critical
                {
                    if (!found) {
                        best_p = d2;
                        best_q = N / d2;
                        best_k = 0;
                        best_s = 0;
                        found = 1;
                    }
                }
            }
        }

        /* Phase B: Parallel Multi-Ray sqrt(4*k*N) Cut-Line Sweep */
        #pragma omp for schedule(dynamic, 1024)
        for (uint64_t k = 1; k <= cbrt_N; ++k) {
            if (found) continue;
            rays_count++;

            u128 four_kN = ((u128)k * (u128)N) << 2;
            /* Exact hardware 80-bit extended-precision seed for isqrt(4*k*N) */
            uint64_t A_min = (uint64_t)sqrtl((long double)four_kN);
            while (((u128)A_min * (u128)A_min) < four_kN) A_min++;

            uint64_t max_s = (uint64_t)(sixth_root_N / (4.0 * sqrt((double)k))) + 2ULL;

            /* Parity lock from 2^3 / 2^4 square absorber shell */
            uint64_t A_start = A_min;
            uint64_t A_step = 1;
            if ((k & 1ULL) == 0) {
                if ((A_start & 1ULL) == 0) A_start++;
                A_step = 2;
            } else {
                uint64_t target_parity = (k + N) & 1ULL;
                if ((A_start & 1ULL) != target_parity) A_start++;
                A_step = 2;
            }

            uint64_t A_end = A_min + max_s;
            for (uint64_t A = A_start; A <= A_end; A += A_step) {
                uint64_t D = (uint64_t)(((u128)A * (u128)A) - four_kN);

                /* 4-Channel 64-Bit Bitmask Filter (mod 64, 63, 65, 11) */
                if (!((mask64 >> (D & 63ULL)) & 1ULL)) continue;
                if (!((mask63 >> (D % 63ULL)) & 1ULL)) continue;
                uint64_t r65 = D % 65ULL;
                if (r65 < 64 && !((mask65 >> r65) & 1ULL)) continue;
                if (!((mask11 >> (D % 11ULL)) & 1ULL)) continue;

                uint64_t root = (uint64_t)sqrt((double)D + 0.5);
                if (root * root == D) {
                    uint64_t g = gcd_u64(A - root, N);
                    if (g > 1 && g < N) {
                        #pragma omp critical
                        {
                            if (!found) {
                                uint64_t o = N / g;
                                best_p = (g < o) ? g : o;
                                best_q = (g < o) ? o : g;
                                best_k = k;
                                best_s = A - A_min;
                                found = 1;
                            }
                        }
                        break;
                    }
                }
            }
        }
    }

    *out_rays_tested = rays_count;
    if (found) {
        *out_p = best_p;
        *out_q = best_q;
        *out_winning_k = best_k;
        *out_s_offset = best_s;
        return 1;
    }
    return 0;
}
"""


def compile_multiray_kernel() -> ctypes.CDLL | None:
    C_SRC_FILE.write_text(C_MULTIRAY_CODE, encoding="utf-8")
    cmd = [
        "gcc",
        "-O3",
        "-march=native",
        "-fopenmp",
        "-shared",
        "-fPIC",
        str(C_SRC_FILE),
        "-lm",
        "-o",
        str(SO_FILE),
    ]
    try:
        subprocess.run(cmd, check=True, capture_output=True, text=True)
        lib = ctypes.CDLL(str(SO_FILE.resolve()))
        lib.resolve_random_u64_multiray_omp.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_double,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
        ]
        lib.resolve_random_u64_multiray_omp.restype = ctypes.c_int
        logger.info("Compiled 12-Thread Ryzen Multi-Ray Cut-Line Kernel: %s", SO_FILE)
        return lib
    except Exception as exc:
        logger.warning("C compile skipped (%s); falling back to Python.", exc)
        return None


# ---------------------------------------------------------------------------
# 2. Precomputation & Comparison: Single-Ray (k=1) vs Multi-Ray (sqrt(kN)) Space
# ---------------------------------------------------------------------------
def precompute_single_vs_multiray_spaces(N: int) -> Dict[str, object]:
    """
    Compares:
      Space A: Single-Ray (k = 1) Cut-Line at d0 = isqrt(N).
      Space B: Multi-Ray Cut-Line Fan N_k = k * N across k = 1 .. 100,
               logging the exact collapse of s_k when k hits the factor ratio q/p.
    """
    d0 = isqrt(N)
    Q0, r0 = divmod(N, d0)

    ray_fan_3d = []
    for k in range(1, 101):
        Nk = k * N
        dk = isqrt(Nk)
        Qk, rk = divmod(Nk, dk)
        # Check if s_k = 0 or 1 yields a direct cut-line strike via gcd
        A_min = isqrt(4 * Nk)
        if A_min * A_min < 4 * Nk:
            A_min += 1
        strike_s = -1
        strike_factor = 1
        for s_try in range(0, 60):
            A = A_min + s_try
            D = A * A - 4 * Nk
            root = isqrt(D)
            if root * root == D:
                g = gcd((A - root) // 2 if (A - root) % 2 == 0 else A - root, N)
                if 1 < g < N:
                    strike_s = s_try
                    strike_factor = min(g, N // g)
                    break
        ray_fan_3d.append({
            "k": k,
            "dk": dk,
            "Qk": Qk,
            "rk": rk,
            "strike_s_in_window": strike_s,
            "strike_factor": strike_factor,
        })

    winning_rays = [r for r in ray_fan_3d if r["strike_s_in_window"] >= 0]
    return {
        "N": N,
        "single_ray_k1": {"d0": d0, "Q0": Q0, "r0": r0},
        "winning_rays_in_top_100": winning_rays,
    }


# ---------------------------------------------------------------------------
# 3. Primorial Anchor Batch-GCD + Batched Square-Residual Geodesic (>64-bit)
# ---------------------------------------------------------------------------
def build_primorial_anchor(limit: int = 50000) -> Tuple[List[int], int]:
    """Constructs the finite prime generator set <= limit and its Primorial W_B."""
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    primes = [i for i, v in enumerate(sieve) if v]
    return primes, prod(primes)


PRIMES_50K, PRIMORIAL_50K = build_primorial_anchor(50000)


def is_prime_multiscale(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_certified_prime(anchor: int) -> int:
    c = anchor if anchor % 2 == 1 else anchor + 1
    while not is_prime_multiscale(c):
        c += 2
    return c


def square_residual_geodesic_split(N: int) -> Tuple[int, int, int]:
    """
    5UP Square-Residual Geodesic Walker on the QR Grid:
    Iterates x -> r_N(x^2 + c) and accumulates batched modular differences
    to detect shared-core OMC collisions via gcd(batch_prod, N).
    """
    if N % 2 == 0:
        return 2, N // 2, 1
    steps = 0
    for c in range(1, 64):
        y = 2
        r = 1
        q = 1
        g = 1
        m = 128
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % N
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + c) % N
                    q = (q * abs(x - y)) % N
                    steps += 1
                g = gcd(q, N)
                k += m
            r <<= 1
        if g == N:
            while True:
                ys = (ys * ys + c) % N
                g = gcd(abs(x - ys), N)
                steps += 1
                if g > 1:
                    break
        if 1 < g < N:
            return min(g, N // g), max(g, N // g), steps
    raise RuntimeError(f"Failed to split {N}")


# ---------------------------------------------------------------------------
# 4. Complete Random Number Deconstructor & Exact Species Extractor
# ---------------------------------------------------------------------------
def resolve_random_integer_species(
    N: int, lib: ctypes.CDLL | None
) -> Dict[str, object]:
    t0 = time.perf_counter()
    ledger: Dict[int, int] = {}
    trace_events: List[str] = []
    total_rays_tested = 0

    def record_prime(p: int, mult: int) -> None:
        ledger[p] = ledger.get(p, 0) + mult

    rem = N

    # Stage 1: Primorial Lighthouse Batch-GCD (All primes <= 50,000 in O(1) GCD)
    g = gcd(rem, PRIMORIAL_50K)
    if g > 1:
        for p in PRIMES_50K:
            if g % p == 0:
                cnt = 0
                while rem % p == 0:
                    rem //= p
                    cnt += 1
                record_prime(p, cnt)
                trace_events.append(f"Primorial_Batch_GCD(p={p}^{cnt})")
                g //= p
                if g == 1:
                    break

    # Stage 2: Recursive Multi-Ray Cut-Line Fan + Square-Residual Geodesic
    stack: List[Tuple[int, int]] = [(rem, 1)] if rem > 1 else []
    while stack:
        curr, mult = stack.pop()
        if curr <= 1:
            continue
        if is_prime_multiscale(curr):
            record_prime(curr, mult)
            trace_events.append(f"Certified_Prime({curr})")
            continue

        # Exact Square-Root Cut-Line Fixed Point
        root = isqrt(curr)
        if root * root == curr:
            stack.append((root, mult * 2))
            trace_events.append(f"Square_Fixed_Point({root}^2)")
            continue

        # Use 12-Thread Ryzen Multi-Ray sqrt(k*N) Cut-Line Engine for <= 64-bit cores
        if lib is not None and curr.bit_length() <= 64:
            cbrt_c = int(round(curr ** (1.0 / 3.0))) + 2
            sixth_c = float(curr ** (1.0 / 6.0))
            out_p = ctypes.c_uint64(0)
            out_q = ctypes.c_uint64(0)
            out_k = ctypes.c_uint64(0)
            out_s = ctypes.c_uint64(0)
            out_rays = ctypes.c_uint64(0)

            hit = lib.resolve_random_u64_multiray_omp(
                curr,
                cbrt_c,
                sixth_c,
                ctypes.byref(out_p),
                ctypes.byref(out_q),
                ctypes.byref(out_k),
                ctypes.byref(out_s),
                ctypes.byref(out_rays),
            )
            total_rays_tested += out_rays.value
            if hit == 1 and 1 < out_p.value < curr:
                p_f, q_f = int(out_p.value), int(out_q.value)
                mode_tag = (
                    f"MultiRay_Cutline(k={out_k.value}, s={out_s.value})"
                    if out_k.value > 0
                    else f"OMC_Wheel(p={p_f})"
                )
                trace_events.append(mode_tag)
                stack.append((p_f, mult))
                stack.append((q_f, mult))
                continue

        # Stage 3: Square-Residual Geodesic Split for >64-bit composite cofactors
        f1, f2, geo_steps = square_residual_geodesic_split(curr)
        trace_events.append(f"Square_Residual_Geodesic(steps={geo_steps})")
        stack.append((f1, mult))
        stack.append((f2, mult))

    # Stage 4: Synthesize Exact Species Invariants (Model A, Model B, Step 142)
    sorted_p = sorted(ledger.keys())
    assert prod(p ** ledger[p] for p in sorted_p) == N, "Species reconstruction error!"

    omega_distinct = len(sorted_p)
    omega_total = sum(ledger.values())
    lpf = sorted_p[0]
    gpf = sorted_p[-1]

    core_A = prod(p ** (ledger[p] % 2) for p in sorted_p)
    shell_B = prod(p ** (ledger[p] // 2) for p in sorted_p)
    omega_core_A = sum(1 for p in sorted_p if ledger[p] % 2 == 1)
    omega_sq_a = sum((ledger[p] + 1) // 2 for p in sorted_p)
    rho_b = omega_core_A + (1 if shell_B > 1 else 0)

    triadic = {}
    R_lin, S_sq, C_cube = 1, 1, 1
    for p in sorted_p:
        e = ledger[p]
        r_bit = 1 if e == 1 else 0
        b_bit = 1 if (e >= 3 and e % 2 == 1) else 0
        a_cnt = (e - r_bit - 3 * b_bit) // 2
        R_lin *= p ** r_bit
        S_sq *= p ** a_cnt
        C_cube *= p ** b_bit
        triadic[str(p)] = {"e": e, "r": r_bit, "a": a_cnt, "b": b_bit}

    assert R_lin * (S_sq ** 2) * (C_cube ** 3) == N, "Triadic operator check failed!"
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)

    return {
        "N": str(N),
        "bits": N.bit_length(),
        "digits": len(str(N)),
        "exponent_ledger": {str(p): ledger[p] for p in sorted_p},
        "omega_distinct": omega_distinct,
        "Omega_total": omega_total,
        "UnitProcession_Z_LPF": str(lpf),
        "UnitProcession_Y_Cofactor": str(N // lpf),
        "Model_A_Omega_Sq": omega_sq_a,
        "Model_B_Rho_Rank": rho_b,
        "Squarefree_Core_A": str(core_A),
        "Square_Shell_Root_B": str(shell_B),
        "Step142_Triadic_Shells": triadic,
        "resolution_trace": trace_events,
        "multiray_cutlines_evaluated": total_rays_tested,
        "elapsed_ms": elapsed_ms,
    }


# ---------------------------------------------------------------------------
# 5. Execution Suite: Precomputed Space Comparison + Live Cryptographic Randoms
# ---------------------------------------------------------------------------
def main() -> None:
    logger.info("=== Starting 5UP True Random Number Species Resolver (v8) ===")
    lib = compile_multiray_kernel()

    # Step 1: Compare Single-Ray (k=1) vs Multi-Ray (sqrt(kN)) Space on Wide-Ratio Semiprime
    wide_N = 104729 * 9548653  # s_1 = 7,653,362 on k=1
    space_comp = precompute_single_vs_multiray_spaces(wide_N)
    logger.info(
        "Precomputed Single-Ray vs Multi-Ray Space for N=%d: k=1 had s=7,653,362, "
        "while Multi-Ray Cut-Line Fan hit direct zero strikes at: %s",
        wide_N,
        space_comp["winning_rays_in_top_100"],
    )

    test_cases: List[Tuple[str, int]] = []

    # Group A: 4 Fresh Cryptographic Random 64-Bit Integers
    for i in range(1, 5):
        rand_64 = secrets.randbits(64) | (1 << 63) | 1
        test_cases.append((f"Random 64-Bit Integer #{i}", rand_64))

    # Group B: 3 Worst-Case Unbalanced Random 60-Bit Semiprimes (Arbitrary q/p Ratio)
    for i in range(1, 4):
        p_rand = next_certified_prime(secrets.randbits(28) | (1 << 27) | 1)
        q_rand = next_certified_prime(secrets.randbits(32) | (1 << 31) | 1)
        test_cases.append((f"Unbalanced Random 60-Bit Semiprime #{i} (q/p ~ {q_rand/p_rand:.2f})", p_rand * q_rand))

    # Group C: 4 Fresh Cryptographic Random 128-Bit Integers
    for i in range(1, 5):
        rand_128 = secrets.randbits(128) | (1 << 127) | 1
        test_cases.append((f"Random 128-Bit Integer #{i}", rand_128))

    results = {}
    for label, N_val in test_cases:
        cert = resolve_random_integer_species(N_val, lib)
        results[label] = cert
        logger.info(
            "[%s] N=%s (%d-bit) | Factors=%s | omega=%d, Omega=%d, ModelA_Sq=%d, ModelB_Rho=%d | "
            "Trace=%s | Solved in %.3f ms!",
            label,
            cert["N"],
            cert["bits"],
            cert["exponent_ledger"],
            cert["omega_distinct"],
            cert["Omega_total"],
            cert["Model_A_Omega_Sq"],
            cert["Model_B_Rho_Rank"],
            cert["resolution_trace"],
            cert["elapsed_ms"],
        )

    with open(JSON_FILE, "w", encoding="utf-8") as f:
        json.dump(
            {
                "single_vs_multiray_space_comparison": space_comp,
                "random_number_certificates": results,
            },
            f,
            indent=2,
        )
    logger.info("Saved all Random Number Exact Species Certificates to %s", JSON_FILE)


if __name__ == "__main__":
    main()