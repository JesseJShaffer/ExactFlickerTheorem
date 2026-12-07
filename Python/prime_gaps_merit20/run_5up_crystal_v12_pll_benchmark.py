#!/usr/bin/env python3
"""
5UP / 5iBER / ES_Zeros — v12 Burau-PLL, Triple Square-Absorber & Native .5upm Crystal Lab
Improvements over v11:
  1. Warm OpenMP thread pool + fine-grained 16-block chunks + immediate inner-loop
     early exit when `s > best_s`.
  2. Triple 64-bit Square-Absorber Pre-Filter (mod 64 x mod 63 x mod 65 -> exact 1/65
     pass rate, rejecting 98.46% of surviving non-squares before isqrt_u128).
  3. Native Zen 2 C Bitwise Homomorphic .5upm Crystal Multiplier (nanosecond scale).
  4. Tests s ~ 100M, s ~ 526M, and a 1-Billion Shear (s ~ 1,050,000,000) stress test.
"""

import ctypes
import json
import logging
import subprocess
import time
from math import isqrt, gcd, prod
from pathlib import Path
from typing import Dict, List, Tuple

LAB_DIR = Path("./fiveup_reciprocal_zero_lab")
LAB_DIR.mkdir(parents=True, exist_ok=True)
LOG_FILE = LAB_DIR / "crystal_v12_pll_benchmark.log"
JSON_FILE = LAB_DIR / "crystal_v12_pll_metrics.json"
C_SRC_FILE = LAB_DIR / "fiveup_crystal_v12_kernel.c"
SO_FILE = LAB_DIR / "libfiveup_crystal_v12.so"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, mode="w", encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger("5UP_Crystal_v12_Lab")

AUX_PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
FIRST_64_PRIMES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
)
PRIME_TO_IDX = {p: i for i, p in enumerate(FIRST_64_PRIMES)}


# ---------------------------------------------------------------------------
# 1. v12 C/OpenMP Kernel: Triple Square-Absorber + Native .5upm Crystal ALU
# ---------------------------------------------------------------------------
C_V12_KERNEL_CODE = r"""
#include <stdint.h>
#include <omp.h>

typedef unsigned __int128 u128;

static inline uint64_t isqrt_u128(u128 x) {
    if (x == 0) return 0;
    uint64_t hi = (uint64_t)(x >> 64);
    uint64_t lo = (uint64_t)x;
    int bits = (hi != 0) ? (128 - __builtin_clzll(hi)) : (64 - __builtin_clzll(lo));
    u128 r = ((u128)1) << ((bits + 1) >> 1);
    while (1) {
        u128 nr = (r + x / r) >> 1;
        if (nr >= r) break;
        r = nr;
    }
    return (uint64_t)r;
}

/* Warm up OpenMP thread pool so benchmark timings exclude OS thread creation */
void warmup_omp_pool(void) {
    volatile uint64_t acc = 0;
    #pragma omp parallel reduction(+:acc)
    {
        acc += (uint64_t)omp_get_thread_num();
    }
}

int sweep_crystal_v12_omp(
    uint64_t N_hi, uint64_t N_lo,
    uint64_t d0, uint64_t Q0,
    uint64_t M0,
    const uint16_t *slots, int num_slots,
    const uint8_t *aux_primes,
    const uint64_t *pat_hi, const uint64_t *pat_lo,
    const uint8_t *slot_phase_shifts,
    int num_aux,
    uint64_t max_frames,
    uint64_t *out_s, uint64_t *out_P, uint64_t *out_Q,
    uint64_t *out_slots_scanned, uint64_t *out_words_anded, uint64_t *out_isqrt_calls
) {
    u128 Nab = (((u128)N_hi) << 64) | (u128)N_lo;
    u128 A0 = (u128)d0 + (u128)Q0;
    u128 four_Nab = Nab << 2;

    /* Triple 64-bit Quadratic-Residue Absorber Masks (12/64 * 16/63 * 21/65 = 1/65) */
    const uint64_t sq_mask_mod64 = 0x0202021202030213ULL;
    const uint64_t sq_mask_mod63 = 0x0402483012450293ULL;
    const uint64_t sq_mask_mod65 = 0x218a019866014613ULL;

    u128 pat128[14];
    uint8_t step64[14];
    for (int k = 0; k < num_aux; ++k) {
        pat128[k] = (((u128)pat_hi[k]) << 64) | (u128)pat_lo[k];
        step64[k] = (uint8_t)(64U % aux_primes[k]);
    }

    uint64_t total_blocks = (max_frames + 63ULL) >> 6;
    const uint64_t CHUNK_BLOCKS = 16ULL; /* 1,024 frames per chunk for fast early exit */
    uint64_t num_chunks = (total_blocks + CHUNK_BLOCKS - 1ULL) / CHUNK_BLOCKS;

    volatile int found = 0;
    volatile uint64_t best_s = UINT64_MAX;
    uint64_t best_P = 0, best_Q = 0;
    uint64_t total_slots = 0;
    uint64_t total_words = 0;
    uint64_t total_isqrt = 0;

    #pragma omp parallel reduction(+:total_slots, total_words, total_isqrt)
    {
        #pragma omp for schedule(dynamic, 1)
        for (uint64_t cid = 0; cid < num_chunks; ++cid) {
            uint64_t blk_start = cid * CHUNK_BLOCKS;
            uint64_t blk_end = blk_start + CHUNK_BLOCKS;
            if (blk_end > total_blocks) blk_end = total_blocks;

            uint64_t f_chunk_start = blk_start << 6;
            if (found && f_chunk_start * M0 > best_s) continue;

            for (int i = 0; i < num_slots; ++i) {
                if (found && f_chunk_start * M0 > best_s) break;

                uint64_t tau = (uint64_t)slots[i];
                const uint8_t *c_shift = &slot_phase_shifts[i * num_aux];

                uint8_t u[14];
                for (int k = 0; k < num_aux; ++k) {
                    uint8_t m = aux_primes[k];
                    u[k] = (uint8_t)((f_chunk_start + (uint64_t)c_shift[k]) % (uint64_t)m);
                }

                for (uint64_t blk = blk_start; blk < blk_end; ++blk) {
                    uint64_t f0 = blk << 6;
                    if (found && f0 * M0 > best_s) break;

                    uint64_t survivors = UINT64_MAX;
                    for (int k = 0; k < num_aux; ++k) {
                        uint8_t uk = u[k];
                        survivors &= (uint64_t)(pat128[k] >> uk);
                        uint8_t nk = uk + step64[k];
                        uint8_t mk = aux_primes[k];
                        u[k] = (nk >= mk) ? (uint8_t)(nk - mk) : nk;
                    }

                    total_words++;
                    total_slots += 64ULL;
                    if (!survivors) continue;

                    while (survivors) {
                        int b = __builtin_ctzll(survivors);
                        survivors &= (survivors - 1ULL);

                        uint64_t f = f0 + (uint64_t)b;
                        uint64_t s = f * M0 + tau;

                        u128 A = A0 + (u128)s;
                        u128 A2 = A * A;
                        if (A2 < four_Nab) continue;

                        u128 D = A2 - four_Nab;
                        /* Stage 1: Mod-64 Square Absorber (12/64) */
                        if (!((sq_mask_mod64 >> ((uint64_t)D & 63ULL)) & 1ULL)) continue;
                        /* Stage 2: Mod-63 & Mod-65 Square Absorbers (16/63 * 21/65) */
                        uint64_t d_mod_4095 = (uint64_t)(D % 4095ULL);
                        if (!((sq_mask_mod63 >> (d_mod_4095 % 63ULL)) & 1ULL)) continue;
                        uint64_t r65 = d_mod_4095 % 65ULL;
                        if (r65 < 64ULL && !((sq_mask_mod65 >> r65) & 1ULL)) continue;

                        total_isqrt++;
                        u128 root = (u128)isqrt_u128(D);
                        if (root * root == D) {
                            u128 P = (A - root) >> 1;
                            u128 Q = (A + root) >> 1;
                            if (P > 1 && P * Q == Nab) {
                                #pragma omp critical
                                {
                                    if (s < best_s) {
                                        best_s = s;
                                        best_P = (uint64_t)P;
                                        best_Q = (uint64_t)Q;
                                        found = 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    *out_slots_scanned = total_slots;
    *out_words_anded = total_words;
    *out_isqrt_calls = total_isqrt;
    if (found) {
        *out_s = best_s;
        *out_P = best_P;
        *out_Q = best_Q;
        return 1;
    }
    return 0;
}

/*
 * Native Zen 2 C Homomorphic .5upm Crystal Multiplier:
 * Executes `iters` homomorphic crystal multiplications across all 64 prime channels
 * in registers using XOR, AND, and TZCNT.
 */
void homomorphic_crystal_mul_bench_c(
    uint64_t r1, uint64_t b1, const uint16_t *a1, uint64_t a1_nz_mask,
    uint64_t r2, uint64_t b2, const uint16_t *a2, uint64_t a2_nz_mask,
    uint64_t iters,
    uint64_t *out_r, uint64_t *out_b, uint16_t *out_a
) {
    uint64_t r_res = 0, b_res = 0;
    for (uint64_t it = 0; it < iters; ++it) {
        uint64_t z1 = ~(r1 | b1 | a1_nz_mask);
        uint64_t z2 = ~(r2 | b2 | a2_nz_mask);
        uint64_t odd_out = (r1 ^ b1) ^ (r2 ^ b2);
        r_res = (r1 & z2) | (r2 & z1);
        b_res = odd_out ^ r_res;

        uint64_t active = r1 | r2 | b1 | b2 | a1_nz_mask | a2_nz_mask;
        while (active) {
            int idx = __builtin_ctzll(active);
            active &= (active - 1ULL);
            uint16_t ri1 = (uint16_t)((r1 >> idx) & 1ULL);
            uint16_t ri2 = (uint16_t)((r2 >> idx) & 1ULL);
            uint16_t ro  = (uint16_t)((r_res >> idx) & 1ULL);
            uint16_t bi1 = (uint16_t)((b1 >> idx) & 1ULL);
            uint16_t bi2 = (uint16_t)((b2 >> idx) & 1ULL);
            uint16_t bo  = (uint16_t)((b_res >> idx) & 1ULL);
            out_a[idx] = (uint16_t)(a1[idx] + a2[idx] + ((ri1 + ri2 - ro) + 3U * (bi1 + bi2 - bo)) / 2U);
        }
    }
    *out_r = r_res;
    *out_b = b_res;
}
"""


def compile_v12_kernel() -> ctypes.CDLL:
    C_SRC_FILE.write_text(C_V12_KERNEL_CODE, encoding="utf-8")
    cmd = [
        "gcc",
        "-O3",
        "-march=native",
        "-fopenmp",
        "-shared",
        "-fPIC",
        str(C_SRC_FILE),
        "-o",
        str(SO_FILE),
    ]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    lib = ctypes.CDLL(str(SO_FILE.resolve()))
    lib.warmup_omp_pool.argtypes = []
    lib.warmup_omp_pool.restype = None

    lib.sweep_crystal_v12_omp.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint16), ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint8), ctypes.c_int, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.sweep_crystal_v12_omp.restype = ctypes.c_int

    lib.homomorphic_crystal_mul_bench_c.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint16), ctypes.c_uint64,
        ctypes.c_uint64, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint16), ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint16),
    ]
    lib.homomorphic_crystal_mul_bench_c.restype = None
    return lib


# ---------------------------------------------------------------------------
# 2. Helpers & Benchmark Runners
# ---------------------------------------------------------------------------
def is_prime_multiscale(n: int) -> bool:
    if n < 2:
        return False
    for p in FIRST_64_PRIMES[:16]:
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


def compile_compact_l1_bitsets(Nab: int, d0: int, Q0: int) -> Dict[str, object]:
    anchor_sum = d0 + Q0
    M0 = 1
    tdm_slots = [0]
    for m in (8, 9, 5, 7):
        r_m = Nab % m
        valid_s = set()
        for p_res in range(1, m):
            if gcd(p_res, m) == 1:
                q_res = (r_m * pow(p_res, -1, m)) % m
                if (p_res * q_res) % m == r_m and gcd(q_res, m) == 1:
                    valid_s.add((p_res + q_res - anchor_sum) % m)
        valid_m = sorted(valid_s)
        new_M = M0 * m
        inv_M = pow(M0, -1, m)
        new_slots = []
        for a in tdm_slots:
            for b in valid_m:
                k = ((b - a) * inv_M) % m
                new_slots.append(a + M0 * k)
        M0 = new_M
        tdm_slots = sorted(new_slots)

    active_primes: List[int] = []
    pat128_list: List[int] = []
    inv_M0_list: List[int] = []

    for m in AUX_PRIMES:
        r_m = Nab % m
        if r_m == 0:
            continue
        valid_s_mask = 0
        for p_res in range(1, m):
            q_res = (r_m * pow(p_res, -1, m)) % m
            s_res = (p_res + q_res - anchor_sum) % m
            valid_s_mask |= (1 << s_res)
        frame_base_mask = 0
        for u in range(m):
            s_u = (u * M0) % m
            if (valid_s_mask >> s_u) & 1:
                frame_base_mask |= (1 << u)
        pat128 = 0
        shift = 0
        while shift < 128:
            pat128 |= (frame_base_mask << shift)
            shift += m
        pat128 &= (1 << 128) - 1
        active_primes.append(m)
        pat128_list.append(pat128)
        inv_M0_list.append(pow(M0, -1, m))

    slot_shifts = [
        [(tau * inv_M0_list[k]) % active_primes[k] for k in range(len(active_primes))]
        for tau in tdm_slots
    ]
    return {
        "M0": M0,
        "tdm_slots": tdm_slots,
        "aux_primes": active_primes,
        "pat128": pat128_list,
        "slot_phase_shifts": slot_shifts,
    }


def run_v12_sweep(N: int, lib: ctypes.CDLL, max_frames: int) -> Dict[str, object]:
    d0 = isqrt(N)
    Q0, _ = divmod(N, d0)
    compiled = compile_compact_l1_bitsets(N, d0, Q0)
    M0 = compiled["M0"]
    tdm_slots = compiled["tdm_slots"]
    aux_primes = compiled["aux_primes"]
    pat128 = compiled["pat128"]
    slot_shifts = compiled["slot_phase_shifts"]

    N_hi = (N >> 64) & ((1 << 64) - 1)
    N_lo = N & ((1 << 64) - 1)
    n_slots = len(tdm_slots)
    n_aux = len(aux_primes)

    c_slots = (ctypes.c_uint16 * n_slots)(*tdm_slots)
    c_primes = (ctypes.c_uint8 * n_aux)(*aux_primes)
    c_pat_hi = (ctypes.c_uint64 * n_aux)(*[(p >> 64) & ((1 << 64) - 1) for p in pat128])
    c_pat_lo = (ctypes.c_uint64 * n_aux)(*[p & ((1 << 64) - 1) for p in pat128])
    flat_shifts = [s for row in slot_shifts for s in row]
    c_shifts = (ctypes.c_uint8 * len(flat_shifts))(*flat_shifts)

    out_s = ctypes.c_uint64(0)
    out_P = ctypes.c_uint64(0)
    out_Q = ctypes.c_uint64(0)
    out_slots = ctypes.c_uint64(0)
    out_words = ctypes.c_uint64(0)
    out_isqrt = ctypes.c_uint64(0)

    t0 = time.perf_counter()
    hit = lib.sweep_crystal_v12_omp(
        N_hi, N_lo, d0, Q0, M0,
        c_slots, n_slots, c_primes, c_pat_hi, c_pat_lo, c_shifts, n_aux,
        max_frames,
        ctypes.byref(out_s), ctypes.byref(out_P), ctypes.byref(out_Q),
        ctypes.byref(out_slots), ctypes.byref(out_words), ctypes.byref(out_isqrt),
    )
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    assert hit == 1 and out_P.value * out_Q.value == N
    return {
        "s_found": out_s.value,
        "tdm_slots_scanned": out_slots.value,
        "words_64_anded": out_words.value,
        "isqrt_evals": out_isqrt.value,
        "elapsed_ms": elapsed_ms,
        "shear_per_sec": int(out_s.value / (elapsed_ms / 1000.0)),
    }


def main() -> None:
    logger.info("=== Starting 5UP Crystal v12 (Triple Square-Absorber + Native Crystal ALU) ===")
    lib = compile_v12_kernel()
    lib.warmup_omp_pool()

    # 1. Benchmark s ~ 100M, s ~ 526M, and s ~ 1.05 Billion Shear Coordinates
    N_100m = next_certified_prime(2487000001) * next_certified_prime(3587000001)
    N_526m = next_certified_prime(1850000001) * next_certified_prime(4350000001)
    N_1b = next_certified_prime(1520000001) * next_certified_prime(5120000001)

    m_100m = run_v12_sweep(N_100m, lib, max_frames=50000)
    m_526m = run_v12_sweep(N_526m, lib, max_frames=250000)
    m_1b = run_v12_sweep(N_1b, lib, max_frames=500000)

    for tag, m in [
        ("v12 s ~ 100M (Warm Pool + Triple Sq-Absorber)", m_100m),
        ("v12 s ~ 526M Stress", m_526m),
        ("v12 s ~ 1.08 Billion Ultra-Shear Stress", m_1b),
    ]:
        logger.info(
            "[%s] s=%d | Words ANDed=%d | isqrt=%d | Solved in %.3f ms (%s Shear coords/sec)!",
            tag,
            m["s_found"],
            m["words_64_anded"],
            m["isqrt_evals"],
            m["elapsed_ms"],
            f"{m['shear_per_sec']:,}",
        )

    # 2. Native Zen 2 C Bitwise Homomorphic .5upm Crystal Multiplication Benchmark
    ledger1 = {2: 5, 3: 1, 5: 2, 7: 3, 11: 1, 13: 4, 29: 1}
    ledger2 = {2: 1, 3: 1, 5: 1, 7: 1, 11: 2, 17: 3, 29: 1}

    def encode_c_crystal(ledger: Dict[int, int]):
        r_m, b_m, nz_m = 0, 0, 0
        a_arr = (ctypes.c_uint16 * 64)(*([0] * 64))
        for p, e in ledger.items():
            idx = PRIME_TO_IDX[p]
            r = 1 if e == 1 else 0
            b = 1 if (e >= 3 and e % 2 == 1) else 0
            a = (e - r - 3 * b) // 2
            if r:
                r_m |= (1 << idx)
            if b:
                b_m |= (1 << idx)
            if a > 0:
                a_arr[idx] = a
                nz_m |= (1 << idx)
        return r_m, b_m, a_arr, nz_m

    r1, b1, a1_arr, nz1 = encode_c_crystal(ledger1)
    r2, b2, a2_arr, nz2 = encode_c_crystal(ledger2)
    out_r = ctypes.c_uint64(0)
    out_b = ctypes.c_uint64(0)
    out_a = (ctypes.c_uint16 * 64)(*([0] * 64))

    iters = 1000000
    t_c0 = time.perf_counter()
    lib.homomorphic_crystal_mul_bench_c(
        r1, b1, a1_arr, nz1, r2, b2, a2_arr, nz2,
        iters, ctypes.byref(out_r), ctypes.byref(out_b), out_a,
    )
    c_ns_per_op = ((time.perf_counter() - t_c0) * 1e9) / iters

    # Compare against v11 Python homomorphic time (5,171 ns) and Raw BigInt time (154,222 ns)
    speedup_vs_py_crystal = round(5171.0 / c_ns_per_op, 2)
    speedup_vs_raw_bigint = round(154222.0 / c_ns_per_op, 2)

    logger.info(
        "[Native C .5upm Homomorphic Crystal ALU] 1,000,000 Crystal Multiplications -> "
        "%.2f nanoseconds/op (%.2fx faster than Python Crystal, %.2fx faster than Raw BigInt Re-Extract)!",
        c_ns_per_op,
        speedup_vs_py_crystal,
        speedup_vs_raw_bigint,
    )

    with open(JSON_FILE, "w", encoding="utf-8") as f:
        json.dump(
            {
                "s_100M_v12": m_100m,
                "s_526M_v12": m_526m,
                "s_1B_v12": m_1b,
                "native_c_crystal_homomorphic_ns": round(c_ns_per_op, 2),
                "speedup_vs_python_crystal_x": speedup_vs_py_crystal,
                "speedup_vs_raw_bigint_x": speedup_vs_raw_bigint,
            },
            f,
            indent=2,
        )
    logger.info("Saved v12 metrics to %s", JSON_FILE)


if __name__ == "__main__":
    main()