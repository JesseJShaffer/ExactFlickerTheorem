#!/usr/bin/env python3
"""
5UP / 5iBER / ES_Zeros / MURHPC — v15 Word-Parallel PrimorialLock Sieve,
G4 Reciprocal Carry Mirror, and Factored W420 Kronecker-Ramanujan Benchmark
Connects MURHPC (Steps 19-51) to ES_Zeros (Steps 159-165).
"""

import ctypes
import json
import logging
import subprocess
import time
from math import isqrt
from pathlib import Path
from typing import Dict, List, Tuple

LAB_DIR = Path("./fiveup_reciprocal_zero_lab")
LAB_DIR.mkdir(parents=True, exist_ok=True)
LOG_FILE = LAB_DIR / "murhpc_v15_benchmark.log"
JSON_FILE = LAB_DIR / "murhpc_v15_metrics.json"
C_SRC_FILE = LAB_DIR / "murhpc_v15_kernel.c"
SO_FILE = LAB_DIR / "libmurhpc_v15.so"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, mode="w", encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger("MURHPC_v15_Lab")

ODD_PRIMES_17 = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)


# ---------------------------------------------------------------------------
# 1. Native Zen 2 C/OpenMP Kernel: Word-Parallel PrimorialLock + W420 Fold + G4 Mirror
# ---------------------------------------------------------------------------
C_MURHPC_V15_CODE = r"""
#include <stdint.h>
#include <omp.h>

typedef unsigned __int128 u128;

/*
 * 1. Word-Parallel 64-Bit PrimorialLock Midpoint Sieve (Step 21 + Step 162):
 *    Evaluates 64 integers x in [0, E/2] simultaneously per word using 128-bit
 *    tiled O(1) two-shift masks and exact Physical Z > 1 Generator Resurrection.
 */
uint64_t primorial_lock_word64_count_omp(
    uint64_t E,
    const uint8_t *primes,
    const uint64_t *pat_hi,
    const uint64_t *pat_lo,
    const uint8_t *resurrect_flag, /* 1 iff (E % q != 0 || E == 2*q) */
    int num_primes,
    uint64_t *out_words_processed
) {
    u128 pat128[17];
    for (int k = 0; k < num_primes; ++k) {
        pat128[k] = (((u128)pat_hi[k]) << 64) | (u128)pat_lo[k];
    }

    uint64_t half_E = E >> 1;
    uint64_t num_blocks = (half_E >> 6) + 1ULL;
    uint64_t total_survivors = 0;

    #pragma omp parallel for reduction(+:total_survivors) schedule(static)
    for (uint64_t blk = 0; blk < num_blocks; ++blk) {
        uint64_t x0 = blk << 6;
        /* Odd candidates only: bit b is 1 iff (x0 + b) is odd */
        uint64_t word = 0xAAAAAAAAAAAAAAAAULL;
        if (blk == 0) {
            /* Exclude x = 0 and x = 1 */
            word &= ~0x3ULL;
        }
        if (blk == num_blocks - 1ULL) {
            uint64_t max_b = half_E - x0;
            if (max_b < 63ULL) {
                word &= ((1ULL << (max_b + 1ULL)) - 1ULL);
            }
        }

        for (int k = 0; k < num_primes; ++k) {
            uint64_t q = (uint64_t)primes[k];
            if (q * q > E) break;

            uint64_t u = x0 % q;
            uint64_t q_word = (uint64_t)(pat128[k] >> u);

            /* Step 21 IsPhysicalObstructed Generator Resurrection at x = q */
            if (resurrect_flag[k] && x0 <= q && q < x0 + 64ULL) {
                q_word |= (1ULL << (q - x0));
            }
            word &= q_word;
            if (!word) break;
        }

        total_survivors += (uint64_t)__builtin_popcountll(word);
    }

    *out_words_processed = num_blocks;
    return total_survivors;
}

/*
 * 2. G4 Exact Reciprocal Carry Mirror Benchmark (Step 37 & Step 51):
 *    Compares computing (Q_d(x), r_d(x)) and (Q_d(E - x), r_d(E - x)) via
 *    hardware division vs. G4 Reciprocal Carry subtraction:
 *      Q_d(E - x) = Q_d(E) - Q_d(x) - (r_d(x) != 0)
 *      r_d(E - x) = (r_d(x) == 0) ? 0 : (d - r_d(x))
 */
uint64_t bench_full_divmod_bilateral(uint64_t E, uint64_t d, uint64_t count) {
    uint64_t acc = 0;
    for (uint64_t x = 1; x <= count; ++x) {
        uint64_t qx = x / d;
        uint64_t rx = x % d;
        uint64_t y = E - x;
        uint64_t qy = y / d;
        uint64_t ry = y % d;
        acc ^= (qx + qy) ^ (rx + ry);
    }
    return acc;
}

uint64_t bench_g4_reciprocal_carry_mirror(uint64_t E, uint64_t d, uint64_t count) {
    uint64_t acc = 0;
    uint64_t Q_E = E / d;
    for (uint64_t x = 1; x <= count; ++x) {
        uint64_t qx = x / d;
        uint64_t rx = x % d;
        uint64_t nz = (rx != 0);
        uint64_t qy = Q_E - qx - nz;
        uint64_t ry = nz ? (d - rx) : 0ULL;
        acc ^= (qx + qy) ^ (rx + ry);
    }
    return acc;
}

/*
 * 3. Factored W420 Kronecker-Ramanujan Mode 03 Activation Fold (Steps 23, 26, 164):
 *    Folds 256 activations across the 4 orthogonal channels (4, 3, 5, 7) of W420
 *    and evaluates the zero-sum hyperplane anchor in 3 + 2 + 4 + 6 = 15 multiplies
 *    instead of 256 multiplies!
 */
int64_t bench_w420_direct_256(
    const int32_t *x,
    const int32_t *anchor_420, /* [420] */
    uint64_t iters
) {
    int64_t total = 0;
    for (uint64_t it = 0; it < iters; ++it) {
        int64_t s = 0;
        for (int i = 0; i < 256; ++i) {
            s += (int64_t)x[i] * (int64_t)anchor_420[i];
        }
        total += s + (int64_t)(it & 1ULL);
    }
    return total;
}

int64_t bench_w420_kronecker_ramanujan_folded_256(
    const int32_t *x,
    const int32_t *a4, /* [4], sum = 0 */
    const int32_t *a3, /* [3], sum = 0 */
    const int32_t *a5, /* [5], sum = 0 */
    const int32_t *a7, /* [7], sum = 0 */
    uint64_t iters
) {
    int64_t total = 0;
    for (uint64_t it = 0; it < iters; ++it) {
        int64_t X4[4] = {0}, X3[3] = {0}, X5[5] = {0}, X7[7] = {0};
        for (int i = 0; i < 256; ++i) {
            int32_t xi = x[i];
            X4[i & 3] += xi;
            X3[i % 3] += xi;
            X5[i % 5] += xi;
            X7[i % 7] += xi;
        }
        /* 3 + 2 + 4 + 6 = 15 multiplies using zero-sum last-lane elimination */
        int64_t s4 = (X4[0] - X4[3]) * a4[0] + (X4[1] - X4[3]) * a4[1] + (X4[2] - X4[3]) * a4[2];
        int64_t s3 = (X3[0] - X3[2]) * a3[0] + (X3[1] - X3[2]) * a3[1];
        int64_t s5 = (X5[0] - X5[4]) * a5[0] + (X5[1] - X5[4]) * a5[1]
                   + (X5[2] - X5[4]) * a5[2] + (X5[3] - X5[4]) * a5[3];
        int64_t s7 = (X7[0] - X7[6]) * a7[0] + (X7[1] - X7[6]) * a7[1]
                   + (X7[2] - X7[6]) * a7[2] + (X7[3] - X7[6]) * a7[3]
                   + (X7[4] - X7[6]) * a7[4] + (X7[5] - X7[6]) * a7[5];
        total += (s4 + s3 + s5 + s7) + (int64_t)(it & 1ULL);
    }
    return total;
}
"""


def compile_murhpc_v15() -> ctypes.CDLL:
    C_SRC_FILE.write_text(C_MURHPC_V15_CODE, encoding="utf-8")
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

    lib.primorial_lock_word64_count_omp.argtypes = [
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.primorial_lock_word64_count_omp.restype = ctypes.c_uint64

    lib.bench_full_divmod_bilateral.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
    lib.bench_full_divmod_bilateral.restype = ctypes.c_uint64

    lib.bench_g4_reciprocal_carry_mirror.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
    lib.bench_g4_reciprocal_carry_mirror.restype = ctypes.c_uint64

    lib.bench_w420_direct_256.argtypes = [
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_uint64,
    ]
    lib.bench_w420_direct_256.restype = ctypes.c_int64

    lib.bench_w420_kronecker_ramanujan_folded_256.argtypes = [
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_uint64,
    ]
    lib.bench_w420_kronecker_ramanujan_folded_256.restype = ctypes.c_int64
    return lib


# ---------------------------------------------------------------------------
# 2. O(1) Two-Shift PrimorialLock Table Builder & Verification Suite
# ---------------------------------------------------------------------------
def build_primorial_lock_tables(E: int) -> Tuple[List[int], List[int], List[int]]:
    pat_hi_list = []
    pat_lo_list = []
    resurrect_flags = []
    mask64 = (1 << 64) - 1

    for q in ODD_PRIMES_17:
        r_e = E % q
        # Step 21 O(1) Two-Shift Modular Survivor Bitmask
        forb = 1 | (1 << r_e)
        surv = ((1 << q) - 1) & ~forb

        # Verify Step 21 localShiftWitness bit is 1
        w = 2 if r_e == 1 else 1
        assert (surv >> w) & 1 == 1

        pat128 = 0
        sh = 0
        while sh < 128:
            pat128 |= (surv << sh)
            sh += q
        pat128 &= (1 << 128) - 1
        pat_hi_list.append((pat128 >> 64) & mask64)
        pat_lo_list.append(pat128 & mask64)
        # Step 21 Shared-Core Generator Resurrection Condition: E % q != 0 or E == 2*q
        resurrect_flags.append(1 if (r_e != 0 or E == 2 * q) else 0)

    return pat_hi_list, pat_lo_list, resurrect_flags


def count_true_goldbach_pairs(E: int) -> int:
    def is_p(n: int) -> bool:
        if n < 2:
            return False
        for d in range(2, isqrt(n) + 1):
            if n % d == 0:
                return False
        return True

    return sum(1 for x in range(3, E // 2 + 1, 2) if is_p(x) and is_p(E - x))


def main() -> None:
    logger.info("=== Starting MURHPC v15 Optimization & Verification Lab ===")
    lib = compile_murhpc_v15()

    # 1. Verify 100% Exact Goldbach Pair Counting via Word-Parallel PrimorialLock
    #    on targets E <= 61^2 = 3721 (including Shared-Core targets 2100 and 3570)
    c_primes = (ctypes.c_uint8 * 17)(*ODD_PRIMES_17)
    for E_test in (420, 2100, 3570, 3720):
        hi, lo, res_f = build_primorial_lock_tables(E_test)
        c_hi = (ctypes.c_uint64 * 17)(*hi)
        c_lo = (ctypes.c_uint64 * 17)(*lo)
        c_res = (ctypes.c_uint8 * 17)(*res_f)
        out_words = ctypes.c_uint64(0)
        c_count = lib.primorial_lock_word64_count_omp(
            E_test, c_primes, c_hi, c_lo, c_res, 17, ctypes.byref(out_words)
        )
        true_cnt = count_true_goldbach_pairs(E_test)
        assert c_count == true_cnt, f"Mismatch at E={E_test}: {c_count} vs {true_cnt}"
        logger.info(
            "[Step 21 PrimorialLock Exactness Check] E=%d | 64-Bit Words=%d | "
            "Bitset Survivors=%d == True Goldbach Prime Pairs=%d (100%% Exact!)",
            E_test,
            out_words.value,
            c_count,
            true_cnt,
        )

    # 2. Benchmark 12-Thread Word-Parallel PrimorialLock Sweep on E = 1,000,000,000
    E_1b = 1000000000
    hi_1b, lo_1b, res_1b = build_primorial_lock_tables(E_1b)
    c_hi_1b = (ctypes.c_uint64 * 17)(*hi_1b)
    c_lo_1b = (ctypes.c_uint64 * 17)(*lo_1b)
    c_res_1b = (ctypes.c_uint8 * 17)(*res_1b)
    out_words_1b = ctypes.c_uint64(0)
    # Warm up pool
    lib.primorial_lock_word64_count_omp(
        4200, c_primes, c_hi_1b, c_lo_1b, c_res_1b, 17, ctypes.byref(out_words_1b)
    )

    t0 = time.perf_counter()
    surv_1b = lib.primorial_lock_word64_count_omp(
        E_1b, c_primes, c_hi_1b, c_lo_1b, c_res_1b, 17, ctypes.byref(out_words_1b)
    )
    sieve_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    candidates_per_sec = int((E_1b // 2) / (sieve_ms / 1000.0))

    logger.info(
        "[12-Thread PrimorialLock Sieve: E = 1,000,000,000] Evaluated 500,000,000 midpoint "
        "integers across 17 primes in %d 64-bit words -> %d survivors in %.3f ms "
        "(%s integers/sec)!",
        out_words_1b.value,
        surv_1b,
        sieve_ms,
        f"{candidates_per_sec:,}",
    )

    # 3. Benchmark Step 37 / Step 51 G4 Exact Reciprocal Carry Mirror (50,000,000 pairs)
    E_g4 = 420 * 1000000
    d_g4 = 420
    n_g4 = 50000000

    t_div0 = time.perf_counter()
    acc_div = lib.bench_full_divmod_bilateral(E_g4, d_g4, n_g4)
    div_ms = (time.perf_counter() - t_div0) * 1000.0

    t_g4_0 = time.perf_counter()
    acc_g4 = lib.bench_g4_reciprocal_carry_mirror(E_g4, d_g4, n_g4)
    g4_ms = (time.perf_counter() - t_g4_0) * 1000.0
    assert acc_div == acc_g4, "G4 Reciprocal Carry Mirror mismatch!"
    g4_speedup = round(div_ms / g4_ms, 2)

    logger.info(
        "[G4 Exact Reciprocal Carry Mirror (50M Bilateral Pairs)] Full Divmod: %.2f ms -> "
        "G4 Carry Mirror: %.2f ms (%.2fx Faster, 100%% bit-identical)!",
        div_ms,
        g4_ms,
        g4_speedup,
    )

    # 4. Benchmark Factored W420 Kronecker-Ramanujan Mode 03 Fold (1,000,000 Superblocks)
    a4 = [9, -3, -4, -2]
    a3 = [7, -2, -5]
    a5 = [11, -3, -4, -1, -3]
    a7 = [13, -2, -3, -4, 5, -6, -3]
    assert sum(a4) == sum(a3) == sum(a5) == sum(a7) == 0

    anchor_420 = [a4[i % 4] + a3[i % 3] + a5[i % 5] + a7[i % 7] for i in range(420)]
    assert sum(anchor_420) == 0
    x_256 = [((i * 41 + 19) % 101) - 50 for i in range(256)]

    c_x = (ctypes.c_int32 * 256)(*x_256)
    c_a420 = (ctypes.c_int32 * 420)(*anchor_420)
    c_a4 = (ctypes.c_int32 * 4)(*a4)
    c_a3 = (ctypes.c_int32 * 3)(*a3)
    c_a5 = (ctypes.c_int32 * 5)(*a5)
    c_a7 = (ctypes.c_int32 * 7)(*a7)

    iters = 1000000
    t_w0 = time.perf_counter()
    res_w_dir = lib.bench_w420_direct_256(c_x, c_a420, iters)
    w_dir_ms = (time.perf_counter() - t_w0) * 1000.0

    t_w1 = time.perf_counter()
    res_w_fold = lib.bench_w420_kronecker_ramanujan_folded_256(c_x, c_a4, c_a3, c_a5, c_a7, iters)
    w_fold_ms = (time.perf_counter() - t_w1) * 1000.0
    assert res_w_dir == res_w_fold, "W420 Kronecker-Ramanujan Fold mismatch!"

    w420_speedup = round(w_dir_ms / w_fold_ms, 2)

    logger.info(
        "[Factored W420 Kronecker-Ramanujan Mode 03 Anchor Fold (1M Superblocks)] "
        "256-Mul Direct: %.2f ms -> 15-Mul Factored W420 Fold: %.2f ms (%.2fx Faster)!",
        w_dir_ms,
        w_fold_ms,
        w420_speedup,
    )

    metrics = {
        "primorial_lock_1B_midpoint_sieve": {
            "target_E": E_1b,
            "midpoint_candidates": E_1b // 2,
            "words_64_evaluated": out_words_1b.value,
            "survivors_after_p61": surv_1b,
            "elapsed_ms": sieve_ms,
            "candidates_per_sec": candidates_per_sec,
        },
        "g4_reciprocal_carry_mirror_50M": {
            "full_divmod_ms": round(div_ms, 2),
            "g4_mirror_ms": round(g4_ms, 2),
            "speedup_x": g4_speedup,
        },
        "w420_kronecker_ramanujan_mode03_fold": {
            "direct_multiplies_per_block": 256,
            "factored_w420_multiplies_per_block": 15,
            "direct_ms": round(w_dir_ms, 2),
            "folded_ms": round(w_fold_ms, 2),
            "speedup_x": w420_speedup,
        },
    }
    with open(JSON_FILE, "w", encoding="utf-8") as f:
        json.dump(metrics, f, indent=2)
    logger.info("Saved MURHPC v15 metrics to %s", JSON_FILE)


if __name__ == "__main__":
    main()