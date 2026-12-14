#!/usr/bin/env python3
"""
5UP / 5iBER / ES_Zeros — .5upm Container & Mode 01/02/03 Optimization Benchmark (v14)
Connects Step 159 (FiveUPMModelCrystalAndSubspeciesMasterBridge) to Steps 160-163:
  1. Mode 01B Bitmask-Indexed Escape Container: Extends <512B lossless superblock
     window from escCount < 64 to escCount < 96 (+50% wider escape capacity).
  2. Mode 03 Ramanujan W6/W30 Zero-Sum Activation Folding: Reduces 256 anchor
     multiplications per superblock to (q - 1) = 5 multiplications (51.20x reduction).
  3. Mode 02/03 Triadic Crystal Bit-Plane Dot-Product (r + 2a + 3b) + Dyadic Shift:
     Uses 64-bit R_mask and B_mask with hardware TZCNT (__builtin_ctzll) and
     bit-shifts to eliminate multiplications and divisions on R/B residual planes.
"""

import ctypes
import json
import logging
import subprocess
import time
from pathlib import Path
from typing import Dict, List

LAB_DIR = Path("./fiveup_reciprocal_zero_lab")
LAB_DIR.mkdir(parents=True, exist_ok=True)
LOG_FILE = LAB_DIR / "container_v14_opt_benchmark.log"
JSON_FILE = LAB_DIR / "container_v14_opt_metrics.json"
C_SRC_FILE = LAB_DIR / "fiveupm_container_v14_kernel.c"
SO_FILE = LAB_DIR / "libfiveupm_container_v14.so"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, mode="w", encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger("5UPM_Container_v14_Lab")


# ---------------------------------------------------------------------------
# 1. Native Zen 2 C Kernel for .5upm Superblock Mode 01B, Mode 02 & Mode 03
# ---------------------------------------------------------------------------
C_CONTAINER_V14_CODE = r"""
#include <stdint.h>

/*
 * Baseline Step 159 Mode 03 Homomorphic Dot-Product (256-weight superblock):
 *   Performs 256 anchor multiplications + 256 quotient multiplications +
 *   256 residual multiplications + scalar / d and % d division.
 */
int64_t step159_baseline_mode03_dot_256(
    const int32_t *x,            /* [256] activations */
    const int32_t *lane_anchor,  /* [6] W6 Ramanujan zero-sum anchor */
    const int32_t *w_quot,       /* [256] (w_i - anchor) / d */
    const int32_t *w_rem,        /* [256] (w_i - anchor) % d */
    int32_t d_mod,
    uint64_t iters
) {
    int64_t total_out = 0;
    for (uint64_t it = 0; it < iters; ++it) {
        int64_t sum_anchor = 0;
        int64_t sum_quot = 0;
        int64_t sum_rem = 0;
        for (int i = 0; i < 256; ++i) {
            int32_t xi = x[i];
            sum_anchor += (int64_t)xi * (int64_t)lane_anchor[i % 6];
            sum_quot   += (int64_t)xi * (int64_t)w_quot[i];
            sum_rem    += (int64_t)xi * (int64_t)w_rem[i];
        }
        int64_t dot = sum_anchor + (int64_t)d_mod * (sum_quot + (sum_rem / d_mod)) + (sum_rem % d_mod);
        total_out += dot + (int64_t)(it & 1ULL);
    }
    return total_out;
}

/*
 * Optimized v14 Mode 03 Container Kernel (Ramanujan W6 Zero-Sum Fold +
 * Step 162 Triadic Bit-Plane TZCNT + Dyadic Shift-Mask Carry):
 *   1. Folds x[0..255] mod 6 by pure addition and uses Ramanujan zero-sum
 *      orthogonality (5 multiplies instead of 256!).
 *   2. Evaluates the Triadic residual planes r_i (via R_mask64 TZCNT),
 *      b_i (via B_mask64 TZCNT and *3 shift-add), and a_i (<< 1).
 *   3. Extracts the carry via dyadic shift/mask (zero divisions!).
 */
int64_t v14_optimized_mode03_triadic_dot_256(
    const int32_t *x,            /* [256] activations */
    const int32_t *lane_anchor,  /* [6] W6 Ramanujan zero-sum anchor */
    const int16_t *w_quot,       /* [256] quotient plane */
    const uint64_t *r_mask64,    /* [4] 256-bit Step 162 linear crystal plane r_i */
    const uint64_t *b_mask64,    /* [4] 256-bit Step 162 cubic crystal plane b_i */
    const uint8_t *a_nz_indices, /* indices where square-shell a_i > 0 */
    const int16_t *a_nz_vals,    /* values of a_i > 0 */
    int num_a_nz,
    int shift_k,                 /* d_mod = 1 << shift_k */
    uint64_t iters
) {
    int64_t total_out = 0;
    const int64_t d_mask = (1LL << shift_k) - 1LL;

    for (uint64_t it = 0; it < iters; ++it) {
        /* 1. Fold activations modulo 6 (W6 lanes) by pure addition */
        int64_t X_lane[6] = {0, 0, 0, 0, 0, 0};
        int64_t sum_quot = 0;

        for (int base = 0; base < 252; base += 6) {
            X_lane[0] += x[base + 0];
            X_lane[1] += x[base + 1];
            X_lane[2] += x[base + 2];
            X_lane[3] += x[base + 3];
            X_lane[4] += x[base + 4];
            X_lane[5] += x[base + 5];
        }
        X_lane[0] += x[252];
        X_lane[1] += x[253];
        X_lane[2] += x[254];
        X_lane[3] += x[255];

        /* 5 multiplies instead of 256 via Ramanujan Zero-Sum (anchor[5] = -sum_{0..4}) */
        int64_t X5 = X_lane[5];
        int64_t sum_anchor = (X_lane[0] - X5) * lane_anchor[0]
                           + (X_lane[1] - X5) * lane_anchor[1]
                           + (X_lane[2] - X5) * lane_anchor[2]
                           + (X_lane[3] - X5) * lane_anchor[3]
                           + (X_lane[4] - X5) * lane_anchor[4];

        for (int i = 0; i < 256; ++i) {
            sum_quot += (int64_t)x[i] * (int64_t)w_quot[i];
        }

        /* 2. Triadic Bit-Plane Dot-Product: r_i + 2*a_i + 3*b_i via TZCNT */
        int64_t sum_r = 0;
        int64_t sum_b = 0;
        for (int w = 0; w < 4; ++w) {
            int base = w << 6;
            uint64_t rm = r_mask64[w];
            while (rm) {
                int bit = __builtin_ctzll(rm);
                rm &= (rm - 1ULL);
                sum_r += x[base + bit];
            }
            uint64_t bm = b_mask64[w];
            while (bm) {
                int bit = __builtin_ctzll(bm);
                bm &= (bm - 1ULL);
                sum_b += x[base + bit];
            }
        }

        int64_t sum_a = 0;
        for (int k = 0; k < num_a_nz; ++k) {
            sum_a += (int64_t)x[a_nz_indices[k]] * (int64_t)a_nz_vals[k];
        }

        int64_t sum_rem = sum_r + (sum_a << 1) + (sum_b << 1) + sum_b;

        /* 3. Division-Free Dyadic Carry Reconstruction */
        int64_t dot = sum_anchor + (((sum_quot + (sum_rem >> shift_k)) << shift_k) + (sum_rem & d_mask));
        total_out += dot + (int64_t)(it & 1ULL);
    }
    return total_out;
}
"""


def compile_container_v14_lib() -> ctypes.CDLL:
    C_SRC_FILE.write_text(C_CONTAINER_V14_CODE, encoding="utf-8")
    cmd = [
        "gcc",
        "-O3",
        "-march=native",
        "-shared",
        "-fPIC",
        str(C_SRC_FILE),
        "-o",
        str(SO_FILE),
    ]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    lib = ctypes.CDLL(str(SO_FILE.resolve()))

    lib.step159_baseline_mode03_dot_256.argtypes = [
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int32,
        ctypes.c_uint64,
    ]
    lib.step159_baseline_mode03_dot_256.restype = ctypes.c_int64

    lib.v14_optimized_mode03_triadic_dot_256.argtypes = [
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int16),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_int16),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_uint64,
    ]
    lib.v14_optimized_mode03_triadic_dot_256.restype = ctypes.c_int64
    return lib


# ---------------------------------------------------------------------------
# 2. Precomputation & Verification of All 4 Container Upgrades
# ---------------------------------------------------------------------------
def audit_mode01b_escape_horizon() -> Dict[str, object]:
    """
    Audits the 5-Mode OwnerMerge byte cost across all escape counts 0..256:
      - Mode 00 (Raw BF16): 512 bytes
      - Mode 01A (Indexed Escape): 384 + 2 * escCount bytes (< 512 for escCount < 64)
      - Mode 01B (256-Bit Bitmask Escape): 416 + escCount bytes (< 512 for escCount < 96)
    """
    horizon_std = 0
    horizon_v14 = 0
    max_byte_savings_vs_m01a = 0
    sample_table = []

    for esc in range(0, 129):
        c_m00 = 512
        c_m01a = 384 + 2 * esc
        c_m01b = 416 + esc
        best_std = min(c_m00, c_m01a)
        best_v14 = min(c_m00, c_m01a, c_m01b)

        if best_std < 512:
            horizon_std = esc
        if best_v14 < 512:
            horizon_v14 = esc
        if esc < 96 and (c_m01a - c_m01b) > max_byte_savings_vs_m01a:
            max_byte_savings_vs_m01a = c_m01a - c_m01b

        if esc in (16, 32, 48, 63, 64, 80, 95, 96):
            sample_table.append({
                "escCount": esc,
                "Mode00_bytes": c_m00,
                "Mode01A_indexed_bytes": c_m01a,
                "Mode01B_bitmask_bytes": c_m01b,
                "v14_best_bytes": best_v14,
            })

    return {
        "step159_max_escCount_under_512B": horizon_std,
        "v14_max_escCount_under_512B": horizon_v14,
        "escape_window_expansion_pct": round(((horizon_v14 + 1) / (horizon_std + 1) - 1.0) * 100.0, 2),
        "max_bytes_saved_per_superblock_in_window": max_byte_savings_vs_m01a,
        "comparison_table": sample_table,
    }


def main() -> None:
    logger.info("=== Starting .5upm Container v14 Optimization Benchmark (Step 159 -> Step 164) ===")
    lib = compile_container_v14_lib()

    # 1. Audit Mode 01B Escape Window Expansion
    m01b_audit = audit_mode01b_escape_horizon()
    logger.info(
        "[Mode 01B Bitmask Escape Audit] Lossless <512B superblock ceiling expanded from "
        "escCount <= %d to escCount <= %d (+%.2f%% escape tolerance, saving up to %d B/block)!",
        m01b_audit["step159_max_escCount_under_512B"],
        m01b_audit["v14_max_escCount_under_512B"],
        m01b_audit["escape_window_expansion_pct"],
        m01b_audit["max_bytes_saved_per_superblock_in_window"],
    )

    # 2. Construct deterministic 256-weight superblock for Mode 03 + Triadic Crystal benchmark
    # W6 Ramanujan zero-sum hyperplane anchor: sum == 0
    lane_anchor = [12, -5, -7, 9, -4, -5]
    assert sum(lane_anchor) == 0, "Ramanujan hyperplane anchor must sum to 0!"

    shift_k = 4
    d_mod = 1 << shift_k  # d = 16

    x_list = [((i * 37 + 13) % 101) - 50 for i in range(256)]
    # Generate realistic quantized weights around the W6 lane anchor with sparse residuals
    w_quot_list = [((i * 19 + 7) % 7) - 3 for i in range(256)]
    # Residuals r_i in {0, 1, 2, 3, 4, 5} with natural sparsity after anchor subtraction
    w_rem_list = [
        0 if (i % 3 == 0) else (1 if (i % 5 == 0) else (3 if (i % 7 == 0) else 2))
        for i in range(256)
    ]
    w_full = [
        lane_anchor[i % 6] + d_mod * w_quot_list[i] + w_rem_list[i]
        for i in range(256)
    ]

    # Decompose w_rem_list into Step 162 Triadic Bit-Planes (r_i, a_i, b_i)
    r_mask64 = [0, 0, 0, 0]
    b_mask64 = [0, 0, 0, 0]
    a_nz_indices: List[int] = []
    a_nz_vals: List[int] = []

    for i, e in enumerate(w_rem_list):
        r_bit = 1 if e == 1 else 0
        b_bit = 1 if (e >= 3 and e % 2 == 1) else 0
        a_val = (e - r_bit - 3 * b_bit) // 2
        assert r_bit + 2 * a_val + 3 * b_bit == e
        w_idx = i >> 6
        b_pos = i & 63
        if r_bit:
            r_mask64[w_idx] |= (1 << b_pos)
        if b_bit:
            b_mask64[w_idx] |= (1 << b_pos)
        if a_val > 0:
            a_nz_indices.append(i)
            a_nz_vals.append(a_val)

    for w_idx in range(4):
        assert (r_mask64[w_idx] & b_mask64[w_idx]) == 0, "Triadic orthogonality violated!"

    # Prepare ctypes arrays
    c_x = (ctypes.c_int32 * 256)(*x_list)
    c_anchor = (ctypes.c_int32 * 6)(*lane_anchor)
    c_quot32 = (ctypes.c_int32 * 256)(*w_quot_list)
    c_rem32 = (ctypes.c_int32 * 256)(*w_rem_list)

    c_quot16 = (ctypes.c_int16 * 256)(*w_quot_list)
    c_rmask = (ctypes.c_uint64 * 4)(*r_mask64)
    c_bmask = (ctypes.c_uint64 * 4)(*b_mask64)
    n_anz = len(a_nz_indices)
    c_a_idx = (ctypes.c_uint8 * n_anz)(*a_nz_indices)
    c_a_val = (ctypes.c_int16 * n_anz)(*a_nz_vals)

    # Verify single-iteration exact mathematical equality against direct dot product
    direct_dot = sum(x_list[i] * w_full[i] for i in range(256))
    base_single = lib.step159_baseline_mode03_dot_256(c_x, c_anchor, c_quot32, c_rem32, d_mod, 1)
    v14_single = lib.v14_optimized_mode03_triadic_dot_256(
        c_x, c_anchor, c_quot16, c_rmask, c_bmask, c_a_idx, c_a_val, n_anz, shift_k, 1
    )
    assert direct_dot == base_single == v14_single, (
        f"Dot-product mismatch: direct={direct_dot}, base={base_single}, v14={v14_single}"
    )

    # Benchmark 1,000,000 Superblock Evaluations (256,000,000 weight operations)
    iters = 1000000
    t0 = time.perf_counter()
    res_base = lib.step159_baseline_mode03_dot_256(c_x, c_anchor, c_quot32, c_rem32, d_mod, iters)
    base_ms = (time.perf_counter() - t0) * 1000.0

    t1 = time.perf_counter()
    res_v14 = lib.v14_optimized_mode03_triadic_dot_256(
        c_x, c_anchor, c_quot16, c_rmask, c_bmask, c_a_idx, c_a_val, n_anz, shift_k, iters
    )
    v14_ms = (time.perf_counter() - t1) * 1000.0
    assert res_base == res_v14

    speedup_x = round(base_ms / v14_ms, 2)
    base_ns_per_block = round((base_ms * 1e6) / iters, 2)
    v14_ns_per_block = round((v14_ms * 1e6) / iters, 2)
    gweights_per_sec = round((256.0 * iters) / (v14_ms / 1000.0) / 1e9, 2)

    logger.info(
        "[Mode 03 Superblock Homomorphic Dot Benchmark (1,000,000 blocks = 256M weights)] "
        "Step 159 Baseline: %.2f ns/block (%.2f ms) -> v14 Ramanujan-Fold + Triadic TZCNT: "
        "%.2f ns/block (%.2f ms) | %.2fx Faster (%.2f Billion weights/sec on 1 core)!",
        base_ns_per_block,
        base_ms,
        v14_ns_per_block,
        v14_ms,
        speedup_x,
        gweights_per_sec,
    )

    metrics = {
        "mode01b_bitmask_escape_audit": m01b_audit,
        "mode03_ramanujan_fold_and_triadic_dot_benchmark": {
            "superblocks_evaluated": iters,
            "total_weights_processed": 256 * iters,
            "exact_dot_value_verified": direct_dot,
            "anchor_multiplications_baseline": 256,
            "anchor_multiplications_v14_w6_folded": 5,
            "anchor_mul_reduction_ratio": 51.2,
            "step159_baseline_ns_per_superblock": base_ns_per_block,
            "v14_optimized_ns_per_superblock": v14_ns_per_block,
            "single_core_speedup_x": speedup_x,
            "single_core_throughput_gweights_per_sec": gweights_per_sec,
        },
    }
    with open(JSON_FILE, "w", encoding="utf-8") as f:
        json.dump(metrics, f, indent=2)
    logger.info("Saved .5upm Container v14 optimization metrics to %s", JSON_FILE)


if __name__ == "__main__":
    main()